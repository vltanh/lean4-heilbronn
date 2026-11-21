module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61707/500000),(110567/250000)), ((106093/1000000),(65509/125000)), ((96859/250000),(107397/125000)), ((8323/20000),(78163/100000)), ((96859/250000),(809809/1000000)), ((340573/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((120109/250000),(907/1000)), ((89213/250000),(28299/40000)), ((175251/1000000),(617801/1000000)), ((305193/500000),(907/1000)), ((71/100),(1)), ((123439/1000000),(602831/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(570405942307/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(770490147963/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(133362536441/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(153141/250000)⟩, ⟨areaIndex (2,4,5),false,(412774932709/500000000000)⟩, ⟨areaIndex (2,3,5),false,(22884890017/25000000000)⟩,
   ⟨areaIndex (2,3,4),false,(153141/250000)⟩, ⟨areaIndex (1,4,9),false,(859178301423/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(438293/500000)⟩,
   ⟨areaIndex (0,4,9),false,(8765763141/10000000000)⟩, ⟨areaIndex (0,4,5),false,(354933616037/500000000000)⟩, ⟨areaIndex (0,3,4),false,(5962261993/7812500000)⟩,
   ⟨areaIndex (0,2,9),false,(72527484511/125000000000)⟩, ⟨areaIndex (0,2,4),false,(426541710531/500000000000)⟩, ⟨areaIndex (0,2,3),false,(45864980357/62500000000)⟩,
   ⟨areaIndex (0,1,3),false,(38757382629/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(96859/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(14170868647/31250000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(23916879637/125000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(148864329539/500000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(16945906759/31250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(8480169/50000000)⟩,
   ⟨areaIndex (0,5,7),true,(14345698851/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(8693380727/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(96859/250000)⟩, ⟨areaIndex (0,2,3),true,(1850238007/7812500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(70407332501/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (570405942307/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (770490147963/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (133362536441/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153141/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (412774932709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (22884890017/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153141/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (859178301423/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (438293/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (8765763141/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (354933616037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (5962261993/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (72527484511/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (426541710531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (45864980357/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (38757382629/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (96859/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (14170868647/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (23916879637/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (148864329539/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (16945906759/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (8480169/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (14345698851/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (8693380727/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (96859/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (1850238007/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (70407332501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 1 2 4 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 2 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (5,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (1,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 2 1 4 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 2 4 5 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 0 4 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 7 0 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 7 1 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 0 2 4 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 8 9 0 2 3 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,4,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,3,4) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 0 2 5 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 7 8 0 2 4 5

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,4,5,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,4,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 4 5 7 8 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 4 7 0 2 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 4 8 0 2 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 7 8 0 2 5 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 4 9 0 2 3 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 5 7 0 2 4 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 7 9 2 4 5 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,4,5,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[54, 51, 26],⟨areaIndex (0,3,5),true,(60153/200000)⟩⟩, .regular ⟨.polynomial 1,[11, 53, 22],⟨areaIndex (0,5,8),false,(130967/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 19],⟨areaIndex (4,8,9),false,(398491/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 48, 63, 51, 18],⟨areaIndex (1,2,5),true,(11909/125000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 36, 61, 50, 16],⟨areaIndex (1,2,4),true,(106819/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 29, 4, 40, 10],⟨areaIndex (0,3,9),true,(102739/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 28, 59, 39, 10],⟨areaIndex (0,4,7),true,(81183/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 28, 59, 41, 17],⟨areaIndex (2,4,8),true,(25379/250000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 28, 61, 40, 12],⟨areaIndex (0,4,9),true,(104997/250000)⟩⟩, .regular ⟨.polynomial 8,[66, 29, 62, 41, 18],⟨areaIndex (2,4,5),true,(19777/50000)⟩⟩,
   .regular ⟨.polynomial 9,[62, 30, 1, 31, 20],⟨areaIndex (4,8,9),true,(18243/125000)⟩⟩, .regular ⟨.polynomial 10,[56, 32, 53, 36, 13],⟨areaIndex (1,5,8),true,(73221/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(73221/500000)⟩, ⟨areaIndex (4,8,9),true,(18243/125000)⟩, ⟨areaIndex (2,4,5),true,(19777/50000)⟩,
   ⟨areaIndex (0,4,9),true,(104997/250000)⟩, ⟨areaIndex (2,4,8),true,(25379/250000)⟩, ⟨areaIndex (0,4,7),true,(81183/500000)⟩,
   ⟨areaIndex (0,3,9),true,(102739/1000000)⟩, ⟨areaIndex (1,2,4),true,(106819/1000000)⟩, ⟨areaIndex (1,2,5),true,(11909/125000)⟩,
   ⟨areaIndex (4,8,9),false,(398491/1000000)⟩, ⟨areaIndex (0,5,8),false,(130967/250000)⟩, ⟨areaIndex (0,3,5),true,(60153/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[64, 29, 61, 33, 9],⟨areaIndex (0,5,8),true,(65113/500000)⟩⟩, .regular ⟨.polynomial 12,[33, 29, 2, 31, 13],⟨areaIndex (4,7,9),true,(27389/200000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 68, 36, 72, 47, 13, 25],⟨areaIndex (2,5,7),true,(21429/125000)⟩⟩, .regular ⟨.polynomial 14,[14, 48, 41, 72, 69, 5, 21],⟨areaIndex (0,5,7),true,(82267/500000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 48, 39, 73, 10, 49, 22],⟨areaIndex (0,7,9),true,(14597/125000)⟩⟩, .regular ⟨.polynomial 16,[33, 74, 66, 50, 0, 9, 20],⟨areaIndex (0,7,8),true,(120531/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[34, 8, 35, 51, 36, 10, 21],⟨areaIndex (5,7,8),true,(117821/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 45, 52, 64, 66, 49, 24],⟨areaIndex (1,4,7),true,(94289/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[77, 37, 52, 7, 75, 41, 29],⟨areaIndex (2,5,8),true,(17463/100000)⟩⟩, .regular ⟨.polynomial 20,[75, 14, 50],⟨areaIndex (0,3,4),true,(174183/500000)⟩⟩,
   .regular ⟨.polynomial 21,[76, 6, 48],⟨areaIndex (0,3,5),true,(175267/500000)⟩⟩, .regular ⟨.polynomial 22,[75, 10, 44],⟨areaIndex (0,4,5),true,(158113/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(158113/500000)⟩, ⟨areaIndex (0,3,5),true,(175267/500000)⟩, ⟨areaIndex (0,3,4),true,(174183/500000)⟩,
   ⟨areaIndex (2,5,8),true,(17463/100000)⟩, ⟨areaIndex (1,4,7),true,(94289/1000000)⟩, ⟨areaIndex (5,7,8),true,(117821/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120531/1000000)⟩, ⟨areaIndex (0,7,9),true,(14597/125000)⟩, ⟨areaIndex (0,5,7),true,(82267/500000)⟩,
   ⟨areaIndex (2,5,7),true,(21429/125000)⟩, ⟨areaIndex (4,7,9),true,(27389/200000)⟩, ⟨areaIndex (0,5,8),true,(65113/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[65, 12, 45],⟨areaIndex (1,4,5),true,(166221/500000)⟩⟩, .regular ⟨.polynomial 24,[5, 64, 11],⟨areaIndex (1,4,9),true,(162117/500000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 57, 12],⟨areaIndex (2,4,9),true,(64589/200000)⟩⟩, .regular ⟨.polynomial 26,[48, 46, 8],⟨areaIndex (4,5,7),true,(303821/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[29, 14, 46],⟨areaIndex (4,5,7),false,(270273/500000)⟩⟩, .regular ⟨.polynomial 28,[50, 30, 18],⟨areaIndex (5,8,9),false,(531547/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 48, 46],⟨areaIndex (5,8,9),true,(303821/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (0,2,5),true,(158113/500000)⟩⟩,
   .regular ⟨.polynomial 31,[62],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 32,[71],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (2,3,4),false,(30223/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[46, 64, 28, 89, 94, 78, 9],⟨areaIndex (1,7,9),true,(60589/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(60589/500000)⟩, ⟨areaIndex (2,3,4),false,(30223/50000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(158113/500000)⟩, ⟨areaIndex (5,8,9),true,(303821/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(531547/1000000)⟩, ⟨areaIndex (4,5,7),false,(270273/500000)⟩, ⟨areaIndex (4,5,7),true,(303821/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(64589/200000)⟩, ⟨areaIndex (1,4,9),true,(162117/500000)⟩, ⟨areaIndex (1,4,5),true,(166221/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[47, 65, 29, 90, 91, 71, 9],⟨areaIndex (2,7,9),true,(121021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[47, 58, 24, 89, 46, 45],⟨areaIndex (0,8,9),false,(761743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[48, 59, 25, 90, 100, 33, 34],⟨areaIndex (1,2,8),true,(11979/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[49, 60, 26, 91, 96, 29],⟨areaIndex (2,4,8),true,(51289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[50, 61, 27, 92, 96, 73, 25],⟨areaIndex (2,7,8),true,(54657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 57, 24, 23, 19, 69, 68],⟨areaIndex (3,4,7),true,(124177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 0, 75, 78, 10, 19, 18],⟨areaIndex (0,5,7),true,(10047/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 1, 76, 79, 4, 87, 84],⟨areaIndex (1,7,8),true,(122199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[10, 65, 23, 4, 99, 53, 52],⟨areaIndex (0,8,9),false,(4697/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[47, 66, 70, 73, 103, 102, 13],⟨areaIndex (0,2,8),true,(4327/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[17, 27, 65, 67, 73, 70, 69],⟨areaIndex (3,8,9),true,(1/8)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[48, 65, 33, 19, 104, 15, 102],⟨areaIndex (0,2,7),true,(84107/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(84107/500000)⟩, ⟨areaIndex (3,8,9),true,(1/8)⟩, ⟨areaIndex (0,2,8),true,(4327/15625)⟩,
   ⟨areaIndex (0,8,9),false,(4697/6250)⟩, ⟨areaIndex (1,7,8),true,(122199/1000000)⟩, ⟨areaIndex (0,5,7),true,(10047/31250)⟩,
   ⟨areaIndex (3,4,7),true,(124177/1000000)⟩, ⟨areaIndex (2,7,8),true,(54657/500000)⟩, ⟨areaIndex (2,4,8),true,(51289/500000)⟩,
   ⟨areaIndex (1,2,8),true,(11979/125000)⟩, ⟨areaIndex (0,8,9),false,(761743/1000000)⟩, ⟨areaIndex (2,7,9),true,(121021/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[49, 17, 37, 69, 24, 98],⟨areaIndex (0,5,8),true,(72583/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[50, 18, 38, 70, 24, 89],⟨areaIndex (1,5,8),true,(154183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[51, 19, 39, 71, 51],⟨areaIndex (4,8,9),false,(37367/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[21, 67, 69, 32, 81, 79, 78],⟨areaIndex (3,4,7),true,(62771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[22, 68, 70, 33, 72, 41],⟨areaIndex (4,7,9),true,(146957/1000000)⟩⟩, .regular ⟨.polynomial 0,[107, 10, 79],⟨areaIndex (0,3,5),true,(31719/62500)⟩⟩,
   .regular ⟨.polynomial 1,[106, 5, 75],⟨areaIndex (0,4,5),true,(165583/500000)⟩⟩, .regular ⟨.polynomial 33,[96, 5, 76],⟨areaIndex (1,4,5),true,(340183/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[36, 20, 3],⟨areaIndex (1,4,9),true,(45303/125000)⟩⟩, .regular ⟨.polynomial 35,[13, 21, 73],⟨areaIndex (1,8,9),true,(336377/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[91, 21, 5],⟨areaIndex (2,4,9),true,(180489/500000)⟩⟩, .regular ⟨.polynomial 37,[18, 22, 75],⟨areaIndex (2,8,9),true,(64667/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(64667/200000)⟩, ⟨areaIndex (2,4,9),true,(180489/500000)⟩, ⟨areaIndex (1,8,9),true,(336377/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(45303/125000)⟩, ⟨areaIndex (1,4,5),true,(340183/1000000)⟩, ⟨areaIndex (0,4,5),true,(165583/500000)⟩,
   ⟨areaIndex (0,3,5),true,(31719/62500)⟩, ⟨areaIndex (4,7,9),true,(146957/1000000)⟩, ⟨areaIndex (3,4,7),true,(62771/500000)⟩,
   ⟨areaIndex (4,8,9),false,(37367/100000)⟩, ⟨areaIndex (1,5,8),true,(154183/1000000)⟩, ⟨areaIndex (0,5,8),true,(72583/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[122, 97, 28, 108, 74],⟨areaIndex (1,2,5),true,(97543/1000000)⟩⟩, .regular ⟨.polynomial 39,[29, 2, 116, 51, 74],⟨areaIndex (2,5,9),true,(176929/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[110, 86, 107, 97, 29],⟨areaIndex (1,3,9),true,(105933/1000000)⟩⟩, .regular ⟨.polynomial 8,[120, 83, 8, 4, 29],⟨areaIndex (0,4,9),true,(538729/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[121, 84, 9, 5, 73],⟨areaIndex (2,4,5),true,(88623/200000)⟩⟩, .regular ⟨.polynomial 8,[74, 31, 10, 6, 85],⟨areaIndex (0,2,4),false,(738427/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[123, 55, 118, 7, 75],⟨areaIndex (2,4,8),true,(102803/1000000)⟩⟩, .regular ⟨.polynomial 9,[119, 87, 3, 88, 77],⟨areaIndex (4,8,9),true,(323/2000)⟩⟩,
   .regular ⟨.polynomial 42,[75, 34, 12, 9, 88],⟨areaIndex (1,2,4),false,(357831/500000)⟩⟩, .regular ⟨.polynomial 43,[37, 89, 14, 7, 35],⟨areaIndex (0,5,9),true,(7713/20000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 39, 0, 91, 71],⟨areaIndex (0,5,8),true,(88567/500000)⟩⟩, .regular ⟨.polynomial 45,[112, 40, 13, 92, 20],⟨areaIndex (1,5,8),true,(79667/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(79667/500000)⟩, ⟨areaIndex (0,5,8),true,(88567/500000)⟩, ⟨areaIndex (0,5,9),true,(7713/20000)⟩,
   ⟨areaIndex (1,2,4),false,(357831/500000)⟩, ⟨areaIndex (4,8,9),true,(323/2000)⟩, ⟨areaIndex (2,4,8),true,(102803/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(738427/1000000)⟩, ⟨areaIndex (2,4,5),true,(88623/200000)⟩, ⟨areaIndex (0,4,9),true,(538729/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(105933/1000000)⟩, ⟨areaIndex (2,5,9),true,(176929/1000000)⟩, ⟨areaIndex (1,2,5),true,(97543/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[131, 13, 8, 118, 79],⟨areaIndex (0,2,9),true,(48693/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 93, 3, 14, 82],⟨areaIndex (2,5,9),true,(117957/500000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 90, 6, 92, 44],⟨areaIndex (4,7,9),true,(149679/1000000)⟩⟩, .regular ⟨.polynomial 48,[19, 2, 95, 137, 18, 43, 9],⟨areaIndex (1,5,9),true,(143737/500000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 130, 48, 134, 109, 22, 87],⟨areaIndex (2,5,7),true,(1681/8000)⟩⟩, .regular ⟨.polynomial 49,[49, 31, 0, 129, 110, 6, 43],⟨areaIndex (0,7,8),true,(33329/200000)⟩⟩,
   .regular ⟨.polynomial 17,[94, 13, 47, 111, 96, 11, 81],⟨areaIndex (5,7,8),true,(8063/62500)⟩⟩, .regular ⟨.polynomial 50,[24, 42, 99, 31, 9, 112, 88],⟨areaIndex (2,5,7),true,(109907/500000)⟩⟩,
   .regular ⟨.polynomial 51,[138, 52, 26, 113, 48, 28, 47],⟨areaIndex (0,4,7),true,(220321/1000000)⟩⟩, .regular ⟨.polynomial 52,[129, 53, 126, 114, 20, 29, 48],⟨areaIndex (1,4,7),true,(126119/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[139, 51, 23, 11, 9, 103, 91],⟨areaIndex (2,5,8),true,(217561/1000000)⟩⟩, .regular ⟨.polynomial 53,[140, 101, 28, 46, 51, 8, 49],⟨areaIndex (0,7,9),true,(171209/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(171209/1000000)⟩, ⟨areaIndex (2,5,8),true,(217561/1000000)⟩, ⟨areaIndex (1,4,7),true,(126119/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(220321/1000000)⟩, ⟨areaIndex (2,5,7),true,(109907/500000)⟩, ⟨areaIndex (5,7,8),true,(8063/62500)⟩,
   ⟨areaIndex (0,7,8),true,(33329/200000)⟩, ⟨areaIndex (2,5,7),true,(1681/8000)⟩, ⟨areaIndex (1,5,9),true,(143737/500000)⟩,
   ⟨areaIndex (4,7,9),true,(149679/1000000)⟩, ⟨areaIndex (2,5,9),true,(117957/500000)⟩, ⟨areaIndex (0,2,9),true,(48693/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[142, 100, 138, 24, 36, 37, 39],⟨areaIndex (2,3,7),true,(48649/500000)⟩⟩, .regular ⟨.polynomial 20,[139, 4, 33],⟨areaIndex (0,3,4),true,(438863/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[138, 15, 107],⟨areaIndex (0,4,5),true,(181567/500000)⟩⟩, .regular ⟨.polynomial 55,[6, 3, 12],⟨areaIndex (0,4,9),true,(541209/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[129, 16, 109],⟨areaIndex (1,4,5),true,(172667/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 53, 14],⟨areaIndex (1,4,9),true,(24811/62500)⟩⟩,
   .regular ⟨.polynomial 56,[5, 123, 38],⟨areaIndex (2,3,4),true,(987/3125)⟩⟩, .regular ⟨.polynomial 25,[124, 54, 16],⟨areaIndex (2,4,9),true,(3637/10000)⟩⟩,
   .regular ⟨.polynomial 26,[113, 111, 13],⟨areaIndex (4,5,7),true,(4922/15625)⟩⟩, .regular ⟨.polynomial 27,[94, 18, 111],⟨areaIndex (4,5,7),false,(131953/250000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 112, 110],⟨areaIndex (5,8,9),true,(4922/15625)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (0,2,5),true,(181567/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(181567/500000)⟩, ⟨areaIndex (5,8,9),true,(4922/15625)⟩, ⟨areaIndex (4,5,7),false,(131953/250000)⟩,
   ⟨areaIndex (4,5,7),true,(4922/15625)⟩, ⟨areaIndex (2,4,9),true,(3637/10000)⟩, ⟨areaIndex (2,3,4),true,(987/3125)⟩,
   ⟨areaIndex (1,4,9),true,(24811/62500)⟩, ⟨areaIndex (1,4,5),true,(172667/500000)⟩, ⟨areaIndex (0,4,9),true,(541209/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(181567/500000)⟩, ⟨areaIndex (0,3,4),true,(438863/1000000)⟩, ⟨areaIndex (2,3,7),true,(48649/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[5],⟨areaIndex (2,4,5),false,(2138/3125)⟩⟩, .regular ⟨.polynomial 32,[32],⟨areaIndex (2,3,4),false,(111377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[109, 46, 17, 152, 157, 35, 8],⟨areaIndex (1,7,9),true,(8361/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[110, 47, 18, 153, 26, 134, 7],⟨areaIndex (2,7,9),true,(126709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[110, 121, 29, 152, 157, 35],⟨areaIndex (2,4,8),true,(10881/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[111, 122, 30, 153, 53, 134, 21],⟨areaIndex (2,7,8),true,(119467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[112, 123, 31, 154, 16, 132],⟨areaIndex (3,4,8),true,(94047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[113, 124, 32, 155, 15, 123],⟨areaIndex (4,8,9),true,(6473/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[59, 120, 20, 26, 18, 1, 131],⟨areaIndex (3,4,7),true,(68019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 0, 138, 20, 9, 51, 18],⟨areaIndex (0,5,7),true,(387243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[9, 127, 23, 5, 33, 115, 114],⟨areaIndex (0,8,9),false,(186047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[10, 128, 24, 6, 33, 108],⟨areaIndex (5,8,9),false,(511147/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(511147/1000000)⟩, ⟨areaIndex (0,8,9),false,(186047/250000)⟩, ⟨areaIndex (0,5,7),true,(387243/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68019/500000)⟩, ⟨areaIndex (4,8,9),true,(6473/40000)⟩, ⟨areaIndex (3,4,8),true,(94047/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(119467/1000000)⟩, ⟨areaIndex (2,4,8),true,(10881/100000)⟩, ⟨areaIndex (2,7,9),true,(126709/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(8361/62500)⟩, ⟨areaIndex (2,3,4),false,(111377/200000)⟩, ⟨areaIndex (2,4,5),false,(2138/3125)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[14, 29, 127, 129, 135, 132, 131],⟨areaIndex (3,8,9),true,(125773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[110, 127, 34, 16, 166, 13, 36],⟨areaIndex (0,2,7),true,(184021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[111, 15, 6, 131, 23, 40],⟨areaIndex (0,5,8),true,(48753/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[112, 16, 7, 132, 22, 35],⟨areaIndex (1,5,8),true,(35177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,5, false⟩,[4, 128, 130, 33, 110, 120],⟨areaIndex (0,5,7),false,(326461/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[5, 129, 131, 34, 133, 9],⟨areaIndex (4,7,9),true,(2433/15625)⟩⟩,
   .regular ⟨.polynomial 57,[168, 33, 9],⟨areaIndex (0,3,4),true,(449359/1000000)⟩⟩, .regular ⟨.polynomial 0,[169, 9, 141],⟨areaIndex (0,3,5),true,(573243/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[168, 5, 137],⟨areaIndex (0,4,5),true,(95253/250000)⟩⟩, .regular ⟨.polynomial 33,[158, 5, 138],⟨areaIndex (1,4,5),true,(72377/200000)⟩⟩,
   .regular ⟨.polynomial 34,[36, 19, 4],⟨areaIndex (1,4,9),true,(415607/1000000)⟩⟩, .regular ⟨.polynomial 36,[152, 19, 5],⟨areaIndex (2,4,9),true,(375421/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(375421/1000000)⟩, ⟨areaIndex (1,4,9),true,(415607/1000000)⟩, ⟨areaIndex (1,4,5),true,(72377/200000)⟩,
   ⟨areaIndex (0,4,5),true,(95253/250000)⟩, ⟨areaIndex (0,3,5),true,(573243/1000000)⟩, ⟨areaIndex (0,3,4),true,(449359/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(2433/15625)⟩, ⟨areaIndex (0,5,7),false,(326461/500000)⟩, ⟨areaIndex (1,5,8),true,(35177/200000)⟩,
   ⟨areaIndex (0,5,8),true,(48753/250000)⟩, ⟨areaIndex (0,2,7),true,(184021/1000000)⟩, ⟨areaIndex (3,8,9),true,(125773/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[18, 20, 136],⟨areaIndex (2,8,9),true,(42397/125000)⟩⟩, .regular ⟨.polynomial 58,[18, 146, 142],⟨areaIndex (3,4,5),true,(280047/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[184, 2, 179, 168, 53],⟨areaIndex (0,2,9),true,(24783/250000)⟩⟩, .regular ⟨.polynomial 39,[27, 3, 0, 58, 57],⟨areaIndex (2,5,9),true,(122053/500000)⟩⟩,
   .regular ⟨.polynomial 5,[182, 148, 8, 159, 91],⟨areaIndex (0,3,9),true,(33117/200000)⟩⟩, .regular ⟨.polynomial 8,[182, 145, 8, 5, 28],⟨areaIndex (0,4,9),true,(301041/500000)⟩⟩,
   .regular ⟨.polynomial 8,[183, 146, 9, 6, 135],⟨areaIndex (2,4,5),true,(469919/1000000)⟩⟩, .regular ⟨.polynomial 8,[136, 30, 10, 7, 147],⟨areaIndex (0,2,4),false,(658039/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[185, 24, 180, 8, 137],⟨areaIndex (2,4,8),true,(55677/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 150, 181, 7, 139],⟨areaIndex (3,4,8),true,(95559/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[182, 150, 4, 151, 140],⟨areaIndex (4,8,9),true,(849/5000)⟩⟩, .regular ⟨.polynomial 42,[138, 34, 13, 11, 151],⟨areaIndex (1,2,4),false,(325617/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(325617/500000)⟩, ⟨areaIndex (4,8,9),true,(849/5000)⟩, ⟨areaIndex (3,4,8),true,(95559/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(55677/500000)⟩, ⟨areaIndex (0,2,4),false,(658039/1000000)⟩, ⟨areaIndex (2,4,5),true,(469919/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(301041/500000)⟩, ⟨areaIndex (0,3,9),true,(33117/200000)⟩, ⟨areaIndex (2,5,9),true,(122053/500000)⟩,
   ⟨areaIndex (0,2,9),true,(24783/250000)⟩, ⟨areaIndex (3,4,5),true,(280047/1000000)⟩, ⟨areaIndex (2,8,9),true,(42397/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[36, 152, 15, 8, 35],⟨areaIndex (0,5,9),true,(5043/10000)⟩⟩, .regular ⟨.polynomial 44,[16, 38, 0, 154, 134],⟨areaIndex (0,5,8),true,(216643/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 39, 58, 155, 135],⟨areaIndex (1,5,8),true,(45663/250000)⟩⟩, .regular ⟨.polynomial 46,[194, 15, 9, 181, 142],⟨areaIndex (0,2,9),true,(105807/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 156, 3, 16, 145],⟨areaIndex (2,5,9),true,(299751/1000000)⟩⟩, .regular ⟨.polynomial 12,[157, 153, 6, 155, 29],⟨areaIndex (4,7,9),true,(157163/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 2, 158, 200, 19, 42, 10],⟨areaIndex (1,5,9),true,(385619/1000000)⟩⟩, .regular ⟨.polynomial 17,[155, 12, 44, 172, 157, 10, 142],⟨areaIndex (5,7,8),true,(68037/500000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 40, 160, 30, 7, 173, 149],⟨areaIndex (2,5,7),true,(254271/1000000)⟩⟩, .regular ⟨.polynomial 51,[199, 48, 25, 174, 45, 36, 108],⟨areaIndex (0,4,7),true,(245929/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[46, 161, 1, 194, 32, 163, 29],⟨areaIndex (2,4,8),true,(14269/125000)⟩⟩, .regular ⟨.polynomial 19,[200, 48, 23, 9, 7, 164, 152],⟨areaIndex (2,5,8),true,(243239/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(243239/1000000)⟩, ⟨areaIndex (2,4,8),true,(14269/125000)⟩, ⟨areaIndex (0,4,7),true,(245929/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(254271/1000000)⟩, ⟨areaIndex (5,7,8),true,(68037/500000)⟩, ⟨areaIndex (1,5,9),true,(385619/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(157163/1000000)⟩, ⟨areaIndex (2,5,9),true,(299751/1000000)⟩, ⟨areaIndex (0,2,9),true,(105807/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(45663/250000)⟩, ⟨areaIndex (0,5,8),true,(216643/1000000)⟩, ⟨areaIndex (0,5,9),true,(5043/10000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 62,[201, 4, 27, 42, 48, 163, 47],⟨areaIndex (0,7,8),true,(192951/1000000)⟩⟩, .regular ⟨.polynomial 53,[202, 163, 28, 45, 49, 7, 48],⟨areaIndex (0,7,9),true,(25831/125000)⟩⟩,
   .regular ⟨.polynomial 54,[204, 162, 200, 25, 36, 37, 39],⟨areaIndex (2,3,7),true,(103083/1000000)⟩⟩, .regular ⟨.polynomial 20,[201, 5, 42],⟨areaIndex (0,3,4),true,(474967/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[200, 14, 169],⟨areaIndex (0,4,5),true,(402643/1000000)⟩⟩, .regular ⟨.polynomial 23,[190, 14, 170],⟨areaIndex (1,4,5),true,(92163/250000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 183, 45],⟨areaIndex (2,3,4),true,(332121/1000000)⟩⟩, .regular ⟨.polynomial 63,[54, 154, 171],⟨areaIndex (2,5,9),false,(150681/250000)⟩⟩,
   .regular ⟨.polynomial 25,[185, 52, 14],⟨areaIndex (2,4,9),true,(47109/125000)⟩⟩, .regular ⟨.polynomial 64,[23, 178, 174],⟨areaIndex (3,4,5),true,(281559/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[175, 173, 14],⟨areaIndex (4,5,7),true,(161037/500000)⟩⟩, .regular ⟨.polynomial 29,[15, 173, 171],⟨areaIndex (5,8,9),true,(161037/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(161037/500000)⟩, ⟨areaIndex (4,5,7),true,(161037/500000)⟩, ⟨areaIndex (3,4,5),true,(281559/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(47109/125000)⟩, ⟨areaIndex (2,5,9),false,(150681/250000)⟩, ⟨areaIndex (2,3,4),true,(332121/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(92163/250000)⟩, ⟨areaIndex (0,4,5),true,(402643/1000000)⟩, ⟨areaIndex (0,3,4),true,(474967/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(103083/1000000)⟩, ⟨areaIndex (0,7,9),true,(25831/125000)⟩, ⟨areaIndex (0,7,8),true,(192951/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[7],⟨areaIndex (0,2,5),true,(402643/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(667879/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31],⟨areaIndex (2,3,4),false,(530081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[170, 54, 17, 213, 23, 194, 6],⟨areaIndex (2,7,9),true,(1039/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[170, 181, 26, 212, 50, 193, 19],⟨areaIndex (2,7,8),true,(31513/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[171, 182, 27, 213, 13, 7],⟨areaIndex (3,4,8),true,(12389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[172, 183, 28, 214, 37, 189, 186],⟨areaIndex (3,8,9),true,(126877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[56, 179, 17, 18, 15, 1, 190],⟨areaIndex (3,4,7),true,(142431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 0, 197, 17, 7, 48, 15],⟨areaIndex (0,5,7),true,(432573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[7, 186, 21, 22, 29, 174, 173],⟨areaIndex (0,8,9),false,(184947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[8, 187, 22, 23, 13, 186],⟨areaIndex (4,8,9),true,(85547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[9, 188, 23, 24, 30, 168],⟨areaIndex (5,8,9),false,(489773/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(489773/1000000)⟩, ⟨areaIndex (4,8,9),true,(85547/500000)⟩, ⟨areaIndex (0,8,9),false,(184947/250000)⟩,
   ⟨areaIndex (0,5,7),true,(432573/1000000)⟩, ⟨areaIndex (3,4,7),true,(142431/1000000)⟩, ⟨areaIndex (3,8,9),true,(126877/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(12389/125000)⟩, ⟨areaIndex (2,7,8),true,(31513/250000)⟩, ⟨areaIndex (2,7,9),true,(1039/8000)⟩,
   ⟨areaIndex (2,3,4),false,(530081/1000000)⟩, ⟨areaIndex (2,4,5),false,(667879/1000000)⟩, ⟨areaIndex (0,2,5),true,(402643/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[169, 186, 30, 13, 225, 11, 32],⟨areaIndex (0,2,7),true,(50087/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[170, 13, 2, 190, 20, 36],⟨areaIndex (0,5,8),true,(229179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[171, 14, 3, 191, 20, 31],⟨areaIndex (1,5,8),true,(100323/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[3, 187, 189, 31, 191, 4],⟨areaIndex (4,7,9),true,(164267/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[226, 30, 8],⟨areaIndex (0,3,4),true,(6017/12500)⟩⟩, .regular ⟨.polynomial 0,[227, 8, 199],⟨areaIndex (0,3,5),true,(618573/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[226, 4, 195],⟨areaIndex (0,4,5),true,(415179/1000000)⟩⟩, .regular ⟨.polynomial 65,[33, 29, 3],⟨areaIndex (0,4,9),true,(154211/250000)⟩⟩,
   .regular ⟨.polynomial 33,[217, 5, 197],⟨areaIndex (1,4,5),true,(193323/500000)⟩⟩, .regular ⟨.polynomial 36,[210, 17, 5],⟨areaIndex (2,4,9),true,(193571/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 18, 194],⟨areaIndex (2,8,9),true,(348927/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 204, 200],⟨areaIndex (3,4,5),true,(35639/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(35639/125000)⟩, ⟨areaIndex (2,8,9),true,(348927/1000000)⟩, ⟨areaIndex (2,4,9),true,(193571/500000)⟩,
   ⟨areaIndex (1,4,5),true,(193323/500000)⟩, ⟨areaIndex (0,4,9),true,(154211/250000)⟩, ⟨areaIndex (0,4,5),true,(415179/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(618573/1000000)⟩, ⟨areaIndex (0,3,4),true,(6017/12500)⟩, ⟨areaIndex (4,7,9),true,(164267/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(100323/500000)⟩, ⟨areaIndex (0,5,8),true,(229179/1000000)⟩, ⟨areaIndex (0,2,7),true,(50087/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 66,[242, 4, 241, 44, 52],⟨areaIndex (0,1,9),true,(109819/1000000)⟩⟩, .regular ⟨.polynomial 4,[243, 3, 238, 227, 49],⟨areaIndex (0,2,9),true,(55307/500000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 4, 0, 55, 54],⟨areaIndex (2,5,9),true,(315877/1000000)⟩⟩, .regular ⟨.polynomial 8,[240, 203, 8, 5, 25],⟨areaIndex (0,4,9),true,(2573/4000)⟩⟩,
   .regular ⟨.polynomial 8,[241, 204, 9, 6, 193],⟨areaIndex (2,4,5),true,(61263/125000)⟩⟩, .regular ⟨.polynomial 8,[194, 27, 10, 7, 205],⟨areaIndex (0,2,4),false,(30599/50000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 207, 238, 6, 196],⟨areaIndex (3,4,8),true,(20083/200000)⟩⟩, .regular ⟨.polynomial 9,[239, 207, 3, 208, 197],⟨areaIndex (4,8,9),true,(175193/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[195, 30, 11, 10, 208],⟨areaIndex (1,2,4),false,(305577/500000)⟩⟩, .regular ⟨.polynomial 43,[32, 209, 14, 6, 31],⟨areaIndex (0,5,9),true,(614751/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[198, 32, 15, 7, 210],⟨areaIndex (0,2,5),false,(654623/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 35, 1, 212, 192],⟨areaIndex (0,5,8),true,(247751/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(247751/1000000)⟩, ⟨areaIndex (0,2,5),false,(654623/1000000)⟩, ⟨areaIndex (0,5,9),true,(614751/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(305577/500000)⟩, ⟨areaIndex (4,8,9),true,(175193/1000000)⟩, ⟨areaIndex (3,4,8),true,(20083/200000)⟩,
   ⟨areaIndex (0,2,4),false,(30599/50000)⟩, ⟨areaIndex (2,4,5),true,(61263/125000)⟩, ⟨areaIndex (0,4,9),true,(2573/4000)⟩,
   ⟨areaIndex (2,5,9),true,(315877/1000000)⟩, ⟨areaIndex (0,2,9),true,(55307/500000)⟩, ⟨areaIndex (0,1,9),true,(109819/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[11, 14, 8, 238, 199],⟨areaIndex (0,2,9),true,(119111/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 213, 3, 15, 202],⟨areaIndex (2,5,9),true,(22863/62500)⟩⟩,
   .regular ⟨.polynomial 67,[0, 210, 15, 212, 26],⟨areaIndex (2,7,9),true,(33929/250000)⟩⟩, .regular ⟨.polynomial 12,[215, 211, 7, 213, 27],⟨areaIndex (4,7,9),true,(33009/200000)⟩⟩,
   .regular ⟨.polynomial 68,[212, 21, 40, 54, 214, 248, 205],⟨areaIndex (5,7,8),true,(72137/500000)⟩⟩, .regular ⟨.polynomial 50,[22, 2, 217, 28, 7, 230, 206],⟨areaIndex (2,5,7),true,(7203/25000)⟩⟩,
   .regular ⟨.polynomial 69,[41, 2, 8, 231, 5, 43, 46],⟨areaIndex (0,4,7),true,(6719/25000)⟩⟩, .regular ⟨.polynomial 70,[42, 11, 5, 251, 6, 220, 207],⟨areaIndex (2,4,8),true,(65959/500000)⟩⟩,
   .regular ⟨.polynomial 19,[257, 44, 22, 8, 7, 221, 209],⟨areaIndex (2,5,8),true,(264409/1000000)⟩⟩, .regular ⟨.polynomial 71,[44, 217, 11, 40, 8, 4, 49],⟨areaIndex (0,7,8),true,(109603/500000)⟩⟩,
   .regular ⟨.polynomial 53,[259, 220, 27, 7, 45, 6, 44],⟨areaIndex (0,7,9),true,(47563/200000)⟩⟩, .regular ⟨.polynomial 54,[261, 219, 257, 24, 34, 40, 37],⟨areaIndex (2,3,7),true,(107997/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(107997/1000000)⟩, ⟨areaIndex (0,7,9),true,(47563/200000)⟩, ⟨areaIndex (0,7,8),true,(109603/500000)⟩,
   ⟨areaIndex (2,5,8),true,(264409/1000000)⟩, ⟨areaIndex (2,4,8),true,(65959/500000)⟩, ⟨areaIndex (0,4,7),true,(6719/25000)⟩,
   ⟨areaIndex (2,5,7),true,(7203/25000)⟩, ⟨areaIndex (5,7,8),true,(72137/500000)⟩, ⟨areaIndex (4,7,9),true,(33009/200000)⟩,
   ⟨areaIndex (2,7,9),true,(33929/250000)⟩, ⟨areaIndex (2,5,9),true,(22863/62500)⟩, ⟨areaIndex (0,2,9),true,(119111/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[258, 5, 40],⟨areaIndex (0,3,4),true,(504191/1000000)⟩⟩, .regular ⟨.polynomial 22,[257, 13, 226],⟨areaIndex (0,4,5),true,(433751/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[4, 3, 222],⟨areaIndex (0,8,9),true,(550021/1000000)⟩⟩, .regular ⟨.polynomial 56,[3, 240, 43],⟨areaIndex (2,3,4),true,(85857/250000)⟩⟩,
   .regular ⟨.polynomial 63,[50, 211, 228],⟨areaIndex (2,5,9),false,(586443/1000000)⟩⟩, .regular ⟨.polynomial 25,[242, 14, 13],⟨areaIndex (2,4,9),true,(393761/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[49, 15, 226],⟨areaIndex (2,8,9),true,(22173/62500)⟩⟩, .regular ⟨.polynomial 64,[24, 236, 232],⟨areaIndex (3,4,5),true,(57283/200000)⟩⟩,
   .regular ⟨.polynomial 26,[233, 231, 15],⟨areaIndex (4,5,7),true,(165137/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 231, 229],⟨areaIndex (5,8,9),true,(165137/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (0,2,5),true,(433751/1000000)⟩⟩, .regular ⟨.polynomial 30,[24],⟨areaIndex (0,4,5),false,(654623/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(654623/1000000)⟩, ⟨areaIndex (0,2,5),true,(433751/1000000)⟩, ⟨areaIndex (5,8,9),true,(165137/500000)⟩,
   ⟨areaIndex (4,5,7),true,(165137/500000)⟩, ⟨areaIndex (3,4,5),true,(57283/200000)⟩, ⟨areaIndex (2,8,9),true,(22173/62500)⟩,
   ⟨areaIndex (2,4,9),true,(393761/1000000)⟩, ⟨areaIndex (2,5,9),false,(586443/1000000)⟩, ⟨areaIndex (2,3,4),true,(85857/250000)⟩,
   ⟨areaIndex (0,8,9),true,(550021/1000000)⟩, ⟨areaIndex (0,4,5),true,(433751/1000000)⟩, ⟨areaIndex (0,3,4),true,(504191/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[8],⟨areaIndex (2,4,5),false,(164143/250000)⟩⟩, .regular ⟨.polynomial 32,[32],⟨areaIndex (2,3,4),false,(63737/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[2, 239, 26, 270, 3, 1],⟨areaIndex (2,5,8),false,(408397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[3, 240, 27, 271, 50, 252, 21],⟨areaIndex (2,7,8),true,(13597/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[4, 241, 28, 272, 15, 8],⟨areaIndex (3,4,8),true,(56159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[55, 237, 18, 19, 6, 2, 12],⟨areaIndex (2,5,7),false,(200479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[56, 238, 19, 20, 17, 1, 249],⟨areaIndex (3,4,7),true,(150901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 0, 256, 19, 8, 49, 17],⟨areaIndex (0,5,7),true,(23373/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[7, 245, 23, 24, 14, 244],⟨areaIndex (4,8,9),true,(48803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[8, 246, 24, 25, 31, 226],⟨areaIndex (5,8,9),false,(227367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[227, 12, 1, 247, 283, 11, 33],⟨areaIndex (0,2,8),true,(313847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[228, 13, 2, 248, 21, 37],⟨areaIndex (0,5,8),true,(260131/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(260131/1000000)⟩, ⟨areaIndex (0,2,8),true,(313847/1000000)⟩, ⟨areaIndex (5,8,9),false,(227367/500000)⟩,
   ⟨areaIndex (4,8,9),true,(48803/250000)⟩, ⟨areaIndex (0,5,7),true,(23373/50000)⟩, ⟨areaIndex (3,4,7),true,(150901/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(200479/500000)⟩, ⟨areaIndex (3,4,8),true,(56159/500000)⟩, ⟨areaIndex (2,7,8),true,(13597/100000)⟩,
   ⟨areaIndex (2,5,8),false,(408397/1000000)⟩, ⟨areaIndex (2,3,4),false,(63737/125000)⟩, ⟨areaIndex (2,4,5),false,(164143/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[2, 244, 246, 31, 13, 1, 35],⟨areaIndex (0,2,7),true,(111643/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,4, false⟩,[3, 245, 247, 32, 23, 281, 238],⟨areaIndex (0,4,7),false,(205151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,9, false⟩,[4, 246, 248, 33, 40, 23],⟨areaIndex (0,7,9),true,(238213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,2,9, false⟩,[5, 247, 249, 34, 37, 20],⟨areaIndex (2,7,9),true,(18421/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[6, 248, 250, 35, 252, 7],⟨areaIndex (4,7,9),true,(181857/1000000)⟩⟩, .regular ⟨.polynomial 1,[285, 5, 254],⟨areaIndex (0,4,5),true,(446131/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[35, 3, 1],⟨areaIndex (0,4,9),true,(68883/100000)⟩⟩, .regular ⟨.polynomial 36,[268, 3, 2],⟨areaIndex (2,4,9),true,(16889/40000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 4, 252],⟨areaIndex (2,8,9),true,(188169/500000)⟩⟩, .regular ⟨.polynomial 66,[299, 2, 298, 44, 51],⟨areaIndex (0,1,9),true,(26417/200000)⟩⟩,
   .regular ⟨.polynomial 74,[23, 3, 45, 4, 246],⟨areaIndex (0,2,4),true,(200733/500000)⟩⟩, .regular ⟨.polynomial 4,[301, 3, 0, 285, 50],⟨areaIndex (0,2,9),true,(125341/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(125341/1000000)⟩, ⟨areaIndex (0,2,4),true,(200733/500000)⟩, ⟨areaIndex (0,1,9),true,(26417/200000)⟩,
   ⟨areaIndex (2,8,9),true,(188169/500000)⟩, ⟨areaIndex (2,4,9),true,(16889/40000)⟩, ⟨areaIndex (0,4,9),true,(68883/100000)⟩,
   ⟨areaIndex (0,4,5),true,(446131/1000000)⟩, ⟨areaIndex (4,7,9),true,(181857/1000000)⟩, ⟨areaIndex (2,7,9),true,(18421/125000)⟩,
   ⟨areaIndex (0,7,9),true,(238213/1000000)⟩, ⟨areaIndex (0,4,7),false,(205151/500000)⟩, ⟨areaIndex (0,2,7),true,(111643/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[25, 4, 0, 55, 31],⟨areaIndex (0,2,4),true,(5213/12500)⟩⟩, .regular ⟨.polynomial 39,[26, 5, 1, 56, 55],⟨areaIndex (2,5,9),true,(199819/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 262, 8, 6, 25],⟨areaIndex (0,4,9),true,(727709/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 18, 295, 7, 252],⟨areaIndex (2,4,8),true,(137669/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 264, 8, 265, 27],⟨areaIndex (4,8,9),true,(102661/500000)⟩⟩, .regular ⟨.polynomial 43,[30, 265, 11, 3, 28],⟨areaIndex (0,5,9),true,(29201/40000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 266, 12, 4, 254],⟨areaIndex (2,4,5),true,(136699/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 11, 4, 293, 254],⟨areaIndex (0,2,9),true,(143679/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 268, 2, 12, 257],⟨areaIndex (2,5,9),true,(465387/1000000)⟩⟩, .regular ⟨.polynomial 67,[0, 265, 12, 267, 23],⟨areaIndex (2,7,9),true,(34429/200000)⟩⟩,
   .regular ⟨.polynomial 12,[270, 266, 5, 268, 24],⟨areaIndex (4,7,9),true,(45981/250000)⟩⟩, .regular ⟨.polynomial 50,[17, 1, 271, 22, 5, 284, 260],⟨areaIndex (2,5,7),true,(341843/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(341843/1000000)⟩, ⟨areaIndex (4,7,9),true,(45981/250000)⟩, ⟨areaIndex (2,7,9),true,(34429/200000)⟩,
   ⟨areaIndex (2,5,9),true,(465387/1000000)⟩, ⟨areaIndex (0,2,9),true,(143679/1000000)⟩, ⟨areaIndex (2,4,5),true,(136699/250000)⟩,
   ⟨areaIndex (0,5,9),true,(29201/40000)⟩, ⟨areaIndex (4,8,9),true,(102661/500000)⟩, ⟨areaIndex (2,4,8),true,(137669/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(727709/1000000)⟩, ⟨areaIndex (2,5,9),true,(199819/500000)⟩, ⟨areaIndex (0,2,4),true,(5213/12500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 69,[37, 1, 6, 285, 4, 39, 22],⟨areaIndex (2,5,9),true,(475559/1000000)⟩⟩, .regular ⟨.polynomial 69,[38, 2, 7, 286, 5, 40, 44],⟨areaIndex (0,4,7),true,(166361/500000)⟩⟩,
   .regular ⟨.polynomial 70,[39, 9, 1, 306, 6, 275, 262],⟨areaIndex (2,4,8),true,(83647/500000)⟩⟩, .regular ⟨.polynomial 76,[313, 4, 309, 19, 26, 282, 264],⟨areaIndex (2,3,7),true,(118177/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[265, 34, 15, 274, 8, 43, 32],⟨areaIndex (2,4,9),false,(56739/100000)⟩⟩, .regular ⟨.polynomial 53,[16, 275, 23, 7, 42, 6, 40],⟨areaIndex (0,7,9),true,(297547/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[11, 274, 279, 8, 3, 276, 39],⟨areaIndex (4,7,9),true,(201813/1000000)⟩⟩, .regular ⟨.polynomial 79,[268, 13, 279],⟨areaIndex (0,4,5),true,(68431/125000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 293, 37],⟨areaIndex (2,3,4),true,(181039/500000)⟩⟩, .regular ⟨.polynomial 63,[44, 4, 281],⟨areaIndex (2,5,9),false,(264981/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (0,2,5),true,(68431/125000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(318961/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(318961/500000)⟩, ⟨areaIndex (0,2,5),true,(68431/125000)⟩, ⟨areaIndex (2,5,9),false,(264981/500000)⟩,
   ⟨areaIndex (2,3,4),true,(181039/500000)⟩, ⟨areaIndex (0,4,5),true,(68431/125000)⟩, ⟨areaIndex (4,7,9),true,(201813/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(297547/1000000)⟩, ⟨areaIndex (2,4,9),false,(56739/100000)⟩, ⟨areaIndex (2,3,7),true,(118177/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(83647/500000)⟩, ⟨areaIndex (0,4,7),true,(166361/500000)⟩, ⟨areaIndex (2,5,9),true,(475559/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[273, 5, 6, 10, 1, 0, 2],⟨areaIndex (2,5,7),false,(162019/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(162019/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 13) (u := 0)
    (index := areaIndex (2,5,7)) (low := (341843/1000000))
    (high := (162019/500000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmmStage0
