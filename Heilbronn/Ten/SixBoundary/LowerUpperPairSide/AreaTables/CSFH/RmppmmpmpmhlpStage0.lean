module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmHLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((140459/1000000),(345503/1000000)), ((108197/1000000),(401859/1000000)), ((289127/500000),(770049/1000000)), ((636371/1000000),(907/1000)), ((289127/500000),(131871/200000)), ((103631/125000),(1)), ((108197/1000000),(20953/40000)), ((165683/1000000),(543709/1000000)), ((6711/10000),(395969/500000)), ((139329/500000),(92821/200000)), ((750337/2000000),(221481/500000)), ((385289/500000),(429477/500000)), ((883989/1000000),(1)), ((28093/200000),(170023/500000))]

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
   Bracket.fact (1,5,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (1,4,6) true, Bracket.fact (1,6,8) false, Bracket.fact (0,2,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(431318825617/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(154594739921/250000000000)⟩, ⟨areaIndex (2,4,8),false,(77395534717/250000000000)⟩,
   ⟨areaIndex (2,3,8),false,(277836972377/500000000000)⟩, ⟨areaIndex (2,3,5),false,(473111189/500000000)⟩, ⟨areaIndex (2,3,4),false,(210873/500000)⟩,
   ⟨areaIndex (1,4,8),false,(15491732449/62500000000)⟩, ⟨areaIndex (1,4,5),false,(131871/200000)⟩, ⟨areaIndex (1,3,5),false,(989937679/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(859541/1000000)⟩, ⟨areaIndex (0,3,9),false,(153307/200000)⟩, ⟨areaIndex (0,3,5),false,(859541/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(35798618897/62500000000)⟩, ⟨areaIndex (0,2,5),false,(661888687509/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(377250515727/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(777883203353/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(71875921059/200000000000)⟩, ⟨areaIndex (0,1,5),false,(345414286719/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(61353080061/125000000000)⟩, ⟨areaIndex (0,1,3),false,(571145622923/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(57167962889/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(95405260079/250000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(30988342733/100000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(61941042471/500000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(16792366071/125000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(289127/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(188395083483/1000000000000)⟩,
   ⟨areaIndex (1,5,8),true,(141486602251/500000000000)⟩, ⟨areaIndex (1,5,7),true,(33519493779/100000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(62237101967/125000000000)⟩, ⟨areaIndex (1,3,8),true,(191785958567/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(712094/1953125)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(909108021/3906250000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(72564340933/400000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(96709/200000)⟩, ⟨areaIndex (0,3,4),true,(56854229113/200000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(289127/500000)⟩, ⟨areaIndex (0,2,3),true,(26701381103/62500000000)⟩, ⟨areaIndex (0,1,9),true,(124164860133/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (431318825617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (154594739921/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (77395534717/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (277836972377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473111189/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (210873/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (15491732449/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (131871/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989937679/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (859541/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (153307/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (859541/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (35798618897/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (661888687509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (377250515727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (777883203353/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (71875921059/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (345414286719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (61353080061/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (571145622923/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (57167962889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (95405260079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (30988342733/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,7,8) false true
      [((1),[8, 11]), ((-1),[3, 8]), ((-1),[11]), ((-1),[9, 10]), ((1),[9]), ((1),[3, 10])] (61941042471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (16792366071/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (289127/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (188395083483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (141486602251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (33519493779/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (62237101967/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (191785958567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (712094/1953125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (909108021/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (72564340933/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (96709/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (56854229113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (289127/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (26701381103/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (124164860133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,8) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,4) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (0,8,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (1,3,5) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (1,5,9) 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .fan (1,8,9) 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .fan (2,3,4) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (3,5,7) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨0,1,4,5,6⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨1,0,2,3,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨1,0,2,5,6⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨1,0,3,5,6⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨1,0,4,5,6⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨1,0,5,6,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨1,0,5,6,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨1,2,5,6,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,1,4,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,1,6,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨6,0,1,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨6,0,1,5,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨8,0,1,3,6⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨8,0,1,6,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨8,1,4,5,6⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,3,5,6,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 1 2 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 2 1 3 4 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 1 4 3 5 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 6 3 5 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 0 1 5 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 4 0 1 5 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 6 0 1 2 3

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 5 8 0 1 3 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 8 2 3 4 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 9 2 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 6 8 1 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,1,2,5)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,1,4,6)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,1,5,6)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,1,5,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,4,6)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,5,6)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,5,6,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,5,6)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,6,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,3,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,5,6,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation66 : Relation := .fan (0,2,3) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,2,3) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,3,6) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (3,5,6) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (4,5,6) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (4,5,7) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨1,0,2,6,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨1,0,4,5,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,1,2,5,6⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨5,0,1,6,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨5,0,2,6,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨5,1,2,6,8⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨5,1,4,6,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,0,1,2,5⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨8,0,1,2,6⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨8,0,1,4,6⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨8,0,1,5,6⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 0 1 2 3 4 6

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 0 8 1 2 4 5

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 0 8 1 3 4 5

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 1 5 3 4 6 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 1 6 0 2 5 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 1 6 0 4 5 8

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 1 8 2 3 4 5

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 2 3 0 1 5 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 2 4 0 1 5 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 2 4 1 5 6 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 2 5 0 1 6 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 3 7 0 1 2 5

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 3 7 0 1 2 8

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 3 7 1 2 4 5

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 3 7 1 4 5 8

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 5 6 0 1 2 3

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 5 6 0 1 4 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 5 8 0 1 2 3

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 5 8 0 1 2 4

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 5 8 1 2 4 7

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 6 8 0 1 2 3

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (0,1,6,8)

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (0,2,5,8)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (0,3,4,7)

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (0,5,7,8)

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (1,3,5,8)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (2,3,5,7)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .fan (2,3,8) 7

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .fan (2,5,9) 7

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨1,0,2,4,8⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨5,0,1,7,8⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .plucker ⟨6,1,2,3,4⟩

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨6,1,3,4,8⟩

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .six 0 1 2 3 6 8

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .six 0 1 2 3 7 8

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .six 1 6 0 2 3 4

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .six 1 6 3 5 7 8

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .six 5 8 0 1 2 7

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .six 5 8 0 2 4 7

def clause139 : Clause := [(relation139.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 64, 56],⟨areaIndex (1,4,6),false,(12193/40000)⟩⟩, .regular ⟨.polynomial 1,[18, 65, 45],⟨areaIndex (0,5,6),false,(31883/200000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 66, 55],⟨areaIndex (1,6,8),false,(8669/50000)⟩⟩, .regular ⟨.polynomial 3,[17, 62, 59],⟨areaIndex (2,4,6),false,(284251/500000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 58, 31],⟨areaIndex (0,4,5),true,(36741/100000)⟩⟩, .regular ⟨.polynomial 5,[57, 56, 26],⟨areaIndex (0,8,9),true,(418731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 48, 37],⟨areaIndex (1,3,5),true,(151909/200000)⟩⟩, .regular ⟨.polynomial 7,[50, 47, 30],⟨areaIndex (1,5,9),true,(260597/500000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 48, 29],⟨areaIndex (1,8,9),true,(74879/200000)⟩⟩, .regular ⟨.polynomial 9,[47, 45, 42],⟨areaIndex (2,3,4),true,(160169/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 48, 46],⟨areaIndex (3,4,7),false,(117873/500000)⟩⟩, .regular ⟨.polynomial 10,[42, 41, 35],⟨areaIndex (3,5,7),true,(154941/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(154941/500000)⟩, ⟨areaIndex (3,4,7),false,(117873/500000)⟩, ⟨areaIndex (2,3,4),true,(160169/500000)⟩,
   ⟨areaIndex (1,8,9),true,(74879/200000)⟩, ⟨areaIndex (1,5,9),true,(260597/500000)⟩, ⟨areaIndex (1,3,5),true,(151909/200000)⟩,
   ⟨areaIndex (0,8,9),true,(418731/1000000)⟩, ⟨areaIndex (0,4,5),true,(36741/100000)⟩, ⟨areaIndex (2,4,6),false,(284251/500000)⟩,
   ⟨areaIndex (1,6,8),false,(8669/50000)⟩, ⟨areaIndex (0,5,6),false,(31883/200000)⟩, ⟨areaIndex (1,4,6),false,(12193/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[78, 69, 77, 73, 25],⟨areaIndex (0,1,3),true,(31003/125000)⟩⟩, .regular ⟨.polynomial 12,[78, 69, 77, 8, 11],⟨areaIndex (0,1,4),true,(23569/62500)⟩⟩,
   .regular ⟨.polynomial 12,[79, 70, 78, 9, 32],⟨areaIndex (0,5,6),true,(122479/1000000)⟩⟩, .regular ⟨.polynomial 13,[81, 8, 80, 65, 34],⟨areaIndex (1,2,5),true,(129983/500000)⟩⟩,
   .regular ⟨.polynomial 14,[82, 62, 79, 66, 35],⟨areaIndex (1,2,8),true,(99373/500000)⟩⟩, .regular ⟨.polynomial 15,[83, 61, 81, 1, 34],⟨areaIndex (1,2,6),true,(95033/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 62, 82, 11, 35],⟨areaIndex (1,3,6),true,(271279/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 63, 83, 64, 36],⟨areaIndex (1,4,6),true,(117793/500000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 62, 83, 64, 17],⟨areaIndex (0,1,5),true,(301439/1000000)⟩⟩, .regular ⟨.polynomial 18,[85, 63, 84, 65, 38],⟨areaIndex (1,6,8),true,(75653/500000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 19, 85, 66, 86],⟨areaIndex (1,5,8),false,(364957/1000000)⟩⟩, .regular ⟨.polynomial 19,[87, 15, 85, 67, 40],⟨areaIndex (1,6,9),true,(173757/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(173757/1000000)⟩, ⟨areaIndex (1,5,8),false,(364957/1000000)⟩, ⟨areaIndex (1,6,8),true,(75653/500000)⟩,
   ⟨areaIndex (0,1,5),true,(301439/1000000)⟩, ⟨areaIndex (1,4,6),true,(117793/500000)⟩, ⟨areaIndex (1,3,6),true,(271279/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(95033/1000000)⟩, ⟨areaIndex (1,2,8),true,(99373/500000)⟩, ⟨areaIndex (1,2,5),true,(129983/500000)⟩,
   ⟨areaIndex (0,5,6),true,(122479/1000000)⟩, ⟨areaIndex (0,1,4),true,(23569/62500)⟩, ⟨areaIndex (0,1,3),true,(31003/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[6, 66, 7, 68, 21],⟨areaIndex (1,2,5),true,(261709/1000000)⟩⟩, .regular ⟨.polynomial 21,[86, 61, 85, 63, 30],⟨areaIndex (0,2,7),true,(221719/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 63, 1, 16, 30],⟨areaIndex (1,2,4),true,(129551/500000)⟩⟩, .regular ⟨.polynomial 23,[77, 63, 0, 65, 32],⟨areaIndex (1,2,7),true,(118657/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[67, 64, 66, 65, 33],⟨areaIndex (2,5,7),true,(280547/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 56, 24, 71, 36],⟨areaIndex (0,5,8),true,(200197/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 72, 0, 74, 47],⟨areaIndex (5,6,8),true,(154239/1000000)⟩⟩, .regular ⟨.polynomial 27,[29, 30, 87, 75, 95],⟨areaIndex (4,5,6),false,(429513/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 1, 85, 76, 29],⟨areaIndex (0,5,6),true,(132617/1000000)⟩⟩, .regular ⟨.polynomial 28,[31, 30, 86, 77, 97],⟨areaIndex (5,6,8),false,(102099/500000)⟩⟩,
   .regular ⟨.polynomial 29,[97, 66, 89, 80, 40],⟨areaIndex (0,3,8),true,(248597/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 13, 88, 81, 51],⟨areaIndex (3,6,8),true,(50981/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(50981/250000)⟩, ⟨areaIndex (0,3,8),true,(248597/1000000)⟩, ⟨areaIndex (5,6,8),false,(102099/500000)⟩,
   ⟨areaIndex (0,5,6),true,(132617/1000000)⟩, ⟨areaIndex (4,5,6),false,(429513/1000000)⟩, ⟨areaIndex (5,6,8),true,(154239/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(200197/1000000)⟩, ⟨areaIndex (2,5,7),true,(280547/1000000)⟩, ⟨areaIndex (1,2,7),true,(118657/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(129551/500000)⟩, ⟨areaIndex (0,2,7),true,(221719/1000000)⟩, ⟨areaIndex (1,2,5),true,(261709/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 31,[99, 63, 91, 78, 42],⟨areaIndex (0,5,8),true,(52713/250000)⟩⟩, .regular ⟨.polynomial 32,[90, 28, 31, 15, 53],⟨areaIndex (6,8,9),true,(273179/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[80, 63, 16, 65, 4],⟨areaIndex (1,4,8),true,(49447/250000)⟩⟩, .regular ⟨.polynomial 33,[81, 64, 17, 66, 45],⟨areaIndex (5,6,8),true,(162941/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[71, 2, 4, 62, 6],⟨areaIndex (3,8,9),true,(217291/1000000)⟩⟩, .regular ⟨.polynomial 35,[74, 107, 77, 28, 79, 27, 46],⟨areaIndex (0,1,7),true,(167471/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[90, 16, 75, 108, 89, 102, 57],⟨areaIndex (1,4,7),true,(189113/1000000)⟩⟩, .regular ⟨.polynomial 37,[31, 4, 67, 91, 74, 0, 50],⟨areaIndex (3,7,8),true,(85527/500000)⟩⟩,
   .regular ⟨.polynomial 38,[75, 20, 66, 25, 3, 88, 41],⟨areaIndex (3,5,9),true,(88817/250000)⟩⟩, .regular ⟨.polynomial 39,[89, 105, 12, 18, 109, 82, 62],⟨areaIndex (2,4,6),true,(410859/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[90, 104, 13, 94, 110, 80, 63],⟨areaIndex (3,4,6),true,(241557/1000000)⟩⟩, .regular ⟨.polynomial 41,[113, 0, 97, 103, 108, 27, 43],⟨areaIndex (0,1,3),true,(65549/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(65549/250000)⟩, ⟨areaIndex (3,4,6),true,(241557/1000000)⟩, ⟨areaIndex (2,4,6),true,(410859/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(88817/250000)⟩, ⟨areaIndex (3,7,8),true,(85527/500000)⟩, ⟨areaIndex (1,4,7),true,(189113/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(167471/1000000)⟩, ⟨areaIndex (3,8,9),true,(217291/1000000)⟩, ⟨areaIndex (5,6,8),true,(162941/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(49447/250000)⟩, ⟨areaIndex (6,8,9),true,(273179/1000000)⟩, ⟨areaIndex (0,5,8),true,(52713/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 42,[0, 72, 95, 11, 6, 79, 25],⟨areaIndex (0,3,7),true,(163219/1000000)⟩⟩, .regular ⟨.polynomial 43,[39, 73, 85, 80, 87, 76, 38],⟨areaIndex (2,5,8),true,(99873/500000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 73, 86, 5, 88, 76, 51],⟨areaIndex (3,4,7),true,(158999/1000000)⟩⟩, .regular ⟨.polynomial 45,[99, 11, 85, 29, 44, 76, 58],⟨areaIndex (3,6,8),true,(218571/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[72, 31, 65],⟨areaIndex (1,2,5),false,(294561/500000)⟩⟩, .regular ⟨.polynomial 47,[117, 109, 33],⟨areaIndex (0,1,4),true,(210793/500000)⟩⟩,
   .regular ⟨.polynomial 48,[118, 21, 98],⟨areaIndex (0,1,5),true,(318617/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 71, 97],⟨areaIndex (0,5,8),true,(24221/100000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 7, 94],⟨areaIndex (0,2,3),true,(238969/500000)⟩⟩, .regular ⟨.polynomial 51,[116, 113, 11],⟨areaIndex (0,2,4),true,(596859/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[114, 56, 26],⟨areaIndex (0,4,5),false,(61991/125000)⟩⟩, .regular ⟨.polynomial 53,[114, 3, 86],⟨areaIndex (0,4,5),true,(42821/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(42821/100000)⟩, ⟨areaIndex (0,4,5),false,(61991/125000)⟩, ⟨areaIndex (0,2,4),true,(596859/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(238969/500000)⟩, ⟨areaIndex (0,5,8),true,(24221/100000)⟩, ⟨areaIndex (0,1,5),true,(318617/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(210793/500000)⟩, ⟨areaIndex (1,2,5),false,(294561/500000)⟩, ⟨areaIndex (3,6,8),true,(218571/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(158999/1000000)⟩, ⟨areaIndex (2,5,8),true,(99873/500000)⟩, ⟨areaIndex (0,3,7),true,(163219/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 54,[58, 113, 26],⟨areaIndex (0,5,8),false,(270613/1000000)⟩⟩, .regular ⟨.polynomial 55,[33, 108, 99],⟨areaIndex (1,2,3),true,(304657/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[61, 106, 30],⟨areaIndex (1,4,5),false,(320669/500000)⟩⟩, .regular ⟨.polynomial 57,[24, 105, 90],⟨areaIndex (1,4,5),true,(573761/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[108, 106, 30],⟨areaIndex (1,6,8),true,(6871/40000)⟩⟩, .regular ⟨.polynomial 58,[109, 62, 31],⟨areaIndex (1,5,8),false,(142289/500000)⟩⟩,
   .regular ⟨.polynomial 58,[110, 108, 63],⟨areaIndex (5,6,8),true,(202593/1000000)⟩⟩, .regular ⟨.polynomial 59,[105, 103, 16],⟨areaIndex (2,3,4),true,(344999/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[99, 16, 1],⟨areaIndex (3,5,6),true,(128541/250000)⟩⟩, .regular ⟨.polynomial 61,[100, 25, 93],⟨areaIndex (3,5,7),true,(178527/500000)⟩⟩,
   .regular ⟨.polynomial 62,[8],⟨areaIndex (1,2,5),true,(304657/1000000)⟩⟩, .regular ⟨.polynomial 62,[18],⟨areaIndex (1,2,3),false,(294561/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(294561/500000)⟩, ⟨areaIndex (1,2,5),true,(304657/1000000)⟩, ⟨areaIndex (3,5,7),true,(178527/500000)⟩,
   ⟨areaIndex (3,5,6),true,(128541/250000)⟩, ⟨areaIndex (2,3,4),true,(344999/1000000)⟩, ⟨areaIndex (5,6,8),true,(202593/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(142289/500000)⟩, ⟨areaIndex (1,6,8),true,(6871/40000)⟩, ⟨areaIndex (1,4,5),true,(573761/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(320669/500000)⟩, ⟨areaIndex (1,2,3),true,(304657/1000000)⟩, ⟨areaIndex (0,5,8),false,(270613/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 63,[106],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 64,[5],⟨areaIndex (2,4,5),false,(655001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,0,5, true⟩,[92, 54, 130, 138, 19, 14],⟨areaIndex (0,5,6),true,(70753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[92, 119, 0, 139, 27, 68],⟨areaIndex (1,3,6),true,(55019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[93, 120, 1, 140, 22, 12],⟨areaIndex (1,4,6),true,(267989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[94, 121, 2, 141, 20, 15, 116],⟨areaIndex (2,3,6),true,(228069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[95, 122, 3, 142, 20, 51, 115],⟨areaIndex (2,4,6),true,(435969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[96, 123, 4, 143, 137, 127, 113],⟨areaIndex (3,4,6),true,(255761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[97, 124, 5, 144, 31, 127, 10],⟨areaIndex (3,6,7),true,(183/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,8, false⟩,[97, 16, 134, 145, 97],⟨areaIndex (0,6,8),false,(18921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, true⟩,[98, 17, 135, 146, 100, 88],⟨areaIndex (1,4,6),false,(150469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,5, true⟩,[99, 18, 136, 147, 100, 125],⟨areaIndex (1,5,6),false,(18683/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,6),false,(18683/200000)⟩, ⟨areaIndex (1,4,6),false,(150469/500000)⟩, ⟨areaIndex (0,6,8),false,(18921/200000)⟩,
   ⟨areaIndex (3,6,7),true,(183/1000)⟩, ⟨areaIndex (3,4,6),true,(255761/1000000)⟩, ⟨areaIndex (2,4,6),true,(435969/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(228069/500000)⟩, ⟨areaIndex (1,4,6),true,(267989/1000000)⟩, ⟨areaIndex (1,3,6),true,(55019/200000)⟩,
   ⟨areaIndex (0,5,6),true,(70753/500000)⟩, ⟨areaIndex (2,4,5),false,(655001/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,4,8, false⟩,[100, 19, 137, 148, 139, 45],⟨areaIndex (4,6,8),true,(19127/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[95, 114, 136, 36, 151, 23, 134],⟨areaIndex (1,2,7),true,(118679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[27, 113, 30, 141, 100, 99],⟨areaIndex (0,2,8),false,(119129/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[28, 114, 31, 142, 39, 135, 80],⟨areaIndex (1,3,8),true,(12671/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[16, 126, 135, 2, 11, 9, 8],⟨areaIndex (4,6,7),true,(286139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[97, 120, 131, 1, 41, 100],⟨areaIndex (0,3,8),false,(25423/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[27, 117, 132, 51, 19, 16],⟨areaIndex (2,5,8),false,(3923/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[28, 118, 133, 52, 5, 127, 62],⟨areaIndex (2,7,8),true,(154563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[29, 119, 134, 53, 139, 41, 22],⟨areaIndex (3,7,8),true,(101777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[98, 42, 129, 131, 36, 35],⟨areaIndex (0,2,7),true,(47401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[99, 43, 130, 132, 109, 152],⟨areaIndex (0,3,7),false,(186067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[100, 44, 131, 133, 109, 107],⟨areaIndex (0,4,7),false,(548053/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(548053/1000000)⟩, ⟨areaIndex (0,3,7),false,(186067/500000)⟩, ⟨areaIndex (0,2,7),true,(47401/200000)⟩,
   ⟨areaIndex (3,7,8),true,(101777/500000)⟩, ⟨areaIndex (2,7,8),true,(154563/1000000)⟩, ⟨areaIndex (2,5,8),false,(3923/12500)⟩,
   ⟨areaIndex (0,3,8),false,(25423/50000)⟩, ⟨areaIndex (4,6,7),true,(286139/1000000)⟩, ⟨areaIndex (1,3,8),true,(12671/31250)⟩,
   ⟨areaIndex (0,2,8),false,(119129/200000)⟩, ⟨areaIndex (1,2,7),true,(118679/1000000)⟩, ⟨areaIndex (4,6,8),true,(19127/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[101, 45, 132, 134, 25, 89, 32],⟨areaIndex (1,5,7),true,(92861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[102, 46, 133, 135, 19, 18],⟨areaIndex (2,6,7),true,(2459/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[103, 47, 134, 136, 25, 132],⟨areaIndex (3,5,7),false,(121621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[26, 29, 70, 137, 37, 28],⟨areaIndex (1,2,7),true,(3921/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,8, false⟩,[103, 7, 8, 138, 13, 10],⟨areaIndex (0,7,8),false,(94341/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, false⟩,[101, 122, 136, 9, 10, 102],⟨areaIndex (2,5,7),false,(209691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,1,3, false⟩,[70, 35, 17, 129, 150, 95, 26],⟨areaIndex (1,3,8),true,(53147/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[71, 36, 18, 130, 139, 74, 5],⟨areaIndex (2,7,8),true,(4913/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,6, true⟩,[72, 37, 19, 131, 24, 35],⟨areaIndex (3,6,8),true,(2939/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,4,7, true⟩,[73, 38, 20, 132, 133, 16],⟨areaIndex (4,7,8),true,(65477/500000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 130],⟨areaIndex (2,3,5),true,(378533/500000)⟩⟩, .regular ⟨.polynomial 0,[171, 163, 30],⟨areaIndex (0,1,4),true,(453989/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(453989/1000000)⟩, ⟨areaIndex (2,3,5),true,(378533/500000)⟩, ⟨areaIndex (4,7,8),true,(65477/500000)⟩,
   ⟨areaIndex (3,6,8),true,(2939/12500)⟩, ⟨areaIndex (2,7,8),true,(4913/31250)⟩, ⟨areaIndex (1,3,8),true,(53147/125000)⟩,
   ⟨areaIndex (2,5,7),false,(209691/500000)⟩, ⟨areaIndex (0,7,8),false,(94341/200000)⟩, ⟨areaIndex (1,2,7),true,(3921/31250)⟩,
   ⟨areaIndex (3,5,7),false,(121621/250000)⟩, ⟨areaIndex (2,6,7),true,(2459/12500)⟩, ⟨areaIndex (1,5,7),true,(92861/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[172, 161, 43],⟨areaIndex (0,1,8),true,(14311/40000)⟩⟩, .regular ⟨.polynomial 66,[15, 60, 147],⟨areaIndex (0,2,3),true,(61653/125000)⟩⟩,
   .regular ⟨.polynomial 3,[169, 166, 31],⟨areaIndex (0,2,4),true,(621969/1000000)⟩⟩, .regular ⟨.polynomial 67,[11, 158, 149],⟨areaIndex (1,2,3),true,(19467/62500)⟩⟩,
   .regular ⟨.polynomial 6,[9, 154, 143],⟨areaIndex (1,3,5),true,(801149/1000000)⟩⟩, .regular ⟨.polynomial 68,[151, 15, 32],⟨areaIndex (2,3,6),true,(5909/12500)⟩⟩,
   .regular ⟨.polynomial 69,[145, 9, 47],⟨areaIndex (3,5,6),true,(530713/1000000)⟩⟩, .regular ⟨.polynomial 70,[142, 30, 48],⟨areaIndex (4,5,6),true,(97807/250000)⟩⟩,
   .regular ⟨.polynomial 71,[143, 10, 140],⟨areaIndex (4,5,7),true,(158477/500000)⟩⟩, .regular ⟨.polynomial 14,[183, 14, 8, 5, 136],⟨areaIndex (1,2,8),true,(132171/500000)⟩⟩,
   .regular ⟨.polynomial 72,[184, 53, 182, 0, 134],⟨areaIndex (1,2,6),true,(56429/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 163, 183, 55, 136],⟨areaIndex (1,4,6),true,(276713/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(276713/1000000)⟩, ⟨areaIndex (1,2,6),true,(56429/500000)⟩, ⟨areaIndex (1,2,8),true,(132171/500000)⟩,
   ⟨areaIndex (4,5,7),true,(158477/500000)⟩, ⟨areaIndex (4,5,6),true,(97807/250000)⟩, ⟨areaIndex (3,5,6),true,(530713/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(5909/12500)⟩, ⟨areaIndex (1,3,5),true,(801149/1000000)⟩, ⟨areaIndex (1,2,3),true,(19467/62500)⟩,
   ⟨areaIndex (0,2,4),true,(621969/1000000)⟩, ⟨areaIndex (0,2,3),true,(61653/125000)⟩, ⟨areaIndex (0,1,8),true,(14311/40000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 73,[138, 54, 137, 126, 11],⟨areaIndex (1,4,5),false,(39357/62500)⟩⟩, .regular ⟨.polynomial 18,[185, 163, 12, 165, 118],⟨areaIndex (0,1,5),true,(343693/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[186, 164, 13, 166, 139],⟨areaIndex (1,6,8),true,(43129/250000)⟩⟩, .regular ⟨.polynomial 20,[4, 165, 5, 167, 120],⟨areaIndex (1,2,5),true,(162993/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 160, 13, 162, 129],⟨areaIndex (0,2,7),true,(245913/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 162, 1, 57, 52],⟨areaIndex (1,2,4),true,(161287/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 162, 164, 163, 131],⟨areaIndex (2,5,7),true,(294453/1000000)⟩⟩, .regular ⟨.polynomial 74,[1, 11, 7, 164, 6],⟨areaIndex (2,4,6),true,(454509/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[2, 11, 64, 164, 54],⟨areaIndex (1,4,7),true,(118779/500000)⟩⟩, .regular ⟨.polynomial 76,[61, 13, 1, 163, 55],⟨areaIndex (3,4,6),true,(135299/500000)⟩⟩,
   .regular ⟨.polynomial 77,[8, 63, 69, 46, 64],⟨areaIndex (0,5,6),true,(77923/500000)⟩⟩, .regular ⟨.polynomial 77,[9, 64, 129, 65, 47],⟨areaIndex (0,5,8),true,(259741/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(259741/1000000)⟩, ⟨areaIndex (0,5,6),true,(77923/500000)⟩, ⟨areaIndex (3,4,6),true,(135299/500000)⟩,
   ⟨areaIndex (1,4,7),true,(118779/500000)⟩, ⟨areaIndex (2,4,6),true,(454509/1000000)⟩, ⟨areaIndex (2,5,7),true,(294453/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(161287/500000)⟩, ⟨areaIndex (0,2,7),true,(245913/1000000)⟩, ⟨areaIndex (1,2,5),true,(162993/500000)⟩,
   ⟨areaIndex (1,6,8),true,(43129/250000)⟩, ⟨areaIndex (0,1,5),true,(343693/1000000)⟩, ⟨areaIndex (1,4,5),false,(39357/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 78,[145, 98, 1, 82, 0],⟨areaIndex (2,5,6),false,(200251/500000)⟩⟩, .regular ⟨.polynomial 79,[67, 0, 177, 83, 66],⟨areaIndex (1,2,5),false,(117721/250000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 158, 37, 165, 68],⟨areaIndex (3,5,7),true,(413549/1000000)⟩⟩, .regular ⟨.polynomial 81,[179, 162, 177, 19, 101],⟨areaIndex (1,4,5),true,(584511/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 160, 39, 163, 70],⟨areaIndex (4,5,7),true,(10711/31250)⟩⟩, .regular ⟨.polynomial 83,[30, 161, 10, 168, 38],⟨areaIndex (2,5,8),true,(25127/125000)⟩⟩,
   .regular ⟨.polynomial 27,[202, 22, 194, 182, 136],⟨areaIndex (1,4,6),true,(28249/100000)⟩⟩, .regular ⟨.polynomial 28,[203, 72, 192, 183, 136],⟨areaIndex (0,5,6),true,(79277/500000)⟩⟩,
   .regular ⟨.polynomial 28,[138, 137, 193, 184, 73],⟨areaIndex (0,1,6),false,(93737/1000000)⟩⟩, .regular ⟨.polynomial 84,[188, 14, 44, 179, 42],⟨areaIndex (1,2,7),true,(145049/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[180, 5, 178, 7, 131],⟨areaIndex (2,5,7),true,(149177/500000)⟩⟩, .regular ⟨.polynomial 85,[181, 6, 179, 8, 41],⟨areaIndex (3,4,7),true,(167713/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(167713/1000000)⟩, ⟨areaIndex (2,5,7),true,(149177/500000)⟩, ⟨areaIndex (1,2,7),true,(145049/1000000)⟩,
   ⟨areaIndex (0,1,6),false,(93737/1000000)⟩, ⟨areaIndex (0,5,6),true,(79277/500000)⟩, ⟨areaIndex (1,4,6),true,(28249/100000)⟩,
   ⟨areaIndex (2,5,8),true,(25127/125000)⟩, ⟨areaIndex (4,5,7),true,(10711/31250)⟩, ⟨areaIndex (1,4,5),true,(584511/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(413549/1000000)⟩, ⟨areaIndex (1,2,5),false,(117721/250000)⟩, ⟨areaIndex (2,5,6),false,(200251/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 86,[57, 78, 35, 6, 12],⟨areaIndex (1,2,8),false,(375717/1000000)⟩⟩, .regular ⟨.polynomial 87,[58, 142, 63, 0, 36],⟨areaIndex (2,6,8),false,(388003/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 173, 201, 188, 85],⟨areaIndex (1,4,8),true,(110101/500000)⟩⟩, .regular ⟨.polynomial 31,[86, 153, 38, 174, 189],⟨areaIndex (0,4,8),false,(59729/500000)⟩⟩,
   .regular ⟨.polynomial 88,[203, 25, 201, 1, 164],⟨areaIndex (4,6,8),true,(101627/1000000)⟩⟩, .regular ⟨.polynomial 89,[40, 82, 67, 83, 146],⟨areaIndex (0,5,8),true,(32847/125000)⟩⟩,
   .regular ⟨.polynomial 90,[20, 216, 36, 42, 155, 9, 146],⟨areaIndex (0,1,3),true,(352227/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 217, 187, 0, 189, 43, 156],⟨areaIndex (0,1,7),true,(107381/500000)⟩⟩,
   .regular ⟨.polynomial 91,[26, 2, 189, 43, 28, 207, 31],⟨areaIndex (0,2,8),true,(511291/1000000)⟩⟩, .regular ⟨.polynomial 92,[201, 3, 187, 44, 40, 208, 32],⟨areaIndex (0,3,8),true,(3233/10000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 7, 178, 202, 185, 25, 33],⟨areaIndex (3,7,8),true,(116771/500000)⟩⟩, .regular ⟨.polynomial 93,[25, 197, 6, 42, 187, 199, 34],⟨areaIndex (3,6,8),true,(264627/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(264627/1000000)⟩, ⟨areaIndex (3,7,8),true,(116771/500000)⟩, ⟨areaIndex (0,3,8),true,(3233/10000)⟩,
   ⟨areaIndex (0,2,8),true,(511291/1000000)⟩, ⟨areaIndex (0,1,7),true,(107381/500000)⟩, ⟨areaIndex (0,1,3),true,(352227/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(32847/125000)⟩, ⟨areaIndex (4,6,8),true,(101627/1000000)⟩, ⟨areaIndex (0,4,8),false,(59729/500000)⟩,
   ⟨areaIndex (1,4,8),true,(110101/500000)⟩, ⟨areaIndex (2,6,8),false,(388003/1000000)⟩, ⟨areaIndex (1,2,8),false,(375717/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 94,[18, 220, 6, 37, 3, 200, 153],⟨areaIndex (0,2,5),true,(177/320)⟩⟩, .regular ⟨.polynomial 95,[96, 74, 9, 73, 184, 221, 34],⟨areaIndex (0,4,5),false,(48661/100000)⟩⟩,
   .regular ⟨.polynomial 96,[90, 200, 192, 40, 51, 11, 84],⟨areaIndex (1,3,8),true,(441093/1000000)⟩⟩, .regular ⟨.polynomial 97,[9, 47, 50, 52, 176, 162, 93],⟨areaIndex (0,2,3),true,(282469/500000)⟩⟩,
   .regular ⟨.polynomial 98,[177, 162, 94, 174, 51, 197, 10],⟨areaIndex (1,2,4),false,(6824/15625)⟩⟩, .regular ⟨.polynomial 99,[94, 35, 38, 198, 77, 163, 95],⟨areaIndex (2,4,6),true,(478567/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[159, 175, 80, 28, 226, 24, 53],⟨areaIndex (2,5,6),false,(196509/500000)⟩⟩, .regular ⟨.polynomial 101,[229, 28, 6, 210, 41, 201, 68],⟨areaIndex (1,2,5),true,(327473/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[230, 9, 11, 211, 55, 202, 69],⟨areaIndex (1,2,8),true,(8611/31250)⟩⟩, .regular ⟨.polynomial 103,[202, 212, 29, 203, 1, 21, 66],⟨areaIndex (1,2,4),true,(335177/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[193, 213, 208, 22, 19, 31, 45],⟨areaIndex (3,7,8),true,(14607/62500)⟩⟩, .regular ⟨.polynomial 105,[233, 52, 55, 27, 7, 211, 4],⟨areaIndex (0,1,3),true,(9623/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(9623/25000)⟩, ⟨areaIndex (3,7,8),true,(14607/62500)⟩, ⟨areaIndex (1,2,4),true,(335177/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(8611/31250)⟩, ⟨areaIndex (1,2,5),true,(327473/1000000)⟩, ⟨areaIndex (2,5,6),false,(196509/500000)⟩,
   ⟨areaIndex (2,4,6),true,(478567/1000000)⟩, ⟨areaIndex (1,2,4),false,(6824/15625)⟩, ⟨areaIndex (0,2,3),true,(282469/500000)⟩,
   ⟨areaIndex (1,3,8),true,(441093/1000000)⟩, ⟨areaIndex (0,4,5),false,(48661/100000)⟩, ⟨areaIndex (0,2,5),true,(177/320)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 106,[186, 134, 174, 166, 20, 84, 59],⟨areaIndex (4,5,6),false,(42177/100000)⟩⟩, .regular ⟨.polynomial 107,[235, 200, 57, 19, 1, 31, 103],⟨areaIndex (0,2,3),true,(73737/125000)⟩⟩,
   .regular ⟨.polynomial 108,[184, 104, 236, 197, 4, 20, 62],⟨areaIndex (2,5,8),false,(129947/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 195, 218, 21, 19, 202, 105],⟨areaIndex (0,3,7),true,(281851/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[6, 196, 208, 214, 30, 199, 1],⟨areaIndex (1,4,7),true,(273101/1000000)⟩⟩, .regular ⟨.polynomial 43,[105, 197, 209, 204, 211, 200, 2],⟨areaIndex (3,4,7),true,(190011/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[106, 198, 210, 205, 212, 201, 163],⟨areaIndex (2,5,8),true,(8379/40000)⟩⟩, .regular ⟨.polynomial 110,[241, 19, 63, 228, 5, 52, 29],⟨areaIndex (0,1,3),true,(400367/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[240, 232, 37],⟨areaIndex (0,1,4),true,(46849/100000)⟩⟩, .regular ⟨.polynomial 48,[241, 37, 221],⟨areaIndex (0,1,5),true,(172277/500000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 194, 220],⟨areaIndex (0,5,8),true,(268147/1000000)⟩⟩, .regular ⟨.polynomial 111,[243, 232, 56],⟨areaIndex (0,1,8),true,(89629/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(89629/250000)⟩, ⟨areaIndex (0,5,8),true,(268147/1000000)⟩, ⟨areaIndex (0,1,5),true,(172277/500000)⟩,
   ⟨areaIndex (0,1,4),true,(46849/100000)⟩, ⟨areaIndex (0,1,3),true,(400367/1000000)⟩, ⟨areaIndex (2,5,8),true,(8379/40000)⟩,
   ⟨areaIndex (3,4,7),true,(190011/1000000)⟩, ⟨areaIndex (1,4,7),true,(273101/1000000)⟩, ⟨areaIndex (0,3,7),true,(281851/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(129947/500000)⟩, ⟨areaIndex (0,2,3),true,(73737/125000)⟩, ⟨areaIndex (4,5,6),false,(42177/100000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[55, 8, 218],⟨areaIndex (0,2,3),true,(155191/250000)⟩⟩, .regular ⟨.polynomial 51,[240, 237, 19],⟨areaIndex (0,2,4),true,(664567/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[95, 121, 7],⟨areaIndex (0,2,5),false,(656783/1000000)⟩⟩, .regular ⟨.polynomial 113,[11, 87, 172],⟨areaIndex (0,3,4),false,(125487/250000)⟩⟩,
   .regular ⟨.polynomial 53,[239, 5, 211],⟨areaIndex (0,4,5),true,(454147/1000000)⟩⟩, .regular ⟨.polynomial 114,[124, 84, 209],⟨areaIndex (0,5,7),false,(324659/500000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 233, 224],⟨areaIndex (1,2,3),true,(331049/1000000)⟩⟩, .regular ⟨.polynomial 115,[28, 229, 218],⟨areaIndex (1,3,5),true,(408533/500000)⟩⟩,
   .regular ⟨.polynomial 56,[105, 232, 19],⟨areaIndex (1,4,5),false,(157427/250000)⟩⟩, .regular ⟨.polynomial 57,[42, 231, 216],⟨areaIndex (1,4,5),true,(23847/40000)⟩⟩,
   .regular ⟨.polynomial 59,[228, 226, 16],⟨areaIndex (2,3,4),true,(376011/1000000)⟩⟩, .regular ⟨.polynomial 116,[229, 48, 56],⟨areaIndex (2,3,5),true,(804903/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(804903/1000000)⟩, ⟨areaIndex (2,3,4),true,(376011/1000000)⟩, ⟨areaIndex (1,4,5),true,(23847/40000)⟩,
   ⟨areaIndex (1,4,5),false,(157427/250000)⟩, ⟨areaIndex (1,3,5),true,(408533/500000)⟩, ⟨areaIndex (1,2,3),true,(331049/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(324659/500000)⟩, ⟨areaIndex (0,4,5),true,(454147/1000000)⟩, ⟨areaIndex (0,3,4),false,(125487/250000)⟩,
   ⟨areaIndex (0,2,5),false,(656783/1000000)⟩, ⟨areaIndex (0,2,4),true,(664567/1000000)⟩, ⟨areaIndex (0,2,3),true,(155191/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 61,[223, 25, 216],⟨areaIndex (3,5,7),true,(6558/15625)⟩⟩, .regular ⟨.polynomial 62,[6],⟨areaIndex (1,2,5),true,(331049/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[3],⟨areaIndex (2,4,5),false,(623989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,1,2, false⟩,[213, 56, 251, 259, 261, 29],⟨areaIndex (1,2,6),true,(117033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,2,4, true⟩,[214, 57, 252, 260, 210, 35],⟨areaIndex (2,4,6),false,(137833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,8, false⟩,[214, 241, 57, 261, 213, 18],⟨areaIndex (0,6,8),false,(2927/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,3, false⟩,[215, 242, 58, 262, 22, 10],⟨areaIndex (1,3,6),true,(327783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,4, false⟩,[216, 243, 59, 263, 22, 9],⟨areaIndex (1,4,6),true,(71663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,8, false⟩,[217, 244, 60, 264, 20, 242],⟨areaIndex (1,6,8),true,(34543/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,3, false⟩,[218, 245, 61, 265, 20, 14, 9],⟨areaIndex (2,3,6),true,(536633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,4, false⟩,[219, 246, 62, 266, 20, 36, 239],⟨areaIndex (2,4,6),true,(489309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[220, 247, 63, 267, 31, 250, 10],⟨areaIndex (3,6,7),true,(231811/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(231811/1000000)⟩, ⟨areaIndex (2,4,6),true,(489309/1000000)⟩, ⟨areaIndex (2,3,6),true,(536633/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(34543/200000)⟩, ⟨areaIndex (1,4,6),true,(71663/250000)⟩, ⟨areaIndex (1,3,6),true,(327783/1000000)⟩,
   ⟨areaIndex (0,6,8),false,(2927/31250)⟩, ⟨areaIndex (2,4,6),false,(137833/250000)⟩, ⟨areaIndex (1,2,6),true,(117033/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(623989/1000000)⟩, ⟨areaIndex (1,2,5),true,(331049/1000000)⟩, ⟨areaIndex (3,5,7),true,(6558/15625)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,4,5, true⟩,[221, 248, 64, 268, 46, 15],⟨areaIndex (4,5,6),false,(421637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,1, true⟩,[221, 4, 258, 269, 221],⟨areaIndex (0,1,6),false,(18733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,4,8, false⟩,[222, 5, 259, 270, 261, 59],⟨areaIndex (4,6,8),true,(50839/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[49, 234, 28, 262, 221, 24],⟨areaIndex (0,2,8),false,(591627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[50, 235, 29, 263, 36, 34, 15],⟨areaIndex (3,7,8),true,(251463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[20, 236, 251, 62, 67, 245, 66],⟨areaIndex (2,7,8),true,(172497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[215, 36, 246, 248, 276, 34, 33],⟨areaIndex (0,1,7),true,(121789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[216, 37, 247, 249, 30, 29],⟨areaIndex (0,2,7),true,(28343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[217, 38, 248, 250, 226, 28],⟨areaIndex (0,4,7),false,(266217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[218, 39, 249, 251, 19, 25, 23],⟨areaIndex (1,5,7),true,(124171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,6, true⟩,[219, 40, 250, 252, 18, 15, 14],⟨areaIndex (1,6,7),true,(50227/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[220, 41, 251, 253, 23, 252],⟨areaIndex (2,5,7),true,(152501/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(152501/500000)⟩, ⟨areaIndex (1,6,7),true,(50227/250000)⟩, ⟨areaIndex (1,5,7),true,(124171/250000)⟩,
   ⟨areaIndex (0,4,7),false,(266217/500000)⟩, ⟨areaIndex (0,2,7),true,(28343/100000)⟩, ⟨areaIndex (0,1,7),true,(121789/500000)⟩,
   ⟨areaIndex (2,7,8),true,(172497/1000000)⟩, ⟨areaIndex (3,7,8),true,(251463/1000000)⟩, ⟨areaIndex (0,2,8),false,(591627/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(50839/500000)⟩, ⟨areaIndex (0,1,6),false,(18733/200000)⟩, ⟨areaIndex (4,5,6),false,(421637/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[221, 42, 252, 254, 14, 13],⟨areaIndex (2,6,7),true,(28279/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, false⟩,[220, 8, 7, 255, 232, 63],⟨areaIndex (0,3,7),false,(88027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[221, 9, 8, 256, 31, 53],⟨areaIndex (1,2,7),true,(37221/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[120, 243, 10, 250, 27, 3],⟨areaIndex (2,5,8),true,(212177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[15, 153, 13, 247, 256, 4, 3],⟨areaIndex (2,7,8),true,(173511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[16, 154, 14, 248, 47, 28, 17],⟨areaIndex (3,7,8),true,(254623/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[286, 278, 22],⟨areaIndex (0,1,4),true,(118163/250000)⟩⟩, .regular ⟨.polynomial 2,[287, 276, 22],⟨areaIndex (0,1,8),true,(71743/200000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 52, 262],⟨areaIndex (0,2,3),true,(658281/1000000)⟩⟩, .regular ⟨.polynomial 67,[6, 272, 263],⟨areaIndex (1,2,3),true,(83721/250000)⟩⟩,
   .regular ⟨.polynomial 68,[264, 9, 22],⟨areaIndex (2,3,6),true,(551043/1000000)⟩⟩, .regular ⟨.polynomial 117,[265, 6, 5],⟨areaIndex (2,3,8),true,(260567/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(260567/500000)⟩, ⟨areaIndex (2,3,6),true,(551043/1000000)⟩, ⟨areaIndex (1,2,3),true,(83721/250000)⟩,
   ⟨areaIndex (0,2,3),true,(658281/1000000)⟩, ⟨areaIndex (0,1,8),true,(71743/200000)⟩, ⟨areaIndex (0,1,4),true,(118163/250000)⟩,
   ⟨areaIndex (3,7,8),true,(254623/1000000)⟩, ⟨areaIndex (2,7,8),true,(173511/1000000)⟩, ⟨areaIndex (2,5,8),true,(212177/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(37221/250000)⟩, ⟨areaIndex (0,3,7),false,(88027/250000)⟩, ⟨areaIndex (2,6,7),true,(28279/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 117,[231, 266, 7],⟨areaIndex (3,7,8),false,(289163/1000000)⟩⟩, .regular ⟨.polynomial 118,[13, 264, 252],⟨areaIndex (2,5,9),true,(245501/500000)⟩⟩,
   .regular ⟨.polynomial 10,[261, 8, 254],⟨areaIndex (3,5,7),true,(440623/1000000)⟩⟩, .regular ⟨.polynomial 70,[258, 24, 164],⟨areaIndex (4,5,6),true,(397271/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[298, 280, 9, 6, 251],⟨areaIndex (1,2,4),true,(673/2000)⟩⟩, .regular ⟨.polynomial 120,[299, 43, 55, 0, 251],⟨areaIndex (1,2,5),true,(349181/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[300, 87, 10, 1, 252],⟨areaIndex (1,2,8),true,(287651/1000000)⟩⟩, .regular ⟨.polynomial 72,[301, 34, 299, 0, 251],⟨areaIndex (1,2,6),true,(119133/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 280, 300, 46, 253],⟨areaIndex (1,4,6),true,(287773/1000000)⟩⟩, .regular ⟨.polynomial 73,[255, 171, 254, 243, 13],⟨areaIndex (1,4,5),false,(314031/500000)⟩⟩,
   .regular ⟨.polynomial 122,[27, 91, 14, 65, 256],⟨areaIndex (1,7,8),true,(308871/1000000)⟩⟩, .regular ⟨.polynomial 18,[303, 281, 15, 283, 256],⟨areaIndex (1,6,8),true,(172769/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(172769/1000000)⟩, ⟨areaIndex (1,7,8),true,(308871/1000000)⟩, ⟨areaIndex (1,4,5),false,(314031/500000)⟩,
   ⟨areaIndex (1,4,6),true,(287773/1000000)⟩, ⟨areaIndex (1,2,6),true,(119133/1000000)⟩, ⟨areaIndex (1,2,8),true,(287651/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(349181/1000000)⟩, ⟨areaIndex (1,2,4),true,(673/2000)⟩, ⟨areaIndex (4,5,6),true,(397271/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(440623/1000000)⟩, ⟨areaIndex (2,5,9),true,(245501/500000)⟩, ⟨areaIndex (3,7,8),false,(289163/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[14, 277, 6, 49, 167],⟨areaIndex (1,2,4),true,(179131/500000)⟩⟩, .regular ⟨.polynomial 123,[18, 278, 56, 0, 3],⟨areaIndex (0,2,4),true,(27769/40000)⟩⟩,
   .regular ⟨.polynomial 124,[0, 276, 57, 51, 47],⟨areaIndex (0,3,4),true,(377133/1000000)⟩⟩, .regular ⟨.polynomial 74,[2, 11, 6, 280, 5],⟨areaIndex (2,4,6),true,(122891/250000)⟩⟩,
   .regular ⟨.polynomial 76,[53, 12, 0, 278, 49],⟨areaIndex (3,4,6),true,(62531/200000)⟩⟩, .regular ⟨.polynomial 125,[67, 25, 66, 11, 179],⟨areaIndex (0,2,5),true,(292957/500000)⟩⟩,
   .regular ⟨.polynomial 126,[60, 180, 68, 270, 67],⟨areaIndex (1,5,7),false,(284803/500000)⟩⟩, .regular ⟨.polynomial 127,[1, 269, 68, 17, 256],⟨areaIndex (2,5,8),true,(216569/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[182, 53, 14, 275, 58],⟨areaIndex (2,5,8),false,(48677/200000)⟩⟩, .regular ⟨.polynomial 129,[2, 0, 15, 273, 291],⟨areaIndex (2,5,7),false,(375159/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[60, 274, 36, 277, 184],⟨areaIndex (4,5,7),true,(71429/200000)⟩⟩, .regular ⟨.polynomial 130,[15, 6, 14, 24, 54],⟨areaIndex (1,3,6),true,(355181/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(355181/1000000)⟩, ⟨areaIndex (4,5,7),true,(71429/200000)⟩, ⟨areaIndex (2,5,7),false,(375159/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(48677/200000)⟩, ⟨areaIndex (2,5,8),true,(216569/1000000)⟩, ⟨areaIndex (1,5,7),false,(284803/500000)⟩,
   ⟨areaIndex (0,2,5),true,(292957/500000)⟩, ⟨areaIndex (3,4,6),true,(62531/200000)⟩, ⟨areaIndex (2,4,6),true,(122891/250000)⟩,
   ⟨areaIndex (0,3,4),true,(377133/1000000)⟩, ⟨areaIndex (0,2,4),true,(27769/40000)⟩, ⟨areaIndex (1,2,4),true,(179131/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 131,[0, 45, 12, 7, 169],⟨areaIndex (3,6,8),true,(599/2000)⟩⟩, .regular ⟨.polynomial 132,[300, 32, 14, 291, 24],⟨areaIndex (1,2,7),true,(77571/500000)⟩⟩,
   .regular ⟨.polynomial 85,[292, 3, 290, 23, 4],⟨areaIndex (3,4,7),true,(98881/500000)⟩⟩, .regular ⟨.polynomial 86,[31, 7, 76, 20, 189],⟨areaIndex (0,2,8),true,(544031/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[48, 190, 32, 8, 77],⟨areaIndex (1,2,8),false,(84541/250000)⟩⟩, .regular ⟨.polynomial 87,[49, 254, 59, 0, 33],⟨areaIndex (2,6,8),false,(374253/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[30, 282, 37, 289, 29],⟨areaIndex (2,5,8),true,(22341/100000)⟩⟩, .regular ⟨.polynomial 133,[31, 283, 38, 290, 10],⟨areaIndex (3,7,8),true,(265431/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[11, 31, 39, 291, 32],⟨areaIndex (5,7,8),false,(26021/250000)⟩⟩, .regular ⟨.polynomial 134,[34, 37, 8, 327, 264, 55, 3],⟨areaIndex (0,1,3),true,(463519/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[300, 38, 2, 328, 41, 0, 265],⟨areaIndex (0,1,7),true,(49839/200000)⟩⟩, .regular ⟨.polynomial 136,[38, 26, 72, 327, 20, 27, 277],⟨areaIndex (1,3,6),true,(356969/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(356969/1000000)⟩, ⟨areaIndex (0,1,7),true,(49839/200000)⟩, ⟨areaIndex (0,1,3),true,(463519/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(26021/250000)⟩, ⟨areaIndex (3,7,8),true,(265431/1000000)⟩, ⟨areaIndex (2,5,8),true,(22341/100000)⟩,
   ⟨areaIndex (2,6,8),false,(374253/1000000)⟩, ⟨areaIndex (1,2,8),false,(84541/250000)⟩, ⟨areaIndex (0,2,8),true,(544031/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(98881/500000)⟩, ⟨areaIndex (1,2,7),true,(77571/500000)⟩, ⟨areaIndex (3,6,8),true,(599/2000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 94,[5, 328, 85, 28, 8, 308, 261],⟨areaIndex (0,2,5),true,(5959/10000)⟩⟩, .regular ⟨.polynomial 137,[289, 1, 5, 309, 296, 50, 262],⟨areaIndex (3,5,7),true,(441617/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[332, 0, 1, 313, 88, 304, 48],⟨areaIndex (1,2,5),true,(365037/1000000)⟩⟩, .regular ⟨.polynomial 103,[304, 314, 77, 305, 0, 12, 168],⟨areaIndex (1,2,4),true,(74581/200000)⟩⟩,
   .regular ⟨.polynomial 108,[282, 202, 0, 89, 45, 9, 295],⟨areaIndex (0,1,2),false,(6133/62500)⟩⟩, .regular ⟨.polynomial 108,[335, 296, 1, 90, 46, 10, 203],⟨areaIndex (0,2,4),true,(30113/40000)⟩⟩,
   .regular ⟨.polynomial 108,[284, 204, 336, 297, 2, 91, 47],⟨areaIndex (2,5,8),false,(224419/1000000)⟩⟩, .regular ⟨.polynomial 138,[17, 92, 8, 12, 2, 10, 205],⟨areaIndex (0,2,7),true,(152963/500000)⟩⟩,
   .regular ⟨.polynomial 139,[59, 1, 308, 93, 0, 299, 296],⟨areaIndex (0,2,4),false,(177687/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(177687/250000)⟩, ⟨areaIndex (0,2,7),true,(152963/500000)⟩, ⟨areaIndex (2,5,8),false,(224419/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(30113/40000)⟩, ⟨areaIndex (0,1,2),false,(6133/62500)⟩, ⟨areaIndex (1,2,4),true,(74581/200000)⟩,
   ⟨areaIndex (1,2,5),true,(365037/1000000)⟩, ⟨areaIndex (3,5,7),true,(441617/1000000)⟩, ⟨areaIndex (0,2,5),true,(5959/10000)⟩] ++ state21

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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (0,2,4)) (low := (30113/40000))
    (high := (177687/250000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlpStage0
