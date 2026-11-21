module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmHLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlmStage0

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
   Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (1,6,7) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(15127054281/100000000000)⟩, ⟨areaIndex (3,4,8),false,(362979819997/2000000000000)⟩, ⟨areaIndex (2,8,9),false,(431318825617/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(154594739921/250000000000)⟩, ⟨areaIndex (2,4,9),false,(210873/500000)⟩, ⟨areaIndex (2,3,8),false,(277836972377/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(473111189/500000000)⟩, ⟨areaIndex (2,3,4),false,(210873/500000)⟩, ⟨areaIndex (1,8,9),false,(1457035204629/2000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(464297478531/500000000000)⟩, ⟨areaIndex (1,5,8),false,(213850622969/500000000000)⟩, ⟨areaIndex (1,4,9),false,(165155288699/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(131871/200000)⟩, ⟨areaIndex (1,3,8),false,(1192249667271/2000000000000)⟩, ⟨areaIndex (1,3,5),false,(989937679/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(592672356853/1000000000000)⟩, ⟨areaIndex (1,2,8),false,(71062552851/125000000000)⟩, ⟨areaIndex (1,2,5),false,(165463/250000)⟩,
   ⟨areaIndex (1,2,4),false,(165463/250000)⟩, ⟨areaIndex (0,8,9),false,(718492748989/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(859541/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(214884382619/250000000000)⟩, ⟨areaIndex (0,4,5),false,(113348531211/200000000000)⟩, ⟨areaIndex (0,1,9),false,(344912568971/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(95405260079/250000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(30988342733/100000000000)⟩, ⟨areaIndex (3,8,9),true,(3301285707/20000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(807533037/8000000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(16792366071/125000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(99251159161/500000000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(289127/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(141486602251/500000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(62237101967/125000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(191785958567/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(712094/1953125)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(72564340933/400000000000)⟩, ⟨areaIndex (0,5,7),true,(649014099/2000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(56854229113/200000000000)⟩, ⟨areaIndex (0,2,8),true,(750846322611/2000000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(289127/500000)⟩, ⟨areaIndex (0,2,3),true,(26701381103/62500000000)⟩,
   ⟨areaIndex (0,1,8),true,(241745555569/2000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(174220736163/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(24264398833/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (15127054281/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (362979819997/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (210873/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1457035204629/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (464297478531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (213850622969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (165155288699/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (1192249667271/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (592672356853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (71062552851/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (165463/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (165463/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (718492748989/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (214884382619/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (113348531211/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (344912568971/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (3301285707/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (807533037/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (16792366071/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (99251159161/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (289127/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (141486602251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (62237101967/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (191785958567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (712094/1953125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (72564340933/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (649014099/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (56854229113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (750846322611/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (241745555569/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (174220736163/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (24264398833/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,4) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,6,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,1,2,6,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨6,1,2,3,4⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 5 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 0 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 4 3 7 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 5 1 3 4 6

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 5 1 3 6 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 4 6 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 5 1 6 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 7 0 1 2 4

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 8 2 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 2 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,1,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,4,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,3,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,6,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,6,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,6,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,4,5,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (3,5,6,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (4,5,6,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,2,5) 6

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,2,3) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,2,8) 6

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,4,7) 6

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,7,8) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,3,6) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (3,5,6) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨1,2,3,6,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 8 2 3 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 6 2 3 5 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 3 5 1 4 8 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 5 9 0 1 3 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 9 2 3 7 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,4,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (4,5,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,2,8) 6

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,3,5) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (1,2,4) 6

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (1,3,8) 6

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (3,5,7) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,4,5,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (2,3,5,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,3,5) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨9,0,1,5,8⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,2,6,8)

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (2,5,9) 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .fan (2,8,9) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (4,5,6) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨5,2,4,6,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 2 4 3 5 7 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (2,5,7,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (3,5,7,9)

def clause94 : Clause := [(relation94.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[66, 64, 30],⟨areaIndex (0,4,5),true,(36741/100000)⟩⟩, .regular ⟨.polynomial 1,[66, 64, 27],⟨areaIndex (0,5,9),true,(510507/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 62, 57],⟨areaIndex (3,4,6),false,(406673/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 54, 38],⟨areaIndex (1,3,5),true,(151909/200000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 47, 42],⟨areaIndex (2,3,4),true,(160169/500000)⟩⟩, .regular ⟨.polynomial 4,[12, 50, 48],⟨areaIndex (3,4,7),false,(117873/500000)⟩⟩,
   .regular ⟨.polynomial 5,[41, 38, 31],⟨areaIndex (3,5,9),true,(43883/125000)⟩⟩, .regular ⟨.polynomial 6,[84, 55, 79, 69, 23],⟨areaIndex (0,1,9),true,(133303/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 63, 68, 64, 23],⟨areaIndex (1,5,6),true,(197313/1000000)⟩⟩, .regular ⟨.polynomial 8,[69, 61, 66, 64, 24],⟨areaIndex (1,6,9),true,(152679/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[65, 58, 63, 0, 21],⟨areaIndex (1,6,8),true,(47677/500000)⟩⟩, .regular ⟨.polynomial 10,[82, 54, 81, 56, 18],⟨areaIndex (0,2,7),true,(221719/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(221719/1000000)⟩, ⟨areaIndex (1,6,8),true,(47677/500000)⟩, ⟨areaIndex (1,6,9),true,(152679/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(197313/1000000)⟩, ⟨areaIndex (0,1,9),true,(133303/1000000)⟩, ⟨areaIndex (3,5,9),true,(43883/125000)⟩,
   ⟨areaIndex (3,4,7),false,(117873/500000)⟩, ⟨areaIndex (2,3,4),true,(160169/500000)⟩, ⟨areaIndex (1,3,5),true,(151909/200000)⟩,
   ⟨areaIndex (3,4,6),false,(406673/1000000)⟩, ⟨areaIndex (0,5,9),true,(510507/1000000)⟩, ⟨areaIndex (0,4,5),true,(36741/100000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[7, 54, 58, 56, 18],⟨areaIndex (2,4,6),true,(100993/500000)⟩⟩, .regular ⟨.polynomial 12,[60, 56, 58, 57, 20],⟨areaIndex (2,5,7),true,(280547/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[60, 57, 59, 1, 21],⟨areaIndex (2,6,7),true,(106063/1000000)⟩⟩, .regular ⟨.polynomial 14,[90, 45, 81, 71, 37],⟨areaIndex (1,4,8),true,(110291/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[86, 46, 82, 60, 38],⟨areaIndex (2,4,8),true,(189777/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 46, 69, 47, 29],⟨areaIndex (4,8,9),true,(4043/25000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 59, 69, 60, 35],⟨areaIndex (5,6,8),true,(98939/1000000)⟩⟩, .regular ⟨.polynomial 18,[79, 6, 74, 65, 16],⟨areaIndex (1,2,6),true,(54997/500000)⟩⟩,
   .regular ⟨.polynomial 19,[79, 63, 74, 65, 14],⟨areaIndex (1,2,7),true,(146751/1000000)⟩⟩, .regular ⟨.polynomial 20,[93, 3, 87, 69, 40],⟨areaIndex (1,4,8),true,(29259/250000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 47, 70, 57, 32],⟨areaIndex (3,8,9),true,(58577/250000)⟩⟩, .regular ⟨.polynomial 22,[1, 48, 71, 53, 33],⟨areaIndex (4,8,9),true,(5511/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(5511/31250)⟩, ⟨areaIndex (3,8,9),true,(58577/250000)⟩, ⟨areaIndex (1,4,8),true,(29259/250000)⟩,
   ⟨areaIndex (1,2,7),true,(146751/1000000)⟩, ⟨areaIndex (1,2,6),true,(54997/500000)⟩, ⟨areaIndex (5,6,8),true,(98939/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(4043/25000)⟩, ⟨areaIndex (2,4,8),true,(189777/1000000)⟩, ⟨areaIndex (1,4,8),true,(110291/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(106063/1000000)⟩, ⟨areaIndex (2,5,7),true,(280547/1000000)⟩, ⟨areaIndex (2,4,6),true,(100993/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[16, 48, 87, 72, 43],⟨areaIndex (1,7,9),true,(26771/250000)⟩⟩, .regular ⟨.polynomial 24,[77, 49, 0, 1, 33],⟨areaIndex (4,7,9),true,(22903/200000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 77, 63, 100, 92, 22, 38],⟨areaIndex (0,3,8),true,(30281/125000)⟩⟩, .regular ⟨.polynomial 26,[53, 97, 90, 71, 25, 70, 31],⟨areaIndex (0,5,7),true,(91899/250000)⟩⟩,
   .regular ⟨.polynomial 27,[52, 23, 5, 71, 61, 11, 32],⟨areaIndex (3,7,8),true,(82077/500000)⟩⟩, .regular ⟨.polynomial 28,[90, 71, 84, 76, 89, 73, 46],⟨areaIndex (3,4,6),true,(230001/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[90, 71, 19, 77, 88, 72, 47],⟨areaIndex (3,6,8),true,(7271/40000)⟩⟩, .regular ⟨.polynomial 30,[86, 17, 81, 75, 85, 73, 48],⟨areaIndex (4,6,7),true,(159877/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[82, 73, 81, 74, 21, 18, 49],⟨areaIndex (6,7,8),true,(53757/500000)⟩⟩, .regular ⟨.polynomial 32,[110, 71, 103, 92, 108, 78, 51],⟨areaIndex (0,3,7),true,(12461/100000)⟩⟩,
   .regular ⟨.polynomial 33,[29, 61, 77, 69, 79, 64, 28],⟨areaIndex (2,5,8),true,(99873/500000)⟩⟩, .regular ⟨.polynomial 34,[30, 61, 78, 28, 80, 64, 38],⟨areaIndex (3,4,7),true,(158367/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(158367/1000000)⟩, ⟨areaIndex (2,5,8),true,(99873/500000)⟩, ⟨areaIndex (0,3,7),true,(12461/100000)⟩,
   ⟨areaIndex (6,7,8),true,(53757/500000)⟩, ⟨areaIndex (4,6,7),true,(159877/1000000)⟩, ⟨areaIndex (3,6,8),true,(7271/40000)⟩,
   ⟨areaIndex (3,4,6),true,(230001/1000000)⟩, ⟨areaIndex (3,7,8),true,(82077/500000)⟩, ⟨areaIndex (0,5,7),true,(91899/250000)⟩,
   ⟨areaIndex (0,3,8),true,(30281/125000)⟩, ⟨areaIndex (4,7,9),true,(22903/200000)⟩, ⟨areaIndex (1,7,9),true,(26771/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[108, 59, 84],⟨areaIndex (0,8,9),true,(11749/25000)⟩⟩, .regular ⟨.polynomial 36,[25, 3, 82],⟨areaIndex (0,2,3),true,(439329/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 102, 73],⟨areaIndex (0,3,5),true,(258329/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 102, 65],⟨areaIndex (0,5,9),true,(138399/250000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 99, 85],⟨areaIndex (1,2,3),true,(332751/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 96, 28],⟨areaIndex (1,2,4),true,(20249/50000)⟩⟩,
   .regular ⟨.polynomial 41,[104, 90, 44],⟨areaIndex (1,2,8),true,(355681/1000000)⟩⟩, .regular ⟨.polynomial 42,[103, 98, 13],⟨areaIndex (1,3,4),true,(416001/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[57, 92, 21],⟨areaIndex (1,3,9),true,(332183/1000000)⟩⟩, .regular ⟨.polynomial 44,[100, 95, 13],⟨areaIndex (1,4,7),true,(345877/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[96, 35, 13],⟨areaIndex (1,7,8),true,(73967/250000)⟩⟩, .regular ⟨.polynomial 46,[92, 90, 11],⟨areaIndex (2,3,4),true,(344367/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(344367/1000000)⟩, ⟨areaIndex (1,7,8),true,(73967/250000)⟩, ⟨areaIndex (1,4,7),true,(345877/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(332183/1000000)⟩, ⟨areaIndex (1,3,4),true,(416001/1000000)⟩, ⟨areaIndex (1,2,8),true,(355681/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(20249/50000)⟩, ⟨areaIndex (1,2,3),true,(332751/1000000)⟩, ⟨areaIndex (0,5,9),true,(138399/250000)⟩,
   ⟨areaIndex (0,3,5),true,(258329/500000)⟩, ⟨areaIndex (0,2,3),true,(439329/1000000)⟩, ⟨areaIndex (0,8,9),true,(11749/25000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[93, 33, 82],⟨areaIndex (2,3,6),true,(292063/1000000)⟩⟩, .regular ⟨.polynomial 48,[50, 84, 49],⟨areaIndex (3,4,5),false,(239761/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[85, 19, 31],⟨areaIndex (3,5,6),true,(186857/500000)⟩⟩, .regular ⟨.polynomial 50,[86, 22, 78],⟨areaIndex (3,5,7),true,(175077/500000)⟩⟩,
   .regular ⟨.polynomial 51,[87, 29, 77],⟨areaIndex (3,5,9),true,(105077/250000)⟩⟩, .regular ⟨.polynomial 52,[83, 81, 34],⟨areaIndex (4,5,6),true,(284939/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[53],⟨areaIndex (0,2,5),true,(36741/100000)⟩⟩, .regular ⟨.polynomial 54,[94],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(655633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[79, 87, 121, 123, 131, 69],⟨areaIndex (1,5,8),false,(4277/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[80, 88, 122, 124, 131, 113, 49],⟨areaIndex (1,6,8),true,(110117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[81, 89, 123, 125, 21, 11, 106],⟨areaIndex (2,3,8),true,(417323/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(417323/1000000)⟩, ⟨areaIndex (1,6,8),true,(110117/1000000)⟩, ⟨areaIndex (1,5,8),false,(4277/10000)⟩,
   ⟨areaIndex (2,4,5),false,(655633/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(36741/100000)⟩,
   ⟨areaIndex (4,5,6),true,(284939/1000000)⟩, ⟨areaIndex (3,5,9),true,(105077/250000)⟩, ⟨areaIndex (3,5,7),true,(175077/500000)⟩,
   ⟨areaIndex (3,5,6),true,(186857/500000)⟩, ⟨areaIndex (3,4,5),false,(239761/1000000)⟩, ⟨areaIndex (2,3,6),true,(292063/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[82, 90, 124, 126, 48, 103, 46],⟨areaIndex (2,7,8),true,(144897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[83, 91, 125, 127, 27, 25, 9],⟨areaIndex (3,7,8),true,(86213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[79, 104, 53, 42, 16, 105, 93],⟨areaIndex (4,6,7),true,(164577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[80, 105, 54, 43, 16, 2, 90],⟨areaIndex (6,7,8),true,(136977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[79, 34, 119, 124, 138, 25, 63],⟨areaIndex (0,5,6),true,(101269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[78, 34, 6, 125, 24, 22],⟨areaIndex (1,2,6),true,(23391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[73, 30, 109, 111, 143, 142, 141],⟨areaIndex (0,1,7),true,(133207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[74, 31, 110, 112, 29, 137],⟨areaIndex (0,2,7),true,(224389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[75, 32, 111, 113, 27, 26],⟨areaIndex (1,2,7),true,(81339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[76, 33, 112, 114, 20, 56],⟨areaIndex (2,6,7),true,(108943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[77, 34, 113, 115, 14, 109],⟨areaIndex (3,5,7),false,(121621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[78, 35, 114, 116, 14, 21],⟨areaIndex (4,5,7),false,(209677/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(209677/500000)⟩, ⟨areaIndex (3,5,7),false,(121621/250000)⟩, ⟨areaIndex (2,6,7),true,(108943/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(81339/500000)⟩, ⟨areaIndex (0,2,7),true,(224389/1000000)⟩, ⟨areaIndex (0,1,7),true,(133207/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(23391/200000)⟩, ⟨areaIndex (0,5,6),true,(101269/500000)⟩, ⟨areaIndex (6,7,8),true,(136977/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(164577/1000000)⟩, ⟨areaIndex (3,7,8),true,(86213/500000)⟩, ⟨areaIndex (2,7,8),true,(144897/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[79, 36, 115, 117, 76, 108],⟨areaIndex (4,7,9),false,(13343/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[80, 37, 116, 118, 115, 22, 19],⟨areaIndex (5,6,7),true,(7889/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[17, 104, 39, 57, 92, 91],⟨areaIndex (1,2,8),false,(56797/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[79, 49, 115, 118, 20, 74, 35],⟨areaIndex (0,5,7),true,(204233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[5, 103, 14, 111, 90, 135],⟨areaIndex (1,3,8),false,(593671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[6, 104, 15, 112, 28, 119, 7],⟨areaIndex (2,6,8),true,(67051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[7, 105, 16, 113, 27, 4],⟨areaIndex (5,6,8),true,(21829/200000)⟩⟩, .regular ⟨.polynomial 56,[18, 106],⟨areaIndex (2,3,5),true,(744747/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 46, 125],⟨areaIndex (0,2,3),true,(441999/1000000)⟩⟩, .regular ⟨.polynomial 58,[150, 16, 123],⟨areaIndex (0,2,5),true,(194269/500000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 145, 108],⟨areaIndex (0,5,9),true,(297233/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 142, 128],⟨areaIndex (1,2,3),true,(174339/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(174339/500000)⟩, ⟨areaIndex (0,5,9),true,(297233/500000)⟩, ⟨areaIndex (0,2,5),true,(194269/500000)⟩,
   ⟨areaIndex (0,2,3),true,(441999/1000000)⟩, ⟨areaIndex (2,3,5),true,(744747/1000000)⟩, ⟨areaIndex (5,6,8),true,(21829/200000)⟩,
   ⟨areaIndex (2,6,8),true,(67051/500000)⟩, ⟨areaIndex (1,3,8),false,(593671/1000000)⟩, ⟨areaIndex (0,5,7),true,(204233/500000)⟩,
   ⟨areaIndex (1,2,8),false,(56797/100000)⟩, ⟨areaIndex (5,6,7),true,(7889/40000)⟩, ⟨areaIndex (4,7,9),false,(13343/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[18, 25, 6],⟨areaIndex (1,2,8),true,(180587/500000)⟩⟩, .regular ⟨.polynomial 61,[140, 135, 22],⟨areaIndex (1,4,7),true,(350577/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[136, 27, 22],⟨areaIndex (1,7,8),true,(170047/500000)⟩⟩, .regular ⟨.polynomial 63,[132, 17, 121],⟨areaIndex (2,3,6),true,(294943/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[123, 57, 9],⟨areaIndex (3,5,6),true,(4799/12500)⟩⟩, .regular ⟨.polynomial 6,[166, 137, 161, 151, 14],⟨areaIndex (0,1,9),true,(33357/250000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 31, 5, 150, 13],⟨areaIndex (1,2,6),true,(121253/1000000)⟩⟩, .regular ⟨.polynomial 66,[47, 139, 46, 69, 102],⟨areaIndex (1,3,8),true,(79339/200000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 135, 162, 137, 99],⟨areaIndex (0,2,7),true,(224977/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 135, 5, 137, 37],⟨areaIndex (2,4,6),true,(223349/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 137, 139, 138, 101],⟨areaIndex (2,5,7),true,(291737/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 138, 140, 1, 102],⟨areaIndex (2,6,7),true,(114289/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(114289/1000000)⟩, ⟨areaIndex (2,5,7),true,(291737/1000000)⟩, ⟨areaIndex (2,4,6),true,(223349/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(224977/1000000)⟩, ⟨areaIndex (1,3,8),true,(79339/200000)⟩, ⟨areaIndex (1,2,6),true,(121253/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(33357/250000)⟩, ⟨areaIndex (3,5,6),true,(4799/12500)⟩, ⟨areaIndex (2,3,6),true,(294943/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(170047/500000)⟩, ⟨areaIndex (1,4,7),true,(350577/1000000)⟩, ⟨areaIndex (1,2,8),true,(180587/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 67,[7, 123, 131, 22, 25],⟨areaIndex (5,6,8),true,(13887/125000)⟩⟩, .regular ⟨.polynomial 19,[156, 140, 11, 142, 91],⟨areaIndex (1,2,7),true,(174987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[170, 74, 164, 146, 117],⟨areaIndex (1,4,8),true,(119497/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 124, 147, 134, 41],⟨areaIndex (3,8,9),true,(237163/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 125, 148, 130, 42],⟨areaIndex (4,8,9),true,(22111/125000)⟩⟩, .regular ⟨.polynomial 23,[11, 125, 164, 149, 120],⟨areaIndex (1,7,9),true,(1071/10000)⟩⟩,
   .regular ⟨.polynomial 24,[154, 126, 0, 1, 110],⟨areaIndex (4,7,9),true,(57299/500000)⟩⟩, .regular ⟨.polynomial 68,[55, 167, 142, 171, 23, 169, 46],⟨areaIndex (0,3,8),true,(127089/500000)⟩⟩,
   .regular ⟨.polynomial 69,[24, 45, 139, 13, 69, 164, 109],⟨areaIndex (1,5,6),true,(201309/1000000)⟩⟩, .regular ⟨.polynomial 28,[61, 147, 160, 25, 165, 149, 122],⟨areaIndex (3,4,6),true,(48871/200000)⟩⟩,
   .regular ⟨.polynomial 29,[166, 71, 47, 26, 14, 148, 123],⟨areaIndex (3,6,8),true,(207717/1000000)⟩⟩, .regular ⟨.polynomial 30,[162, 12, 157, 151, 21, 149, 124],⟨areaIndex (4,6,7),true,(171507/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(171507/1000000)⟩, ⟨areaIndex (3,6,8),true,(207717/1000000)⟩, ⟨areaIndex (3,4,6),true,(48871/200000)⟩,
   ⟨areaIndex (1,5,6),true,(201309/1000000)⟩, ⟨areaIndex (0,3,8),true,(127089/500000)⟩, ⟨areaIndex (4,7,9),true,(57299/500000)⟩,
   ⟨areaIndex (1,7,9),true,(1071/10000)⟩, ⟨areaIndex (4,8,9),true,(22111/125000)⟩, ⟨areaIndex (3,8,9),true,(237163/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(119497/1000000)⟩, ⟨areaIndex (1,2,7),true,(174987/1000000)⟩, ⟨areaIndex (5,6,8),true,(13887/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[9, 55, 156, 147, 160, 143, 122],⟨areaIndex (4,8,9),true,(45283/250000)⟩⟩, .regular ⟨.polynomial 33,[61, 136, 152, 144, 154, 139, 103],⟨areaIndex (2,5,8),true,(8369/40000)⟩⟩,
   .regular ⟨.polynomial 71,[186, 136, 169, 27, 43, 57, 119],⟨areaIndex (0,3,7),true,(13927/100000)⟩⟩, .regular ⟨.polynomial 34,[63, 137, 154, 58, 156, 140, 114],⟨areaIndex (3,4,7),true,(34479/200000)⟩⟩,
   .regular ⟨.polynomial 72,[157, 137, 51, 59, 52, 138, 115],⟨areaIndex (3,7,8),true,(87617/500000)⟩⟩, .regular ⟨.polynomial 36,[20, 2, 158],⟨areaIndex (0,2,3),true,(457247/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 178, 149],⟨areaIndex (0,3,5),true,(132147/250000)⟩⟩, .regular ⟨.polynomial 39,[17, 174, 160],⟨areaIndex (1,2,3),true,(360987/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 171, 22],⟨areaIndex (1,2,4),true,(218801/500000)⟩⟩, .regular ⟨.polynomial 42,[177, 172, 11],⟨areaIndex (1,3,4),true,(86071/200000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 166, 18],⟨areaIndex (1,3,9),true,(84373/250000)⟩⟩, .regular ⟨.polynomial 44,[174, 169, 11],⟨areaIndex (1,4,7),true,(357507/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(357507/1000000)⟩, ⟨areaIndex (1,3,9),true,(84373/250000)⟩, ⟨areaIndex (1,3,4),true,(86071/200000)⟩,
   ⟨areaIndex (1,2,4),true,(218801/500000)⟩, ⟨areaIndex (1,2,3),true,(360987/1000000)⟩, ⟨areaIndex (0,3,5),true,(132147/250000)⟩,
   ⟨areaIndex (0,2,3),true,(457247/1000000)⟩, ⟨areaIndex (3,7,8),true,(87617/500000)⟩, ⟨areaIndex (3,4,7),true,(34479/200000)⟩,
   ⟨areaIndex (0,3,7),true,(13927/100000)⟩, ⟨areaIndex (2,5,8),true,(8369/40000)⟩, ⟨areaIndex (4,8,9),true,(45283/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[165, 163, 8],⟨areaIndex (2,3,4),true,(71679/200000)⟩⟩, .regular ⟨.polynomial 47,[166, 25, 155],⟨areaIndex (2,3,6),true,(300289/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[165, 162, 19],⟨areaIndex (2,4,9),true,(150299/500000)⟩⟩, .regular ⟨.polynomial 49,[158, 16, 26],⟨areaIndex (3,5,6),true,(411813/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[159, 11, 151],⟨areaIndex (3,5,7),true,(180617/500000)⟩⟩, .regular ⟨.polynomial 51,[160, 25, 150],⟨areaIndex (3,5,9),true,(423163/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[156, 154, 29],⟨areaIndex (4,5,6),true,(37137/125000)⟩⟩, .regular ⟨.polynomial 74,[55, 54, 153],⟨areaIndex (4,5,9),false,(269921/500000)⟩⟩,
   .regular ⟨.polynomial 55,[7],⟨areaIndex (2,4,5),false,(128321/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[151, 159, 193, 195, 202, 184, 24],⟨areaIndex (1,6,8),true,(110773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[152, 160, 194, 196, 37, 173, 35],⟨areaIndex (2,7,8),true,(36817/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[153, 161, 195, 197, 20, 19, 6],⟨areaIndex (3,7,8),true,(23287/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23287/125000)⟩, ⟨areaIndex (2,7,8),true,(36817/250000)⟩, ⟨areaIndex (1,6,8),true,(110773/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(128321/200000)⟩, ⟨areaIndex (4,5,9),false,(269921/500000)⟩, ⟨areaIndex (4,5,6),true,(37137/125000)⟩,
   ⟨areaIndex (3,5,9),true,(423163/1000000)⟩, ⟨areaIndex (3,5,7),true,(180617/500000)⟩, ⟨areaIndex (3,5,6),true,(411813/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(150299/500000)⟩, ⟨areaIndex (2,3,6),true,(300289/1000000)⟩, ⟨areaIndex (2,3,4),true,(71679/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[149, 174, 27, 41, 184, 9, 161],⟨areaIndex (4,6,9),true,(2317/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[150, 175, 28, 42, 46, 2, 160],⟨areaIndex (6,7,8),true,(72113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[149, 28, 189, 194, 18, 17],⟨areaIndex (1,2,6),true,(125311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[58, 28, 5, 195, 16, 183],⟨areaIndex (1,6,9),true,(171689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[147, 3, 0, 191, 210, 135, 53],⟨areaIndex (0,5,6),true,(3227/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[148, 4, 1, 192, 209, 203, 100],⟨areaIndex (0,6,8),true,(73983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[146, 162, 36, 51, 190, 29],⟨areaIndex (4,7,9),true,(115221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[146, 27, 182, 184, 25, 209],⟨areaIndex (0,2,7),true,(11417/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[147, 28, 183, 185, 24, 23],⟨areaIndex (1,2,7),true,(88049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[148, 29, 184, 186, 19, 47],⟨areaIndex (2,6,7),true,(28867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[149, 30, 185, 187, 13, 92],⟨areaIndex (4,5,7),false,(411513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[150, 31, 186, 188, 185, 19, 16],⟨areaIndex (5,6,7),true,(208307/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(208307/1000000)⟩, ⟨areaIndex (4,5,7),false,(411513/1000000)⟩, ⟨areaIndex (2,6,7),true,(28867/250000)⟩,
   ⟨areaIndex (1,2,7),true,(88049/500000)⟩, ⟨areaIndex (0,2,7),true,(11417/50000)⟩, ⟨areaIndex (4,7,9),true,(115221/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(73983/500000)⟩, ⟨areaIndex (0,5,6),true,(3227/15625)⟩, ⟨areaIndex (1,6,9),true,(171689/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(125311/1000000)⟩, ⟨areaIndex (6,7,8),true,(72113/500000)⟩, ⟨areaIndex (4,6,9),true,(2317/6250)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[15, 174, 34, 127, 162, 161],⟨areaIndex (1,2,8),false,(282959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[149, 6, 185, 188, 63, 144, 62],⟨areaIndex (0,5,7),true,(1693/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[75, 173, 14, 181, 31, 0],⟨areaIndex (0,5,8),true,(4549/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[76, 174, 15, 182, 25, 189, 5],⟨areaIndex (2,6,8),true,(68461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[77, 175, 16, 183, 24, 4],⟨areaIndex (5,6,8),true,(59273/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 174, 40, 179, 170, 169],⟨areaIndex (0,8,9),false,(355733/500000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 177],⟨areaIndex (2,3,5),true,(373559/500000)⟩⟩, .regular ⟨.polynomial 57,[11, 40, 196],⟨areaIndex (0,2,3),true,(46061/100000)⟩⟩,
   .regular ⟨.polynomial 58,[221, 15, 194],⟨areaIndex (0,2,5),true,(24533/62500)⟩⟩, .regular ⟨.polynomial 75,[222, 15, 5],⟨areaIndex (0,2,8),true,(11809/31250)⟩⟩,
   .regular ⟨.polynomial 76,[50, 7, 189],⟨areaIndex (0,3,5),true,(264569/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 218, 181],⟨areaIndex (0,5,9),true,(2437/4000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(2437/4000)⟩, ⟨areaIndex (0,3,5),true,(264569/500000)⟩, ⟨areaIndex (0,2,8),true,(11809/31250)⟩,
   ⟨areaIndex (0,2,5),true,(24533/62500)⟩, ⟨areaIndex (0,2,3),true,(46061/100000)⟩, ⟨areaIndex (2,3,5),true,(373559/500000)⟩,
   ⟨areaIndex (0,8,9),false,(355733/500000)⟩, ⟨areaIndex (5,6,8),true,(59273/500000)⟩, ⟨areaIndex (2,6,8),true,(68461/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4549/25000)⟩, ⟨areaIndex (0,5,7),true,(1693/4000)⟩, ⟨areaIndex (1,2,8),false,(282959/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[15, 215, 201],⟨areaIndex (1,2,3),true,(181049/500000)⟩⟩, .regular ⟨.polynomial 77,[22, 212, 63],⟨areaIndex (1,2,4),true,(22083/50000)⟩⟩,
   .regular ⟨.polynomial 78,[218, 28, 51],⟨areaIndex (1,3,8),true,(41149/100000)⟩⟩, .regular ⟨.polynomial 62,[209, 29, 25],⟨areaIndex (1,7,8),true,(347999/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[205, 18, 194],⟨areaIndex (2,3,6),true,(75367/250000)⟩⟩, .regular ⟨.polynomial 64,[196, 54, 12],⟨areaIndex (3,5,6),true,(419263/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[197, 30, 189],⟨areaIndex (3,5,7),true,(46537/125000)⟩⟩, .regular ⟨.polynomial 6,[240, 211, 235, 225, 18],⟨areaIndex (0,1,9),true,(133911/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[7, 219, 6, 224, 179],⟨areaIndex (1,2,6),true,(63061/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 208, 235, 210, 172],⟨areaIndex (0,2,7),true,(229081/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[45, 208, 5, 210, 110],⟨areaIndex (2,4,6),true,(228947/1000000)⟩⟩, .regular ⟨.polynomial 12,[16, 210, 212, 211, 174],⟨areaIndex (2,5,7),true,(14613/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14613/50000)⟩, ⟨areaIndex (2,4,6),true,(228947/1000000)⟩, ⟨areaIndex (0,2,7),true,(229081/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(63061/500000)⟩, ⟨areaIndex (0,1,9),true,(133911/1000000)⟩, ⟨areaIndex (3,5,7),true,(46537/125000)⟩,
   ⟨areaIndex (3,5,6),true,(419263/1000000)⟩, ⟨areaIndex (2,3,6),true,(75367/250000)⟩, ⟨areaIndex (1,7,8),true,(347999/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(41149/100000)⟩, ⟨areaIndex (1,2,4),true,(22083/50000)⟩, ⟨areaIndex (1,2,3),true,(181049/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[7, 211, 213, 1, 175],⟨areaIndex (2,6,7),true,(58481/500000)⟩⟩, .regular ⟨.polynomial 81,[14, 196, 23, 204, 98],⟨areaIndex (0,5,8),true,(36413/200000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 197, 205, 26, 99],⟨areaIndex (5,6,8),true,(119971/1000000)⟩⟩, .regular ⟨.polynomial 19,[230, 214, 51, 216, 165],⟨areaIndex (1,2,7),true,(177721/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[244, 63, 238, 220, 22],⟨areaIndex (1,4,8),true,(121489/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 198, 221, 208, 115],⟨areaIndex (3,8,9),true,(12019/50000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 198, 237, 222, 24],⟨areaIndex (1,7,9),true,(108221/1000000)⟩⟩, .regular ⟨.polynomial 24,[227, 199, 0, 66, 183],⟨areaIndex (4,7,9),true,(231/2000)⟩⟩,
   .regular ⟨.polynomial 68,[55, 6, 215, 22, 25, 242, 47],⟨areaIndex (0,3,8),true,(4137/15625)⟩⟩, .regular ⟨.polynomial 69,[26, 47, 212, 12, 67, 237, 182],⟨areaIndex (1,5,6),true,(102531/500000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 220, 233, 27, 238, 222, 195],⟨areaIndex (3,4,6),true,(49341/200000)⟩⟩, .regular ⟨.polynomial 29,[239, 69, 49, 28, 20, 221, 196],⟨areaIndex (3,6,8),true,(212263/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(212263/1000000)⟩, ⟨areaIndex (3,4,6),true,(49341/200000)⟩, ⟨areaIndex (1,5,6),true,(102531/500000)⟩,
   ⟨areaIndex (0,3,8),true,(4137/15625)⟩, ⟨areaIndex (4,7,9),true,(231/2000)⟩, ⟨areaIndex (1,7,9),true,(108221/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(12019/50000)⟩, ⟨areaIndex (1,4,8),true,(121489/1000000)⟩, ⟨areaIndex (1,2,7),true,(177721/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(119971/1000000)⟩, ⟨areaIndex (0,5,8),true,(36413/200000)⟩, ⟨areaIndex (2,6,7),true,(58481/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 70,[7, 54, 228, 219, 232, 215, 194],⟨areaIndex (4,8,9),true,(22791/125000)⟩⟩, .regular ⟨.polynomial 33,[60, 208, 224, 216, 226, 211, 175],⟨areaIndex (2,5,8),true,(214759/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[258, 208, 241, 26, 115, 56, 191],⟨areaIndex (0,3,7),true,(3529/25000)⟩⟩, .regular ⟨.polynomial 34,[62, 209, 226, 57, 228, 212, 186],⟨areaIndex (3,4,7),true,(87467/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 1, 229],⟨areaIndex (0,2,3),true,(463241/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 15, 220],⟨areaIndex (0,3,5),true,(539833/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[252, 16, 216],⟨areaIndex (0,4,5),true,(73613/200000)⟩⟩, .regular ⟨.polynomial 39,[15, 246, 232],⟨areaIndex (1,2,3),true,(363721/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 243, 21],⟨areaIndex (1,2,4),true,(448069/1000000)⟩⟩, .regular ⟨.polynomial 42,[249, 244, 10],⟨areaIndex (1,3,4),true,(86541/200000)⟩⟩,
   .regular ⟨.polynomial 43,[113, 238, 16],⟨areaIndex (1,3,9),true,(340709/1000000)⟩⟩, .regular ⟨.polynomial 46,[236, 234, 7],⟨areaIndex (2,3,4),true,(180467/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(180467/500000)⟩, ⟨areaIndex (1,3,9),true,(340709/1000000)⟩, ⟨areaIndex (1,3,4),true,(86541/200000)⟩,
   ⟨areaIndex (1,2,4),true,(448069/1000000)⟩, ⟨areaIndex (1,2,3),true,(363721/1000000)⟩, ⟨areaIndex (0,4,5),true,(73613/200000)⟩,
   ⟨areaIndex (0,3,5),true,(539833/1000000)⟩, ⟨areaIndex (0,2,3),true,(463241/1000000)⟩, ⟨areaIndex (3,4,7),true,(87467/500000)⟩,
   ⟨areaIndex (0,3,7),true,(3529/25000)⟩, ⟨areaIndex (2,5,8),true,(214759/1000000)⟩, ⟨areaIndex (4,8,9),true,(22791/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 83,[237, 24, 29],⟨areaIndex (2,3,5),true,(189389/250000)⟩⟩, .regular ⟨.polynomial 47,[238, 24, 227],⟨areaIndex (2,3,6),true,(151481/500000)⟩⟩,
   .regular ⟨.polynomial 73,[237, 234, 18],⟨areaIndex (2,4,9),true,(603/2000)⟩⟩, .regular ⟨.polynomial 49,[230, 15, 24],⟨areaIndex (3,5,6),true,(212617/500000)⟩⟩,
   .regular ⟨.polynomial 51,[231, 22, 221],⟨areaIndex (3,5,9),true,(21319/50000)⟩⟩, .regular ⟨.polynomial 52,[227, 225, 26],⟨areaIndex (4,5,6),true,(305971/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[55, 125, 224],⟨areaIndex (4,5,9),false,(532001/1000000)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (2,4,5),false,(319533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[222, 230, 30, 266, 273, 255, 22],⟨areaIndex (1,6,8),true,(27847/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[223, 231, 31, 267, 35, 244, 33],⟨areaIndex (2,7,8),true,(148027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[224, 232, 32, 268, 19, 18, 39],⟨areaIndex (3,7,8),true,(94969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[220, 245, 25, 38, 255, 8, 232],⟨areaIndex (4,6,9),true,(371919/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(371919/1000000)⟩, ⟨areaIndex (3,7,8),true,(94969/500000)⟩, ⟨areaIndex (2,7,8),true,(148027/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(27847/250000)⟩, ⟨areaIndex (2,4,5),false,(319533/500000)⟩, ⟨areaIndex (4,5,9),false,(532001/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(305971/1000000)⟩, ⟨areaIndex (3,5,9),true,(21319/50000)⟩, ⟨areaIndex (3,5,6),true,(212617/500000)⟩,
   ⟨areaIndex (2,4,9),true,(603/2000)⟩, ⟨areaIndex (2,3,6),true,(151481/500000)⟩, ⟨areaIndex (2,3,5),true,(189389/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[221, 246, 26, 39, 44, 2, 231],⟨areaIndex (6,7,8),true,(3647/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[220, 26, 260, 265, 17, 16],⟨areaIndex (1,2,6),true,(127383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[129, 26, 5, 266, 15, 254],⟨areaIndex (1,6,9),true,(86321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[218, 3, 0, 262, 281, 20, 51],⟨areaIndex (0,5,6),true,(208647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[219, 4, 1, 263, 280, 274, 171],⟨areaIndex (0,6,8),true,(148007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[217, 233, 34, 49, 261, 28],⟨areaIndex (4,7,9),true,(57839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[217, 26, 253, 255, 25, 280],⟨areaIndex (0,2,7),true,(114831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[218, 27, 254, 256, 23, 22],⟨areaIndex (1,2,7),true,(179009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[219, 28, 255, 257, 19, 256],⟨areaIndex (2,5,7),true,(294561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[220, 29, 256, 258, 19, 46],⟨areaIndex (2,6,7),true,(29323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[221, 30, 257, 259, 14, 164],⟨areaIndex (4,5,7),false,(410093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[222, 31, 258, 260, 257, 19, 17],⟨areaIndex (5,6,7),true,(26653/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(26653/125000)⟩, ⟨areaIndex (4,5,7),false,(410093/1000000)⟩, ⟨areaIndex (2,6,7),true,(29323/250000)⟩,
   ⟨areaIndex (2,5,7),true,(294561/1000000)⟩, ⟨areaIndex (1,2,7),true,(179009/1000000)⟩, ⟨areaIndex (0,2,7),true,(114831/500000)⟩,
   ⟨areaIndex (4,7,9),true,(57839/500000)⟩, ⟨areaIndex (0,6,8),true,(148007/1000000)⟩, ⟨areaIndex (0,5,6),true,(208647/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(86321/500000)⟩, ⟨areaIndex (1,2,6),true,(127383/1000000)⟩, ⟨areaIndex (6,7,8),true,(3647/25000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[16, 246, 34, 199, 234, 233],⟨areaIndex (1,2,8),false,(565537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[221, 7, 257, 260, 64, 30, 61],⟨areaIndex (0,5,7),true,(213979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[147, 245, 15, 253, 32, 0],⟨areaIndex (0,5,8),true,(18501/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[148, 246, 16, 254, 25, 261, 5],⟨areaIndex (2,6,8),true,(137781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[149, 247, 17, 255, 24, 4],⟨areaIndex (5,6,8),true,(30513/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 246, 40, 251, 242, 241],⟨areaIndex (0,8,9),false,(709283/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 39, 267],⟨areaIndex (0,2,3),true,(231911/500000)⟩⟩, .regular ⟨.polynomial 58,[292, 15, 265],⟨areaIndex (0,2,5),true,(394647/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[293, 15, 4],⟨areaIndex (0,2,8),true,(94697/250000)⟩⟩, .regular ⟨.polynomial 76,[48, 6, 260],⟨areaIndex (0,3,5),true,(271389/500000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 289, 252],⟨areaIndex (0,5,9),true,(306979/500000)⟩⟩, .regular ⟨.polynomial 59,[15, 286, 272],⟨areaIndex (1,2,3),true,(365009/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(365009/1000000)⟩, ⟨areaIndex (0,5,9),true,(306979/500000)⟩, ⟨areaIndex (0,3,5),true,(271389/500000)⟩,
   ⟨areaIndex (0,2,8),true,(94697/250000)⟩, ⟨areaIndex (0,2,5),true,(394647/1000000)⟩, ⟨areaIndex (0,2,3),true,(231911/500000)⟩,
   ⟨areaIndex (0,8,9),false,(709283/1000000)⟩, ⟨areaIndex (5,6,8),true,(30513/250000)⟩, ⟨areaIndex (2,6,8),true,(137781/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18501/100000)⟩, ⟨areaIndex (0,5,7),true,(213979/500000)⟩, ⟨areaIndex (1,2,8),false,(565537/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 77,[22, 283, 61],⟨areaIndex (1,2,4),true,(44933/100000)⟩⟩, .regular ⟨.polynomial 78,[289, 28, 49],⟨areaIndex (1,3,8),true,(416651/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[280, 29, 25],⟨areaIndex (1,7,8),true,(87567/250000)⟩⟩, .regular ⟨.polynomial 84,[276, 18, 68],⟨areaIndex (2,3,5),true,(759857/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[277, 18, 266],⟨areaIndex (2,3,6),true,(75823/250000)⟩⟩, .regular ⟨.polynomial 64,[268, 53, 12],⟨areaIndex (3,5,6),true,(85463/200000)⟩⟩,
   .regular ⟨.polynomial 79,[269, 31, 261],⟨areaIndex (3,5,7),true,(187969/500000)⟩⟩, .regular ⟨.polynomial 6,[312, 283, 307, 297, 18],⟨areaIndex (0,1,9),true,(67001/500000)⟩⟩,
   .regular ⟨.polynomial 80,[8, 291, 7, 296, 251],⟨areaIndex (1,2,6),true,(127783/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 280, 307, 282, 244],⟨areaIndex (0,2,7),true,(22979/100000)⟩⟩,
   .regular ⟨.polynomial 85,[10, 281, 9, 283, 245],⟨areaIndex (1,2,7),true,(179571/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 281, 6, 283, 183],⟨areaIndex (2,4,6),true,(230371/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(230371/1000000)⟩, ⟨areaIndex (1,2,7),true,(179571/1000000)⟩, ⟨areaIndex (0,2,7),true,(22979/100000)⟩,
   ⟨areaIndex (1,2,6),true,(127783/1000000)⟩, ⟨areaIndex (0,1,9),true,(67001/500000)⟩, ⟨areaIndex (3,5,7),true,(187969/500000)⟩,
   ⟨areaIndex (3,5,6),true,(85463/200000)⟩, ⟨areaIndex (2,3,6),true,(75823/250000)⟩, ⟨areaIndex (2,3,5),true,(759857/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(87567/250000)⟩, ⟨areaIndex (1,3,8),true,(416651/1000000)⟩, ⟨areaIndex (1,2,4),true,(44933/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[8, 283, 285, 284, 247],⟨areaIndex (2,5,7),true,(295069/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 284, 286, 1, 248],⟨areaIndex (2,6,7),true,(117679/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[16, 269, 24, 277, 171],⟨areaIndex (0,5,8),true,(185573/1000000)⟩⟩, .regular ⟨.polynomial 67,[9, 270, 278, 27, 172],⟨areaIndex (5,6,8),true,(2449/20000)⟩⟩,
   .regular ⟨.polynomial 20,[316, 63, 310, 292, 22],⟨areaIndex (1,4,8),true,(122067/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 270, 293, 280, 187],⟨areaIndex (3,8,9),true,(120751/500000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 271, 19, 294, 255],⟨areaIndex (0,8,9),true,(472271/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 271, 310, 295, 25],⟨areaIndex (1,7,9),true,(54283/500000)⟩⟩,
   .regular ⟨.polynomial 24,[300, 272, 0, 67, 256],⟨areaIndex (4,7,9),true,(28941/250000)⟩⟩, .regular ⟨.polynomial 68,[57, 6, 288, 24, 17, 315, 49],⟨areaIndex (0,3,8),true,(270509/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 49, 285, 13, 68, 310, 255],⟨areaIndex (1,5,6),true,(104823/500000)⟩⟩, .regular ⟨.polynomial 28,[61, 293, 306, 19, 311, 295, 268],⟨areaIndex (3,4,6),true,(9953/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(9953/40000)⟩, ⟨areaIndex (1,5,6),true,(104823/500000)⟩, ⟨areaIndex (0,3,8),true,(270509/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(28941/250000)⟩, ⟨areaIndex (1,7,9),true,(54283/500000)⟩, ⟨areaIndex (0,8,9),true,(472271/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(120751/500000)⟩, ⟨areaIndex (1,4,8),true,(122067/1000000)⟩, ⟨areaIndex (5,6,8),true,(2449/20000)⟩,
   ⟨areaIndex (0,5,8),true,(185573/1000000)⟩, ⟨areaIndex (2,6,7),true,(117679/1000000)⟩, ⟨areaIndex (2,5,7),true,(295069/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[312, 70, 51, 20, 22, 294, 269],⟨areaIndex (3,6,8),true,(54151/250000)⟩⟩, .regular ⟨.polynomial 70,[8, 56, 301, 292, 305, 288, 267],⟨areaIndex (4,8,9),true,(45743/250000)⟩⟩,
   .regular ⟨.polynomial 33,[62, 281, 297, 289, 299, 284, 248],⟨areaIndex (2,5,8),true,(215761/1000000)⟩⟩, .regular ⟨.polynomial 71,[331, 281, 314, 28, 188, 58, 264],⟨areaIndex (0,3,7),true,(142093/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[64, 282, 299, 59, 301, 285, 259],⟨areaIndex (3,4,7),true,(175799/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 1, 302],⟨areaIndex (0,2,3),true,(464883/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 15, 293],⟨areaIndex (0,3,5),true,(274541/500000)⟩⟩, .regular ⟨.polynomial 82,[325, 16, 289],⟨areaIndex (0,4,5),true,(371573/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 319, 305],⟨areaIndex (1,2,3),true,(365571/1000000)⟩⟩, .regular ⟨.polynomial 40,[24, 316, 21],⟨areaIndex (1,2,4),true,(225577/500000)⟩⟩,
   .regular ⟨.polynomial 43,[185, 310, 16],⟨areaIndex (1,3,9),true,(341831/1000000)⟩⟩, .regular ⟨.polynomial 46,[308, 306, 6],⟨areaIndex (2,3,4),true,(361799/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(361799/1000000)⟩, ⟨areaIndex (1,3,9),true,(341831/1000000)⟩, ⟨areaIndex (1,2,4),true,(225577/500000)⟩,
   ⟨areaIndex (1,2,3),true,(365571/1000000)⟩, ⟨areaIndex (0,4,5),true,(371573/1000000)⟩, ⟨areaIndex (0,3,5),true,(274541/500000)⟩,
   ⟨areaIndex (0,2,3),true,(464883/1000000)⟩, ⟨areaIndex (3,4,7),true,(175799/1000000)⟩, ⟨areaIndex (0,3,7),true,(142093/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(215761/1000000)⟩, ⟨areaIndex (4,8,9),true,(45743/250000)⟩, ⟨areaIndex (3,6,8),true,(54151/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 83,[309, 23, 29],⟨areaIndex (2,3,5),true,(764007/1000000)⟩⟩, .regular ⟨.polynomial 47,[310, 23, 299],⟨areaIndex (2,3,6),true,(303679/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[309, 306, 17],⟨areaIndex (2,4,9),true,(75441/250000)⟩⟩, .regular ⟨.polynomial 49,[302, 14, 23],⟨areaIndex (3,5,6),true,(216027/500000)⟩⟩,
   .regular ⟨.polynomial 51,[303, 22, 293],⟨areaIndex (3,5,9),true,(213751/500000)⟩⟩, .regular ⟨.polynomial 52,[299, 297, 25],⟨areaIndex (4,5,6),true,(6169/20000)⟩⟩,
   .regular ⟨.polynomial 74,[55, 197, 296],⟨areaIndex (4,5,9),false,(530581/1000000)⟩⟩, .regular ⟨.polynomial 54,[6],⟨areaIndex (3,4,5),false,(235993/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(638201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[295, 303, 30, 339, 346, 328, 22],⟨areaIndex (1,6,8),true,(112141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[296, 304, 31, 340, 36, 317, 33],⟨areaIndex (2,7,8),true,(29721/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[297, 305, 32, 341, 19, 18, 40],⟨areaIndex (3,7,8),true,(95751/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(95751/500000)⟩, ⟨areaIndex (2,7,8),true,(29721/200000)⟩, ⟨areaIndex (1,6,8),true,(112141/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(638201/1000000)⟩, ⟨areaIndex (3,4,5),false,(235993/1000000)⟩, ⟨areaIndex (4,5,9),false,(530581/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(6169/20000)⟩, ⟨areaIndex (3,5,9),true,(213751/500000)⟩, ⟨areaIndex (3,5,6),true,(216027/500000)⟩,
   ⟨areaIndex (2,4,9),true,(75441/250000)⟩, ⟨areaIndex (2,3,6),true,(303679/1000000)⟩, ⟨areaIndex (2,3,5),true,(764007/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[293, 318, 25, 39, 328, 9, 305],⟨areaIndex (4,6,9),true,(46537/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[294, 319, 26, 40, 46, 2, 304],⟨areaIndex (6,7,8),true,(146763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[293, 26, 333, 338, 17, 16],⟨areaIndex (1,2,6),true,(128157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[202, 26, 5, 339, 16, 327],⟨areaIndex (1,6,9),true,(86643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[291, 3, 0, 335, 354, 20, 53],⟨areaIndex (0,5,6),true,(13133/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[292, 4, 1, 336, 353, 347, 34],⟨areaIndex (0,6,8),true,(3707/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[290, 306, 34, 51, 334, 28],⟨areaIndex (4,7,9),true,(5793/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[290, 26, 326, 328, 25, 353],⟨areaIndex (0,2,7),true,(28753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[291, 27, 327, 329, 23, 22],⟨areaIndex (1,2,7),true,(180097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[292, 28, 328, 330, 20, 329],⟨areaIndex (2,5,7),true,(18499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[293, 29, 329, 331, 20, 46],⟨areaIndex (2,6,7),true,(29441/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[294, 30, 330, 332, 14, 15],⟨areaIndex (4,5,7),false,(408779/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(408779/1000000)⟩, ⟨areaIndex (2,6,7),true,(29441/250000)⟩, ⟨areaIndex (2,5,7),true,(18499/62500)⟩,
   ⟨areaIndex (1,2,7),true,(180097/1000000)⟩, ⟨areaIndex (0,2,7),true,(28753/125000)⟩, ⟨areaIndex (4,7,9),true,(5793/50000)⟩,
   ⟨areaIndex (0,6,8),true,(3707/25000)⟩, ⟨areaIndex (0,5,6),true,(13133/62500)⟩, ⟨areaIndex (1,6,9),true,(86643/500000)⟩,
   ⟨areaIndex (1,2,6),true,(128157/1000000)⟩, ⟨areaIndex (6,7,8),true,(146763/1000000)⟩, ⟨areaIndex (4,6,9),true,(46537/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[295, 31, 331, 333, 330, 20, 18],⟨areaIndex (5,6,7),true,(107637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[16, 319, 34, 272, 307, 306],⟨areaIndex (1,2,8),false,(282703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[294, 7, 330, 333, 66, 30, 63],⟨areaIndex (0,5,7),true,(1348/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[220, 318, 15, 326, 32, 0],⟨areaIndex (0,5,8),true,(46857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[221, 319, 16, 327, 26, 334, 5],⟨areaIndex (2,6,8),true,(138009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[222, 320, 17, 328, 25, 4],⟨areaIndex (5,6,8),true,(30937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 319, 40, 324, 315, 314],⟨areaIndex (0,8,9),false,(708881/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 39, 340],⟨areaIndex (0,2,3),true,(465117/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[365, 15, 338],⟨areaIndex (0,2,5),true,(12379/31250)⟩⟩, .regular ⟨.polynomial 75,[366, 15, 4],⟨areaIndex (0,2,8),true,(379289/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[48, 6, 333],⟨areaIndex (0,3,5),true,(550937/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 362, 325],⟨areaIndex (0,5,9),true,(7717/12500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(7717/12500)⟩, ⟨areaIndex (0,3,5),true,(550937/1000000)⟩, ⟨areaIndex (0,2,8),true,(379289/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(12379/31250)⟩, ⟨areaIndex (0,2,3),true,(465117/1000000)⟩, ⟨areaIndex (0,8,9),false,(708881/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(30937/250000)⟩, ⟨areaIndex (2,6,8),true,(138009/1000000)⟩, ⟨areaIndex (0,5,8),true,(46857/250000)⟩,
   ⟨areaIndex (0,5,7),true,(1348/3125)⟩, ⟨areaIndex (1,2,8),false,(282703/500000)⟩, ⟨areaIndex (5,6,7),true,(107637/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 59,[15, 359, 345],⟨areaIndex (1,2,3),true,(366097/1000000)⟩⟩, .regular ⟨.polynomial 77,[22, 356, 61],⟨areaIndex (1,2,4),true,(56441/125000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 28, 9],⟨areaIndex (1,2,8),true,(378307/1000000)⟩⟩, .regular ⟨.polynomial 78,[363, 29, 50],⟨areaIndex (1,3,8),true,(84349/200000)⟩⟩,
   .regular ⟨.polynomial 62,[354, 30, 26],⟨areaIndex (1,7,8),true,(10997/31250)⟩⟩, .regular ⟨.polynomial 84,[350, 19, 70],⟨areaIndex (2,3,5),true,(382461/500000)⟩⟩,
   .regular ⟨.polynomial 63,[351, 19, 340],⟨areaIndex (2,3,6),true,(75941/250000)⟩⟩, .regular ⟨.polynomial 64,[342, 54, 13],⟨areaIndex (3,5,6),true,(54169/125000)⟩⟩,
   .regular ⟨.polynomial 79,[343, 32, 335],⟨areaIndex (3,5,7),true,(188751/500000)⟩⟩, .regular ⟨.polynomial 6,[386, 357, 381, 371, 19],⟨areaIndex (0,1,9),true,(134033/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 36, 7, 370, 233],⟨areaIndex (1,2,6),true,(4013/31250)⟩⟩, .regular ⟨.polynomial 10,[15, 354, 381, 356, 318],⟨areaIndex (0,2,7),true,(9203/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(9203/40000)⟩, ⟨areaIndex (1,2,6),true,(4013/31250)⟩, ⟨areaIndex (0,1,9),true,(134033/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(188751/500000)⟩, ⟨areaIndex (3,5,6),true,(54169/125000)⟩, ⟨areaIndex (2,3,6),true,(75941/250000)⟩,
   ⟨areaIndex (2,3,5),true,(382461/500000)⟩, ⟨areaIndex (1,7,8),true,(10997/31250)⟩, ⟨areaIndex (1,3,8),true,(84349/200000)⟩,
   ⟨areaIndex (1,2,8),true,(378307/1000000)⟩, ⟨areaIndex (1,2,4),true,(56441/125000)⟩, ⟨areaIndex (1,2,3),true,(366097/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 85,[11, 355, 10, 357, 319],⟨areaIndex (1,2,7),true,(22537/125000)⟩⟩, .regular ⟨.polynomial 11,[49, 355, 6, 357, 257],⟨areaIndex (2,4,6),true,(5769/25000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 357, 359, 358, 321],⟨areaIndex (2,5,7),true,(148093/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 358, 360, 1, 322],⟨areaIndex (2,6,7),true,(29467/250000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 343, 25, 351, 245],⟨areaIndex (0,5,8),true,(187783/1000000)⟩⟩, .regular ⟨.polynomial 67,[9, 344, 352, 28, 246],⟨areaIndex (5,6,8),true,(30999/250000)⟩⟩,
   .regular ⟨.polynomial 20,[390, 64, 384, 366, 23],⟨areaIndex (1,4,8),true,(61123/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 344, 367, 354, 261],⟨areaIndex (3,8,9),true,(242609/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 345, 20, 368, 329],⟨areaIndex (0,8,9),true,(474817/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 345, 384, 369, 26],⟨areaIndex (1,7,9),true,(108631/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[374, 346, 0, 68, 330],⟨areaIndex (4,7,9),true,(28969/250000)⟩⟩, .regular ⟨.polynomial 68,[59, 6, 362, 25, 17, 389, 50],⟨areaIndex (0,3,8),true,(273191/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(273191/1000000)⟩, ⟨areaIndex (4,7,9),true,(28969/250000)⟩, ⟨areaIndex (1,7,9),true,(108631/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(474817/1000000)⟩, ⟨areaIndex (3,8,9),true,(242609/1000000)⟩, ⟨areaIndex (1,4,8),true,(61123/500000)⟩,
   ⟨areaIndex (5,6,8),true,(30999/250000)⟩, ⟨areaIndex (0,5,8),true,(187783/1000000)⟩, ⟨areaIndex (2,6,7),true,(29467/250000)⟩,
   ⟨areaIndex (2,5,7),true,(148093/500000)⟩, ⟨areaIndex (2,4,6),true,(5769/25000)⟩, ⟨areaIndex (1,2,7),true,(22537/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 69,[18, 50, 359, 13, 69, 384, 329],⟨areaIndex (1,5,6),true,(52993/250000)⟩⟩, .regular ⟨.polynomial 29,[385, 70, 51, 19, 21, 367, 342],⟨areaIndex (3,6,8),true,(219183/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 57, 374, 365, 378, 361, 340],⟨areaIndex (4,8,9),true,(183187/1000000)⟩⟩, .regular ⟨.polynomial 33,[63, 354, 370, 362, 372, 357, 321],⟨areaIndex (2,5,8),true,(108051/500000)⟩⟩,
   .regular ⟨.polynomial 71,[404, 354, 387, 28, 261, 59, 337],⟨areaIndex (0,3,7),true,(28519/200000)⟩⟩, .regular ⟨.polynomial 34,[65, 355, 372, 60, 374, 358, 332],⟨areaIndex (3,4,7),true,(88049/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 1, 375],⟨areaIndex (0,2,3),true,(46567/100000)⟩⟩, .regular ⟨.polynomial 37,[7, 14, 366],⟨areaIndex (0,3,5),true,(276987/500000)⟩⟩,
   .regular ⟨.polynomial 82,[398, 15, 362],⟨areaIndex (0,4,5),true,(373783/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 392, 378],⟨areaIndex (1,2,3),true,(45787/125000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 389, 20],⟨areaIndex (1,2,4),true,(28261/62500)⟩⟩, .regular ⟨.polynomial 87,[24, 61, 42],⟨areaIndex (1,2,8),true,(189283/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(189283/500000)⟩, ⟨areaIndex (1,2,4),true,(28261/62500)⟩, ⟨areaIndex (1,2,3),true,(45787/125000)⟩,
   ⟨areaIndex (0,4,5),true,(373783/1000000)⟩, ⟨areaIndex (0,3,5),true,(276987/500000)⟩, ⟨areaIndex (0,2,3),true,(46567/100000)⟩,
   ⟨areaIndex (3,4,7),true,(88049/500000)⟩, ⟨areaIndex (0,3,7),true,(28519/200000)⟩, ⟨areaIndex (2,5,8),true,(108051/500000)⟩,
   ⟨areaIndex (4,8,9),true,(183187/1000000)⟩, ⟨areaIndex (3,6,8),true,(219183/1000000)⟩, ⟨areaIndex (1,5,6),true,(52993/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 43,[259, 384, 16],⟨areaIndex (1,3,9),true,(171469/500000)⟩⟩, .regular ⟨.polynomial 46,[382, 380, 7],⟨areaIndex (2,3,4),true,(181049/500000)⟩⟩,
   .regular ⟨.polynomial 83,[383, 23, 29],⟨areaIndex (2,3,5),true,(23959/31250)⟩⟩, .regular ⟨.polynomial 47,[384, 23, 373],⟨areaIndex (2,3,6),true,(75967/250000)⟩⟩,
   .regular ⟨.polynomial 73,[383, 380, 17],⟨areaIndex (2,4,9),true,(75469/250000)⟩⟩, .regular ⟨.polynomial 49,[376, 15, 23],⟨areaIndex (3,5,6),true,(436179/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[377, 22, 367],⟨areaIndex (3,5,9),true,(428609/1000000)⟩⟩, .regular ⟨.polynomial 52,[373, 371, 25],⟨areaIndex (4,5,6),true,(77499/250000)⟩⟩,
   .regular ⟨.polynomial 74,[56, 271, 370],⟨areaIndex (4,5,9),false,(529267/1000000)⟩⟩, .regular ⟨.polynomial 54,[6],⟨areaIndex (3,4,5),false,(7291/31250)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(318951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[369, 377, 30, 413, 420, 402, 22],⟨areaIndex (1,6,8),true,(56261/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(56261/500000)⟩, ⟨areaIndex (2,4,5),false,(318951/500000)⟩, ⟨areaIndex (3,4,5),false,(7291/31250)⟩,
   ⟨areaIndex (4,5,9),false,(529267/1000000)⟩, ⟨areaIndex (4,5,6),true,(77499/250000)⟩, ⟨areaIndex (3,5,9),true,(428609/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(436179/1000000)⟩, ⟨areaIndex (2,4,9),true,(75469/250000)⟩, ⟨areaIndex (2,3,6),true,(75967/250000)⟩,
   ⟨areaIndex (2,3,5),true,(23959/31250)⟩, ⟨areaIndex (2,3,4),true,(181049/500000)⟩, ⟨areaIndex (1,3,9),true,(171469/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[370, 378, 31, 414, 36, 391, 33],⟨areaIndex (2,7,8),true,(29767/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[371, 379, 32, 415, 20, 19, 40],⟨areaIndex (3,7,8),true,(192243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[367, 392, 25, 39, 402, 9, 379],⟨areaIndex (4,6,9),true,(372447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[368, 393, 26, 40, 46, 2, 378],⟨areaIndex (6,7,8),true,(73631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[275, 26, 4, 412, 18, 16],⟨areaIndex (1,2,6),true,(128729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[276, 27, 5, 413, 16, 401],⟨areaIndex (1,6,9),true,(34743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[365, 3, 0, 409, 428, 21, 54],⟨areaIndex (0,5,6),true,(211121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[366, 4, 1, 410, 427, 421, 34],⟨areaIndex (0,6,8),true,(37143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[364, 380, 34, 51, 408, 29],⟨areaIndex (4,7,9),true,(115909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[364, 27, 400, 402, 26, 427],⟨areaIndex (0,2,7),true,(230197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[365, 28, 401, 403, 24, 23],⟨areaIndex (1,2,7),true,(90241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[366, 29, 402, 404, 20, 403],⟨areaIndex (2,5,7),true,(11863/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(11863/40000)⟩, ⟨areaIndex (1,2,7),true,(90241/500000)⟩, ⟨areaIndex (0,2,7),true,(230197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(115909/1000000)⟩, ⟨areaIndex (0,6,8),true,(37143/250000)⟩, ⟨areaIndex (0,5,6),true,(211121/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(34743/200000)⟩, ⟨areaIndex (1,2,6),true,(128729/1000000)⟩, ⟨areaIndex (6,7,8),true,(73631/500000)⟩,
   ⟨areaIndex (4,6,9),true,(372447/1000000)⟩, ⟨areaIndex (3,7,8),true,(192243/1000000)⟩, ⟨areaIndex (2,7,8),true,(29767/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[367, 30, 403, 405, 20, 46],⟨areaIndex (2,6,7),true,(117891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[368, 31, 404, 406, 14, 15],⟨areaIndex (4,5,7),false,(408021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[369, 32, 405, 407, 404, 20, 18],⟨areaIndex (5,6,7),true,(8661/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[16, 393, 35, 346, 381, 380],⟨areaIndex (1,2,8),false,(565361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[368, 7, 404, 407, 67, 31, 64],⟨areaIndex (0,5,7),true,(86727/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[294, 392, 15, 400, 33, 0],⟨areaIndex (0,5,8),true,(94399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[295, 393, 16, 401, 26, 408, 5],⟨areaIndex (2,6,8),true,(138069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[296, 394, 17, 402, 25, 4],⟨areaIndex (5,6,8),true,(4991/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 393, 41, 398, 389, 388],⟨areaIndex (0,8,9),false,(708507/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 40, 414],⟨areaIndex (0,2,3),true,(7278/15625)⟩⟩,
   .regular ⟨.polynomial 58,[439, 15, 412],⟨areaIndex (0,2,5),true,(397121/1000000)⟩⟩, .regular ⟨.polynomial 75,[440, 15, 4],⟨areaIndex (0,2,8),true,(379641/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(379641/1000000)⟩, ⟨areaIndex (0,2,5),true,(397121/1000000)⟩, ⟨areaIndex (0,2,3),true,(7278/15625)⟩,
   ⟨areaIndex (0,8,9),false,(708507/1000000)⟩, ⟨areaIndex (5,6,8),true,(4991/40000)⟩, ⟨areaIndex (2,6,8),true,(138069/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94399/500000)⟩, ⟨areaIndex (0,5,7),true,(86727/200000)⟩, ⟨areaIndex (1,2,8),false,(565361/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(8661/40000)⟩, ⟨areaIndex (4,5,7),false,(408021/1000000)⟩, ⟨areaIndex (2,6,7),true,(117891/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 76,[48, 6, 407],⟨areaIndex (0,3,5),true,(554989/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 436, 399],⟨areaIndex (0,5,9),true,(123927/200000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 433, 419],⟨areaIndex (1,2,3),true,(183241/500000)⟩⟩, .regular ⟨.polynomial 77,[22, 430, 61],⟨areaIndex (1,2,4),true,(452489/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 28, 9],⟨areaIndex (1,2,8),true,(9483/25000)⟩⟩, .regular ⟨.polynomial 78,[437, 29, 51],⟨areaIndex (1,3,8),true,(84941/200000)⟩⟩,
   .regular ⟨.polynomial 62,[428, 30, 26],⟨areaIndex (1,7,8),true,(22049/62500)⟩⟩, .regular ⟨.polynomial 84,[424, 19, 70],⟨areaIndex (2,3,5),true,(767077/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[425, 19, 414],⟨areaIndex (2,3,6),true,(303891/1000000)⟩⟩, .regular ⟨.polynomial 64,[416, 55, 13],⟨areaIndex (3,5,6),true,(218479/500000)⟩⟩,
   .regular ⟨.polynomial 79,[417, 32, 409],⟨areaIndex (3,5,7),true,(378243/1000000)⟩⟩, .regular ⟨.polynomial 6,[460, 431, 455, 445, 19],⟨areaIndex (0,1,9),true,(134043/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(134043/1000000)⟩, ⟨areaIndex (3,5,7),true,(378243/1000000)⟩, ⟨areaIndex (3,5,6),true,(218479/500000)⟩,
   ⟨areaIndex (2,3,6),true,(303891/1000000)⟩, ⟨areaIndex (2,3,5),true,(767077/1000000)⟩, ⟨areaIndex (1,7,8),true,(22049/62500)⟩,
   ⟨areaIndex (1,3,8),true,(84941/200000)⟩, ⟨areaIndex (1,2,8),true,(9483/25000)⟩, ⟨areaIndex (1,2,4),true,(452489/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(183241/500000)⟩, ⟨areaIndex (0,5,9),true,(123927/200000)⟩, ⟨areaIndex (0,3,5),true,(554989/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 65,[9, 36, 7, 444, 307],⟨areaIndex (1,2,6),true,(64441/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 428, 455, 430, 392],⟨areaIndex (0,2,7),true,(14389/62500)⟩⟩,
   .regular ⟨.polynomial 85,[11, 429, 10, 431, 393],⟨areaIndex (1,2,7),true,(11287/62500)⟩⟩, .regular ⟨.polynomial 11,[49, 429, 6, 431, 331],⟨areaIndex (2,4,6),true,(28859/125000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 431, 433, 432, 395],⟨areaIndex (2,5,7),true,(296661/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 432, 434, 1, 396],⟨areaIndex (2,6,7),true,(117921/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 417, 25, 425, 319],⟨areaIndex (0,5,8),true,(2953/15625)⟩⟩, .regular ⟨.polynomial 67,[9, 418, 426, 28, 320],⟨areaIndex (5,6,8),true,(31231/250000)⟩⟩,
   .regular ⟨.polynomial 20,[464, 65, 458, 440, 23],⟨areaIndex (1,4,8),true,(122347/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 418, 441, 428, 335],⟨areaIndex (3,8,9),true,(243253/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 419, 20, 442, 403],⟨areaIndex (0,8,9),true,(238259/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 419, 458, 443, 26],⟨areaIndex (1,7,9),true,(10869/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(10869/100000)⟩, ⟨areaIndex (0,8,9),true,(238259/500000)⟩, ⟨areaIndex (3,8,9),true,(243253/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(122347/1000000)⟩, ⟨areaIndex (5,6,8),true,(31231/250000)⟩, ⟨areaIndex (0,5,8),true,(2953/15625)⟩,
   ⟨areaIndex (2,6,7),true,(117921/1000000)⟩, ⟨areaIndex (2,5,7),true,(296661/1000000)⟩, ⟨areaIndex (2,4,6),true,(28859/125000)⟩,
   ⟨areaIndex (1,2,7),true,(11287/62500)⟩, ⟨areaIndex (0,2,7),true,(14389/62500)⟩, ⟨areaIndex (1,2,6),true,(64441/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[448, 420, 0, 69, 404],⟨areaIndex (4,7,9),true,(115923/1000000)⟩⟩, .regular ⟨.polynomial 68,[59, 6, 436, 25, 17, 463, 50],⟨areaIndex (0,3,8),true,(274459/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 50, 433, 13, 70, 458, 403],⟨areaIndex (1,5,6),true,(53267/250000)⟩⟩, .regular ⟨.polynomial 29,[459, 71, 51, 19, 21, 441, 416],⟨areaIndex (3,6,8),true,(110227/500000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 57, 448, 439, 452, 435, 414],⟨areaIndex (4,8,9),true,(22921/125000)⟩⟩, .regular ⟨.polynomial 33,[63, 428, 444, 436, 446, 431, 395],⟨areaIndex (2,5,8),true,(10811/50000)⟩⟩,
   .regular ⟨.polynomial 71,[478, 428, 461, 28, 335, 59, 411],⟨areaIndex (0,3,7),true,(71491/500000)⟩⟩, .regular ⟨.polynomial 34,[65, 429, 446, 60, 448, 432, 406],⟨areaIndex (3,4,7),true,(17631/100000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 1, 449],⟨areaIndex (0,2,3),true,(233103/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 14, 440],⟨areaIndex (0,3,5),true,(556451/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[472, 15, 436],⟨areaIndex (0,4,5),true,(23437/62500)⟩⟩, .regular ⟨.polynomial 39,[20, 466, 452],⟨areaIndex (1,2,3),true,(5728/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(5728/15625)⟩, ⟨areaIndex (0,4,5),true,(23437/62500)⟩, ⟨areaIndex (0,3,5),true,(556451/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(233103/500000)⟩, ⟨areaIndex (3,4,7),true,(17631/100000)⟩, ⟨areaIndex (0,3,7),true,(71491/500000)⟩,
   ⟨areaIndex (2,5,8),true,(10811/50000)⟩, ⟨areaIndex (4,8,9),true,(22921/125000)⟩, ⟨areaIndex (3,6,8),true,(110227/500000)⟩,
   ⟨areaIndex (1,5,6),true,(53267/250000)⟩, ⟨areaIndex (0,3,8),true,(274459/1000000)⟩, ⟨areaIndex (4,7,9),true,(115923/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[23, 463, 20],⟨areaIndex (1,2,4),true,(226377/500000)⟩⟩, .regular ⟨.polynomial 87,[24, 61, 42],⟨areaIndex (1,2,8),true,(379473/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[333, 458, 16],⟨areaIndex (1,3,9),true,(171791/500000)⟩⟩, .regular ⟨.polynomial 46,[456, 454, 7],⟨areaIndex (2,3,4),true,(36231/100000)⟩⟩,
   .regular ⟨.polynomial 83,[457, 23, 29],⟨areaIndex (2,3,5),true,(23997/31250)⟩⟩, .regular ⟨.polynomial 47,[458, 23, 447],⟨areaIndex (2,3,6),true,(303921/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[457, 454, 17],⟨areaIndex (2,4,9),true,(301923/1000000)⟩⟩, .regular ⟨.polynomial 49,[450, 15, 23],⟨areaIndex (3,5,6),true,(219189/500000)⟩⟩,
   .regular ⟨.polynomial 51,[451, 22, 441],⟨areaIndex (3,5,9),true,(429253/1000000)⟩⟩, .regular ⟨.polynomial 52,[447, 445, 25],⟨areaIndex (4,5,6),true,(77731/250000)⟩⟩,
   .regular ⟨.polynomial 74,[56, 345, 444],⟨areaIndex (4,5,9),false,(528509/1000000)⟩⟩, .regular ⟨.polynomial 54,[6],⟨areaIndex (3,4,5),false,(7253/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(7253/31250)⟩, ⟨areaIndex (4,5,9),false,(528509/1000000)⟩, ⟨areaIndex (4,5,6),true,(77731/250000)⟩,
   ⟨areaIndex (3,5,9),true,(429253/1000000)⟩, ⟨areaIndex (3,5,6),true,(219189/500000)⟩, ⟨areaIndex (2,4,9),true,(301923/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(303921/1000000)⟩, ⟨areaIndex (2,3,5),true,(23997/31250)⟩, ⟨areaIndex (2,3,4),true,(36231/100000)⟩,
   ⟨areaIndex (1,3,9),true,(171791/500000)⟩, ⟨areaIndex (1,2,8),true,(379473/1000000)⟩, ⟨areaIndex (1,2,4),true,(226377/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(63769/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[443, 451, 30, 487, 494, 476, 22],⟨areaIndex (1,6,8),true,(56351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[444, 452, 31, 488, 36, 465, 33],⟨areaIndex (2,7,8),true,(148937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[445, 453, 32, 489, 20, 19, 40],⟨areaIndex (3,7,8),true,(192701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[441, 466, 25, 39, 476, 9, 453],⟨areaIndex (4,6,9),true,(74507/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[442, 467, 26, 40, 46, 2, 452],⟨areaIndex (6,7,8),true,(147511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[349, 26, 4, 486, 18, 16],⟨areaIndex (1,2,6),true,(64519/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[350, 27, 5, 487, 16, 475],⟨areaIndex (1,6,9),true,(86971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[439, 3, 0, 483, 502, 21, 54],⟨areaIndex (0,5,6),true,(211709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[440, 4, 1, 484, 501, 495, 34],⟨areaIndex (0,6,8),true,(74383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[438, 454, 34, 51, 482, 29],⟨areaIndex (4,7,9),true,(2319/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[438, 27, 474, 476, 26, 501],⟨areaIndex (0,2,7),true,(46063/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(46063/200000)⟩, ⟨areaIndex (4,7,9),true,(2319/20000)⟩, ⟨areaIndex (0,6,8),true,(74383/500000)⟩,
   ⟨areaIndex (0,5,6),true,(211709/1000000)⟩, ⟨areaIndex (1,6,9),true,(86971/500000)⟩, ⟨areaIndex (1,2,6),true,(64519/500000)⟩,
   ⟨areaIndex (6,7,8),true,(147511/1000000)⟩, ⟨areaIndex (4,6,9),true,(74507/200000)⟩, ⟨areaIndex (3,7,8),true,(192701/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(148937/1000000)⟩, ⟨areaIndex (1,6,8),true,(56351/500000)⟩, ⟨areaIndex (2,4,5),false,(63769/100000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[439, 28, 475, 477, 24, 23],⟨areaIndex (1,2,7),true,(7227/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[440, 29, 476, 478, 20, 477],⟨areaIndex (2,5,7),true,(296843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[441, 30, 477, 479, 20, 46],⟨areaIndex (2,6,7),true,(14741/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[442, 31, 478, 480, 14, 15],⟨areaIndex (4,5,7),false,(203817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[443, 32, 479, 481, 478, 20, 18],⟨areaIndex (5,6,7),true,(108607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[16, 467, 35, 420, 455, 454],⟨areaIndex (1,2,8),false,(565329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[442, 7, 478, 481, 67, 31, 64],⟨areaIndex (0,5,7),true,(217511/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[368, 466, 15, 474, 33, 0],⟨areaIndex (0,5,8),true,(189537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[369, 467, 16, 475, 26, 482, 5],⟨areaIndex (2,6,8),true,(69043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[370, 468, 17, 476, 25, 4],⟨areaIndex (5,6,8),true,(125327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 467, 41, 472, 463, 462],⟨areaIndex (0,8,9),false,(70829/100000)⟩⟩, .regular ⟨.polynomial 57,[11, 40, 488],⟨areaIndex (0,2,3),true,(466297/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(466297/1000000)⟩, ⟨areaIndex (0,8,9),false,(70829/100000)⟩, ⟨areaIndex (5,6,8),true,(125327/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(69043/500000)⟩, ⟨areaIndex (0,5,8),true,(189537/1000000)⟩, ⟨areaIndex (0,5,7),true,(217511/500000)⟩,
   ⟨areaIndex (1,2,8),false,(565329/1000000)⟩, ⟨areaIndex (5,6,7),true,(108607/500000)⟩, ⟨areaIndex (4,5,7),false,(203817/500000)⟩,
   ⟨areaIndex (2,6,7),true,(14741/125000)⟩, ⟨areaIndex (2,5,7),true,(296843/1000000)⟩, ⟨areaIndex (1,2,7),true,(7227/40000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 58,[513, 15, 486],⟨areaIndex (0,2,5),true,(397709/1000000)⟩⟩, .regular ⟨.polynomial 75,[514, 15, 4],⟨areaIndex (0,2,8),true,(94963/250000)⟩⟩,
   .regular ⟨.polynomial 76,[48, 6, 481],⟨areaIndex (0,3,5),true,(139249/250000)⟩⟩, .regular ⟨.polynomial 1,[8, 510, 473],⟨areaIndex (0,5,9),true,(310511/500000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 507, 493],⟨areaIndex (1,2,3),true,(14667/40000)⟩⟩, .regular ⟨.polynomial 77,[22, 504, 61],⟨areaIndex (1,2,4),true,(45291/100000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 28, 9],⟨areaIndex (1,2,8),true,(189913/500000)⟩⟩, .regular ⟨.polynomial 78,[511, 29, 51],⟨areaIndex (1,3,8),true,(106539/250000)⟩⟩,
   .regular ⟨.polynomial 62,[502, 30, 26],⟨areaIndex (1,7,8),true,(353213/1000000)⟩⟩, .regular ⟨.polynomial 84,[498, 19, 70],⟨areaIndex (2,3,5),true,(384043/500000)⟩⟩,
   .regular ⟨.polynomial 63,[499, 19, 488],⟨areaIndex (2,3,6),true,(37991/125000)⟩⟩, .regular ⟨.polynomial 64,[490, 55, 13],⟨areaIndex (3,5,6),true,(438781/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(438781/1000000)⟩, ⟨areaIndex (2,3,6),true,(37991/125000)⟩, ⟨areaIndex (2,3,5),true,(384043/500000)⟩,
   ⟨areaIndex (1,7,8),true,(353213/1000000)⟩, ⟨areaIndex (1,3,8),true,(106539/250000)⟩, ⟨areaIndex (1,2,8),true,(189913/500000)⟩,
   ⟨areaIndex (1,2,4),true,(45291/100000)⟩, ⟨areaIndex (1,2,3),true,(14667/40000)⟩, ⟨areaIndex (0,5,9),true,(310511/500000)⟩,
   ⟨areaIndex (0,3,5),true,(139249/250000)⟩, ⟨areaIndex (0,2,8),true,(94963/250000)⟩, ⟨areaIndex (0,2,5),true,(397709/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 79,[491, 32, 483],⟨areaIndex (3,5,7),true,(378701/1000000)⟩⟩, .regular ⟨.polynomial 6,[534, 505, 529, 519, 19],⟨areaIndex (0,1,9),true,(134051/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 36, 7, 518, 381],⟨areaIndex (1,2,6),true,(129109/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 502, 529, 504, 466],⟨areaIndex (0,2,7),true,(46067/200000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 503, 10, 505, 467],⟨areaIndex (1,2,7),true,(22591/125000)⟩⟩, .regular ⟨.polynomial 11,[49, 503, 6, 505, 405],⟨areaIndex (2,4,6),true,(230917/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 505, 507, 506, 469],⟨areaIndex (2,5,7),true,(296883/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 506, 508, 1, 470],⟨areaIndex (2,6,7),true,(117939/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 491, 25, 499, 393],⟨areaIndex (0,5,8),true,(189641/1000000)⟩⟩, .regular ⟨.polynomial 67,[9, 492, 500, 28, 394],⟨areaIndex (5,6,8),true,(25081/200000)⟩⟩,
   .regular ⟨.polynomial 20,[538, 65, 532, 514, 23],⟨areaIndex (1,4,8),true,(7651/62500)⟩⟩, .regular ⟨.polynomial 21,[15, 492, 515, 502, 409],⟨areaIndex (3,8,9),true,(243569/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(243569/1000000)⟩, ⟨areaIndex (1,4,8),true,(7651/62500)⟩, ⟨areaIndex (5,6,8),true,(25081/200000)⟩,
   ⟨areaIndex (0,5,8),true,(189641/1000000)⟩, ⟨areaIndex (2,6,7),true,(117939/1000000)⟩, ⟨areaIndex (2,5,7),true,(296883/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(230917/1000000)⟩, ⟨areaIndex (1,2,7),true,(22591/125000)⟩, ⟨areaIndex (0,2,7),true,(46067/200000)⟩,
   ⟨areaIndex (1,2,6),true,(129109/1000000)⟩, ⟨areaIndex (0,1,9),true,(134051/1000000)⟩, ⟨areaIndex (3,5,7),true,(378701/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 86,[10, 493, 20, 516, 477],⟨areaIndex (0,8,9),true,(95511/200000)⟩⟩, .regular ⟨.polynomial 23,[11, 493, 532, 517, 26],⟨areaIndex (1,7,9),true,(27181/250000)⟩⟩,
   .regular ⟨.polynomial 24,[522, 494, 0, 69, 478],⟨areaIndex (4,7,9),true,(115959/1000000)⟩⟩, .regular ⟨.polynomial 68,[59, 6, 510, 25, 17, 537, 50],⟨areaIndex (0,3,8),true,(6879/25000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 50, 507, 13, 70, 532, 477],⟨areaIndex (1,5,6),true,(213579/1000000)⟩⟩, .regular ⟨.polynomial 29,[533, 71, 51, 19, 21, 515, 490],⟨areaIndex (3,6,8),true,(44211/200000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 57, 522, 513, 526, 509, 488],⟨areaIndex (4,8,9),true,(183477/1000000)⟩⟩, .regular ⟨.polynomial 33,[63, 502, 518, 510, 520, 505, 469],⟨areaIndex (2,5,8),true,(13519/62500)⟩⟩,
   .regular ⟨.polynomial 71,[552, 502, 535, 28, 409, 59, 485],⟨areaIndex (0,3,7),true,(143213/1000000)⟩⟩, .regular ⟨.polynomial 34,[65, 503, 520, 60, 522, 506, 480],⟨areaIndex (3,4,7),true,(88219/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 1, 523],⟨areaIndex (0,2,3),true,(116637/250000)⟩⟩, .regular ⟨.polynomial 37,[7, 14, 514],⟨areaIndex (0,3,5),true,(557801/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(557801/1000000)⟩, ⟨areaIndex (0,2,3),true,(116637/250000)⟩, ⟨areaIndex (3,4,7),true,(88219/500000)⟩,
   ⟨areaIndex (0,3,7),true,(143213/1000000)⟩, ⟨areaIndex (2,5,8),true,(13519/62500)⟩, ⟨areaIndex (4,8,9),true,(183477/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(44211/200000)⟩, ⟨areaIndex (1,5,6),true,(213579/1000000)⟩, ⟨areaIndex (0,3,8),true,(6879/25000)⟩,
   ⟨areaIndex (4,7,9),true,(115959/1000000)⟩, ⟨areaIndex (1,7,9),true,(27181/250000)⟩, ⟨areaIndex (0,8,9),true,(95511/200000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 82,[546, 15, 510],⟨areaIndex (0,4,5),true,(375641/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 540, 526],⟨areaIndex (1,2,3),true,(45841/125000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 537, 20],⟨areaIndex (1,2,4),true,(226513/500000)⟩⟩, .regular ⟨.polynomial 87,[24, 61, 42],⟨areaIndex (1,2,8),true,(379897/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[407, 532, 16],⟨areaIndex (1,3,9),true,(171949/500000)⟩⟩, .regular ⟨.polynomial 46,[530, 528, 7],⟨areaIndex (2,3,4),true,(181219/500000)⟩⟩,
   .regular ⟨.polynomial 83,[531, 23, 29],⟨areaIndex (2,3,5),true,(96073/125000)⟩⟩, .regular ⟨.polynomial 47,[532, 23, 521],⟨areaIndex (2,3,6),true,(303939/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[531, 528, 17],⟨areaIndex (2,4,9),true,(301959/1000000)⟩⟩, .regular ⟨.polynomial 49,[524, 15, 23],⟨areaIndex (3,5,6),true,(21973/50000)⟩⟩,
   .regular ⟨.polynomial 51,[525, 22, 515],⟨areaIndex (3,5,9),true,(429569/1000000)⟩⟩, .regular ⟨.polynomial 52,[521, 519, 25],⟨areaIndex (4,5,6),true,(62281/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(62281/200000)⟩, ⟨areaIndex (3,5,9),true,(429569/1000000)⟩, ⟨areaIndex (3,5,6),true,(21973/50000)⟩,
   ⟨areaIndex (2,4,9),true,(301959/1000000)⟩, ⟨areaIndex (2,3,6),true,(303939/1000000)⟩, ⟨areaIndex (2,3,5),true,(96073/125000)⟩,
   ⟨areaIndex (2,3,4),true,(181219/500000)⟩, ⟨areaIndex (1,3,9),true,(171949/500000)⟩, ⟨areaIndex (1,2,8),true,(379897/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(226513/500000)⟩, ⟨areaIndex (1,2,3),true,(45841/125000)⟩, ⟨areaIndex (0,4,5),true,(375641/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 74,[56, 419, 518],⟨areaIndex (4,5,9),false,(264061/500000)⟩⟩, .regular ⟨.polynomial 54,[6],⟨areaIndex (3,4,5),false,(28927/125000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(318781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[517, 525, 30, 561, 568, 550, 22],⟨areaIndex (1,6,8),true,(56393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[518, 526, 31, 562, 36, 539, 33],⟨areaIndex (2,7,8),true,(2328/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[519, 527, 32, 563, 20, 19, 40],⟨areaIndex (3,7,8),true,(192973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[515, 540, 25, 39, 550, 9, 527],⟨areaIndex (4,6,9),true,(186293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[516, 541, 26, 40, 46, 2, 526],⟨areaIndex (6,7,8),true,(9227/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[423, 26, 4, 560, 18, 16],⟨areaIndex (1,2,6),true,(129183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[424, 27, 5, 561, 16, 549],⟨areaIndex (1,6,9),true,(3481/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[513, 3, 0, 557, 576, 21, 54],⟨areaIndex (0,5,6),true,(212039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[514, 4, 1, 558, 575, 569, 34],⟨areaIndex (0,6,8),true,(29777/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(29777/200000)⟩, ⟨areaIndex (0,5,6),true,(212039/1000000)⟩, ⟨areaIndex (1,6,9),true,(3481/20000)⟩,
   ⟨areaIndex (1,2,6),true,(129183/1000000)⟩, ⟨areaIndex (6,7,8),true,(9227/62500)⟩, ⟨areaIndex (4,6,9),true,(186293/500000)⟩,
   ⟨areaIndex (3,7,8),true,(192973/1000000)⟩, ⟨areaIndex (2,7,8),true,(2328/15625)⟩, ⟨areaIndex (1,6,8),true,(56393/500000)⟩,
   ⟨areaIndex (2,4,5),false,(318781/500000)⟩, ⟨areaIndex (3,4,5),false,(28927/125000)⟩, ⟨areaIndex (4,5,9),false,(264061/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[512, 528, 34, 51, 556, 29],⟨areaIndex (4,7,9),true,(4639/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[512, 27, 548, 550, 26, 575],⟨areaIndex (0,2,7),true,(230391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[513, 28, 549, 551, 24, 23],⟨areaIndex (1,2,7),true,(36153/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[514, 29, 550, 552, 20, 551],⟨areaIndex (2,5,7),true,(296993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[515, 30, 551, 553, 20, 46],⟨areaIndex (2,6,7),true,(58971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[516, 31, 552, 554, 14, 15],⟨areaIndex (4,5,7),false,(101853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[517, 32, 553, 555, 552, 20, 18],⟨areaIndex (5,6,7),true,(217559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[16, 541, 35, 494, 529, 528],⟨areaIndex (1,2,8),false,(565309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[516, 7, 552, 555, 67, 31, 64],⟨areaIndex (0,5,7),true,(217909/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[442, 540, 15, 548, 33, 0],⟨areaIndex (0,5,8),true,(189947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[443, 541, 16, 549, 26, 556, 5],⟨areaIndex (2,6,8),true,(34523/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[444, 542, 17, 550, 25, 4],⟨areaIndex (5,6,8),true,(157/1250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(157/1250)⟩, ⟨areaIndex (2,6,8),true,(34523/250000)⟩, ⟨areaIndex (0,5,8),true,(189947/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(217909/500000)⟩, ⟨areaIndex (1,2,8),false,(565309/1000000)⟩, ⟨areaIndex (5,6,7),true,(217559/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(101853/250000)⟩, ⟨areaIndex (2,6,7),true,(58971/500000)⟩, ⟨areaIndex (2,5,7),true,(296993/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(36153/200000)⟩, ⟨areaIndex (0,2,7),true,(230391/1000000)⟩, ⟨areaIndex (4,7,9),true,(4639/40000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 541, 41, 546, 537, 536],⟨areaIndex (0,8,9),false,(708179/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 40, 562],⟨areaIndex (0,2,3),true,(116651/250000)⟩⟩,
   .regular ⟨.polynomial 58,[587, 15, 560],⟨areaIndex (0,2,5),true,(398039/1000000)⟩⟩, .regular ⟨.polynomial 75,[588, 15, 4],⟨areaIndex (0,2,8),true,(379977/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[48, 6, 555],⟨areaIndex (0,3,5),true,(558107/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 584, 547],⟨areaIndex (0,5,9),true,(310909/500000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 581, 567],⟨areaIndex (1,2,3),true,(73353/200000)⟩⟩, .regular ⟨.polynomial 77,[22, 578, 61],⟨areaIndex (1,2,4),true,(4531/10000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 28, 9],⟨areaIndex (1,2,8),true,(380061/1000000)⟩⟩, .regular ⟨.polynomial 78,[585, 29, 51],⟨areaIndex (1,3,8),true,(426841/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[576, 30, 26],⟨areaIndex (1,7,8),true,(176709/500000)⟩⟩, .regular ⟨.polynomial 84,[572, 19, 70],⟨areaIndex (2,3,5),true,(384347/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(384347/500000)⟩, ⟨areaIndex (1,7,8),true,(176709/500000)⟩, ⟨areaIndex (1,3,8),true,(426841/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(380061/1000000)⟩, ⟨areaIndex (1,2,4),true,(4531/10000)⟩, ⟨areaIndex (1,2,3),true,(73353/200000)⟩,
   ⟨areaIndex (0,5,9),true,(310909/500000)⟩, ⟨areaIndex (0,3,5),true,(558107/1000000)⟩, ⟨areaIndex (0,2,8),true,(379977/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(398039/1000000)⟩, ⟨areaIndex (0,2,3),true,(116651/250000)⟩, ⟨areaIndex (0,8,9),false,(708179/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 63,[573, 19, 562],⟨areaIndex (2,3,6),true,(151971/500000)⟩⟩, .regular ⟨.polynomial 64,[564, 55, 13],⟨areaIndex (3,5,6),true,(87931/200000)⟩⟩,
   .regular ⟨.polynomial 79,[565, 32, 557],⟨areaIndex (3,5,7),true,(378973/1000000)⟩⟩, .regular ⟨.polynomial 6,[608, 579, 603, 593, 19],⟨areaIndex (0,1,9),true,(16757/125000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 36, 7, 592, 455],⟨areaIndex (1,2,6),true,(25843/200000)⟩⟩, .regular ⟨.polynomial 10,[15, 576, 603, 578, 540],⟨areaIndex (0,2,7),true,(230403/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 577, 10, 579, 541],⟨areaIndex (1,2,7),true,(180789/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 577, 6, 579, 479],⟨areaIndex (2,4,6),true,(230939/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 579, 581, 580, 543],⟨areaIndex (2,5,7),true,(148509/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 580, 582, 1, 544],⟨areaIndex (2,6,7),true,(117947/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 565, 25, 573, 467],⟨areaIndex (0,5,8),true,(95003/500000)⟩⟩, .regular ⟨.polynomial 67,[9, 566, 574, 28, 468],⟨areaIndex (5,6,8),true,(62819/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(62819/500000)⟩, ⟨areaIndex (0,5,8),true,(95003/500000)⟩, ⟨areaIndex (2,6,7),true,(117947/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(148509/500000)⟩, ⟨areaIndex (2,4,6),true,(230939/1000000)⟩, ⟨areaIndex (1,2,7),true,(180789/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(230403/1000000)⟩, ⟨areaIndex (1,2,6),true,(25843/200000)⟩, ⟨areaIndex (0,1,9),true,(16757/125000)⟩,
   ⟨areaIndex (3,5,7),true,(378973/1000000)⟩, ⟨areaIndex (3,5,6),true,(87931/200000)⟩, ⟨areaIndex (2,3,6),true,(151971/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 20,[612, 65, 606, 588, 23],⟨areaIndex (1,4,8),true,(61227/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 566, 589, 576, 483],⟨areaIndex (3,8,9),true,(121859/500000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 567, 20, 590, 551],⟨areaIndex (0,8,9),true,(478151/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 567, 606, 591, 26],⟨areaIndex (1,7,9),true,(54371/500000)⟩⟩,
   .regular ⟨.polynomial 24,[596, 568, 0, 69, 552],⟨areaIndex (4,7,9),true,(5799/50000)⟩⟩, .regular ⟨.polynomial 68,[59, 6, 584, 25, 17, 611, 50],⟨areaIndex (0,3,8),true,(17223/62500)⟩⟩,
   .regular ⟨.polynomial 69,[18, 50, 581, 13, 70, 606, 551],⟨areaIndex (1,5,6),true,(4277/20000)⟩⟩, .regular ⟨.polynomial 29,[607, 71, 51, 19, 21, 589, 564],⟨areaIndex (3,6,8),true,(55341/250000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 57, 596, 587, 600, 583, 562],⟨areaIndex (4,8,9),true,(183533/1000000)⟩⟩, .regular ⟨.polynomial 33,[63, 576, 592, 584, 594, 579, 543],⟨areaIndex (2,5,8),true,(108177/500000)⟩⟩,
   .regular ⟨.polynomial 71,[626, 576, 609, 28, 483, 59, 559],⟨areaIndex (0,3,7),true,(71669/500000)⟩⟩, .regular ⟨.polynomial 34,[65, 577, 594, 60, 596, 580, 554],⟨areaIndex (3,4,7),true,(35301/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(35301/200000)⟩, ⟨areaIndex (0,3,7),true,(71669/500000)⟩, ⟨areaIndex (2,5,8),true,(108177/500000)⟩,
   ⟨areaIndex (4,8,9),true,(183533/1000000)⟩, ⟨areaIndex (3,6,8),true,(55341/250000)⟩, ⟨areaIndex (1,5,6),true,(4277/20000)⟩,
   ⟨areaIndex (0,3,8),true,(17223/62500)⟩, ⟨areaIndex (4,7,9),true,(5799/50000)⟩, ⟨areaIndex (1,7,9),true,(54371/500000)⟩,
   ⟨areaIndex (0,8,9),true,(478151/1000000)⟩, ⟨areaIndex (3,8,9),true,(121859/500000)⟩, ⟨areaIndex (1,4,8),true,(61227/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 36,[18, 1, 597],⟨areaIndex (0,2,3),true,(466741/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 14, 588],⟨areaIndex (0,3,5),true,(279287/500000)⟩⟩,
   .regular ⟨.polynomial 82,[620, 15, 584],⟨areaIndex (0,4,5),true,(188003/500000)⟩⟩, .regular ⟨.polynomial 39,[20, 614, 600],⟨areaIndex (1,2,3),true,(366789/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 611, 20],⟨areaIndex (1,2,4),true,(226577/500000)⟩⟩, .regular ⟨.polynomial 87,[24, 61, 42],⟨areaIndex (1,2,8),true,(380093/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[481, 606, 16],⟨areaIndex (1,3,9),true,(344047/1000000)⟩⟩, .regular ⟨.polynomial 46,[604, 602, 7],⟨areaIndex (2,3,4),true,(72501/200000)⟩⟩,
   .regular ⟨.polynomial 83,[605, 23, 29],⟨areaIndex (2,3,5),true,(768991/1000000)⟩⟩, .regular ⟨.polynomial 47,[606, 23, 595],⟨areaIndex (2,3,6),true,(303947/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[605, 602, 17],⟨areaIndex (2,4,9),true,(15099/50000)⟩⟩, .regular ⟨.polynomial 49,[598, 15, 23],⟨areaIndex (3,5,6),true,(220001/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(220001/500000)⟩, ⟨areaIndex (2,4,9),true,(15099/50000)⟩, ⟨areaIndex (2,3,6),true,(303947/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(768991/1000000)⟩, ⟨areaIndex (2,3,4),true,(72501/200000)⟩, ⟨areaIndex (1,3,9),true,(344047/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(380093/1000000)⟩, ⟨areaIndex (1,2,4),true,(226577/500000)⟩, ⟨areaIndex (1,2,3),true,(366789/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(188003/500000)⟩, ⟨areaIndex (0,3,5),true,(279287/500000)⟩, ⟨areaIndex (0,2,3),true,(466741/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 51,[599, 22, 589],⟨areaIndex (3,5,9),true,(214859/500000)⟩⟩, .regular ⟨.polynomial 52,[595, 593, 25],⟨areaIndex (4,5,6),true,(155819/500000)⟩⟩,
   .regular ⟨.polynomial 74,[56, 493, 592],⟨areaIndex (4,5,9),false,(5279/10000)⟩⟩, .regular ⟨.polynomial 54,[6],⟨areaIndex (3,4,5),false,(231009/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(127499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[591, 599, 30, 635, 642, 624, 22],⟨areaIndex (1,6,8),true,(11283/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[592, 600, 31, 636, 36, 613, 33],⟨areaIndex (2,7,8),true,(5961/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[593, 601, 32, 637, 20, 19, 40],⟨areaIndex (3,7,8),true,(48281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[589, 614, 25, 39, 624, 9, 601],⟨areaIndex (4,6,9),true,(372613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[590, 615, 26, 40, 46, 2, 600],⟨areaIndex (6,7,8),true,(73847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[497, 26, 4, 634, 18, 16],⟨areaIndex (1,2,6),true,(32313/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[498, 27, 5, 635, 16, 623],⟨areaIndex (1,6,9),true,(21763/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(21763/125000)⟩, ⟨areaIndex (1,2,6),true,(32313/250000)⟩, ⟨areaIndex (6,7,8),true,(73847/500000)⟩,
   ⟨areaIndex (4,6,9),true,(372613/1000000)⟩, ⟨areaIndex (3,7,8),true,(48281/250000)⟩, ⟨areaIndex (2,7,8),true,(5961/40000)⟩,
   ⟨areaIndex (1,6,8),true,(11283/100000)⟩, ⟨areaIndex (2,4,5),false,(127499/200000)⟩, ⟨areaIndex (3,4,5),false,(231009/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(5279/10000)⟩, ⟨areaIndex (4,5,6),true,(155819/500000)⟩, ⟨areaIndex (3,5,9),true,(214859/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[587, 3, 0, 631, 650, 21, 54],⟨areaIndex (0,5,6),true,(3316/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[588, 4, 1, 632, 649, 643, 34],⟨areaIndex (0,6,8),true,(148953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[586, 602, 34, 51, 630, 29],⟨areaIndex (4,7,9),true,(28997/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[586, 27, 622, 624, 26, 649],⟨areaIndex (0,2,7),true,(230433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[587, 28, 623, 625, 24, 23],⟨areaIndex (1,2,7),true,(180807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[588, 29, 624, 626, 20, 625],⟨areaIndex (2,5,7),true,(297083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[589, 30, 625, 627, 20, 46],⟨areaIndex (2,6,7),true,(29487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[590, 31, 626, 628, 14, 15],⟨areaIndex (4,5,7),false,(81457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[591, 32, 627, 629, 626, 20, 18],⟨areaIndex (5,6,7),true,(21773/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[16, 615, 35, 568, 603, 602],⟨areaIndex (1,2,8),false,(565299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[590, 7, 626, 629, 67, 31, 64],⟨areaIndex (0,5,7),true,(436269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[516, 614, 15, 622, 33, 0],⟨areaIndex (0,5,8),true,(190181/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(190181/1000000)⟩, ⟨areaIndex (0,5,7),true,(436269/1000000)⟩, ⟨areaIndex (1,2,8),false,(565299/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(21773/100000)⟩, ⟨areaIndex (4,5,7),false,(81457/200000)⟩, ⟨areaIndex (2,6,7),true,(29487/250000)⟩,
   ⟨areaIndex (2,5,7),true,(297083/1000000)⟩, ⟨areaIndex (1,2,7),true,(180807/1000000)⟩, ⟨areaIndex (0,2,7),true,(230433/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(28997/250000)⟩, ⟨areaIndex (0,6,8),true,(148953/1000000)⟩, ⟨areaIndex (0,5,6),true,(3316/15625)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[517, 615, 16, 623, 26, 630, 5],⟨areaIndex (2,6,8),true,(27619/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[518, 616, 17, 624, 25, 4],⟨areaIndex (5,6,8),true,(125737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 615, 41, 620, 611, 610],⟨areaIndex (0,8,9),false,(177029/250000)⟩⟩, .regular ⟨.polynomial 57,[11, 40, 636],⟨areaIndex (0,2,3),true,(466771/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[661, 15, 634],⟨areaIndex (0,2,5),true,(24889/62500)⟩⟩, .regular ⟨.polynomial 75,[662, 15, 4],⟨areaIndex (0,2,8),true,(23753/62500)⟩⟩,
   .regular ⟨.polynomial 76,[48, 6, 629],⟨areaIndex (0,3,5),true,(558749/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 658, 621],⟨areaIndex (0,5,9),true,(622269/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 655, 641],⟨areaIndex (1,2,3),true,(366807/1000000)⟩⟩, .regular ⟨.polynomial 77,[22, 652, 61],⟨areaIndex (1,2,4),true,(453191/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 28, 9],⟨areaIndex (1,2,8),true,(380177/1000000)⟩⟩, .regular ⟨.polynomial 78,[659, 29, 51],⟨areaIndex (1,3,8),true,(213597/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(213597/500000)⟩, ⟨areaIndex (1,2,8),true,(380177/1000000)⟩, ⟨areaIndex (1,2,4),true,(453191/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(366807/1000000)⟩, ⟨areaIndex (0,5,9),true,(622269/1000000)⟩, ⟨areaIndex (0,3,5),true,(558749/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(23753/62500)⟩, ⟨areaIndex (0,2,5),true,(24889/62500)⟩, ⟨areaIndex (0,2,3),true,(466771/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(177029/250000)⟩, ⟨areaIndex (5,6,8),true,(125737/1000000)⟩, ⟨areaIndex (2,6,8),true,(27619/200000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 62,[650, 30, 26],⟨areaIndex (1,7,8),true,(88381/250000)⟩⟩, .regular ⟨.polynomial 84,[646, 19, 70],⟨areaIndex (2,3,5),true,(24033/31250)⟩⟩,
   .regular ⟨.polynomial 63,[647, 19, 636],⟨areaIndex (2,3,6),true,(75987/250000)⟩⟩, .regular ⟨.polynomial 64,[638, 55, 13],⟨areaIndex (3,5,6),true,(440101/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[639, 32, 631],⟨areaIndex (3,5,7),true,(94781/250000)⟩⟩, .regular ⟨.polynomial 6,[682, 653, 677, 667, 19],⟨areaIndex (0,1,9),true,(67029/500000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 36, 7, 666, 529],⟨areaIndex (1,2,6),true,(129269/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 650, 677, 652, 614],⟨areaIndex (0,2,7),true,(5761/25000)⟩⟩,
   .regular ⟨.polynomial 85,[11, 651, 10, 653, 615],⟨areaIndex (1,2,7),true,(180819/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 651, 6, 653, 553],⟨areaIndex (2,4,6),true,(4619/20000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 653, 655, 654, 617],⟨areaIndex (2,5,7),true,(297097/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 654, 656, 1, 618],⟨areaIndex (2,6,7),true,(117951/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(117951/1000000)⟩, ⟨areaIndex (2,5,7),true,(297097/1000000)⟩, ⟨areaIndex (2,4,6),true,(4619/20000)⟩,
   ⟨areaIndex (1,2,7),true,(180819/1000000)⟩, ⟨areaIndex (0,2,7),true,(5761/25000)⟩, ⟨areaIndex (1,2,6),true,(129269/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(67029/500000)⟩, ⟨areaIndex (3,5,7),true,(94781/250000)⟩, ⟨areaIndex (3,5,6),true,(440101/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(75987/250000)⟩, ⟨areaIndex (2,3,5),true,(24033/31250)⟩, ⟨areaIndex (1,7,8),true,(88381/250000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 81,[17, 639, 25, 647, 541],⟨areaIndex (0,5,8),true,(38043/200000)⟩⟩, .regular ⟨.polynomial 67,[9, 640, 648, 28, 542],⟨areaIndex (5,6,8),true,(31439/250000)⟩⟩,
   .regular ⟨.polynomial 20,[686, 65, 680, 662, 23],⟨areaIndex (1,4,8),true,(61237/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 640, 663, 650, 557],⟨areaIndex (3,8,9),true,(121897/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 640, 679, 664, 25],⟨areaIndex (1,7,9),true,(6797/62500)⟩⟩, .regular ⟨.polynomial 68,[57, 4, 656, 23, 15, 683, 48],⟨areaIndex (0,3,8),true,(275799/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 48, 653, 11, 68, 678, 623],⟨areaIndex (1,5,6),true,(107001/500000)⟩⟩, .regular ⟨.polynomial 29,[679, 69, 49, 17, 19, 661, 636],⟨areaIndex (3,6,8),true,(221533/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 55, 668, 659, 672, 655, 634],⟨areaIndex (4,8,9),true,(4589/25000)⟩⟩, .regular ⟨.polynomial 33,[61, 648, 664, 656, 666, 651, 615],⟨areaIndex (2,5,8),true,(216381/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[698, 648, 681, 26, 555, 57, 631],⟨areaIndex (0,3,7),true,(28681/200000)⟩⟩, .regular ⟨.polynomial 34,[63, 649, 666, 58, 668, 652, 626],⟨areaIndex (3,4,7),true,(88269/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(88269/500000)⟩, ⟨areaIndex (0,3,7),true,(28681/200000)⟩, ⟨areaIndex (2,5,8),true,(216381/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(4589/25000)⟩, ⟨areaIndex (3,6,8),true,(221533/1000000)⟩, ⟨areaIndex (1,5,6),true,(107001/500000)⟩,
   ⟨areaIndex (0,3,8),true,(275799/1000000)⟩, ⟨areaIndex (1,7,9),true,(6797/62500)⟩, ⟨areaIndex (3,8,9),true,(121897/500000)⟩,
   ⟨areaIndex (1,4,8),true,(61237/500000)⟩, ⟨areaIndex (5,6,8),true,(31439/250000)⟩, ⟨areaIndex (0,5,8),true,(38043/200000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 37,[6, 11, 659],⟨areaIndex (0,3,5),true,(279507/500000)⟩⟩, .regular ⟨.polynomial 82,[691, 12, 655],⟨areaIndex (0,4,5),true,(75243/200000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 685, 671],⟨areaIndex (1,2,3),true,(366819/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 682, 17],⟨areaIndex (1,2,4),true,(453219/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[21, 58, 39],⟨areaIndex (1,2,8),true,(190097/500000)⟩⟩, .regular ⟨.polynomial 46,[674, 672, 5],⟨areaIndex (2,3,4),true,(181269/500000)⟩⟩,
   .regular ⟨.polynomial 83,[675, 19, 25],⟨areaIndex (2,3,5),true,(769221/1000000)⟩⟩, .regular ⟨.polynomial 47,[676, 19, 665],⟨areaIndex (2,3,6),true,(303951/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[667, 12, 18],⟨areaIndex (3,5,6),true,(440289/1000000)⟩⟩, .regular ⟨.polynomial 51,[668, 17, 658],⟨areaIndex (3,5,9),true,(214897/500000)⟩⟩,
   .regular ⟨.polynomial 52,[664, 662, 20],⟨areaIndex (4,5,6),true,(77939/250000)⟩⟩, .regular ⟨.polynomial 74,[51, 562, 661],⟨areaIndex (4,5,9),false,(527773/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(527773/1000000)⟩, ⟨areaIndex (4,5,6),true,(77939/250000)⟩, ⟨areaIndex (3,5,9),true,(214897/500000)⟩,
   ⟨areaIndex (3,5,6),true,(440289/1000000)⟩, ⟨areaIndex (2,3,6),true,(303951/1000000)⟩, ⟨areaIndex (2,3,5),true,(769221/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(181269/500000)⟩, ⟨areaIndex (1,2,8),true,(190097/500000)⟩, ⟨areaIndex (1,2,4),true,(453219/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(366819/1000000)⟩, ⟨areaIndex (0,4,5),true,(75243/200000)⟩, ⟨areaIndex (0,3,5),true,(279507/500000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 55,[6],⟨areaIndex (2,4,5),false,(318731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[659, 667, 24, 703, 710, 692, 18],⟨areaIndex (1,6,8),true,(22571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[660, 668, 25, 704, 30, 681, 27],⟨areaIndex (2,7,8),true,(37261/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[661, 669, 26, 705, 16, 15, 34],⟨areaIndex (3,7,8),true,(38641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[563, 20, 2, 700, 13, 11],⟨areaIndex (1,2,6),true,(129289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[649, 665, 24, 40, 693, 20],⟨areaIndex (4,7,9),true,(23199/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[649, 18, 685, 687, 15, 14],⟨areaIndex (1,2,7),true,(45207/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[650, 19, 686, 688, 12, 687],⟨areaIndex (2,5,7),true,(148567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[651, 20, 687, 689, 12, 34],⟨areaIndex (2,6,7),true,(1843/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[652, 21, 688, 690, 687, 12, 10],⟨areaIndex (5,6,7),true,(217819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[9, 676, 24, 629, 664, 663],⟨areaIndex (1,2,8),false,(282647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[651, 5, 687, 690, 54, 21, 51],⟨areaIndex (0,5,7),true,(218263/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(218263/500000)⟩, ⟨areaIndex (1,2,8),false,(282647/500000)⟩, ⟨areaIndex (5,6,7),true,(217819/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(1843/15625)⟩, ⟨areaIndex (2,5,7),true,(148567/500000)⟩, ⟨areaIndex (1,2,7),true,(45207/250000)⟩,
   ⟨areaIndex (4,7,9),true,(23199/200000)⟩, ⟨areaIndex (1,2,6),true,(129289/1000000)⟩, ⟨areaIndex (3,7,8),true,(38641/200000)⟩,
   ⟨areaIndex (2,7,8),true,(37261/250000)⟩, ⟨areaIndex (1,6,8),true,(22571/200000)⟩, ⟨areaIndex (2,4,5),false,(318731/500000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[577, 675, 8, 683, 23, 0],⟨areaIndex (0,5,8),true,(38063/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[578, 676, 9, 684, 17, 691, 4],⟨areaIndex (2,6,8),true,(138097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[579, 677, 10, 685, 17, 4],⟨areaIndex (5,6,8),true,(7863/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[15, 676, 30, 681, 672, 671],⟨areaIndex (0,8,9),false,(708079/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[34, 3, 687],⟨areaIndex (0,3,5),true,(279557/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 716, 679],⟨areaIndex (0,5,9),true,(311263/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 713, 699],⟨areaIndex (1,2,3),true,(91707/250000)⟩⟩, .regular ⟨.polynomial 77,[14, 710, 45],⟨areaIndex (1,2,4),true,(453239/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 18, 6],⟨areaIndex (1,2,8),true,(380241/1000000)⟩⟩, .regular ⟨.polynomial 78,[717, 19, 37],⟨areaIndex (1,3,8),true,(106847/250000)⟩⟩,
   .regular ⟨.polynomial 84,[703, 14, 53],⟨areaIndex (2,3,5),true,(384629/500000)⟩⟩, .regular ⟨.polynomial 63,[704, 14, 693],⟨areaIndex (2,3,6),true,(18997/62500)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(18997/62500)⟩, ⟨areaIndex (2,3,5),true,(384629/500000)⟩, ⟨areaIndex (1,3,8),true,(106847/250000)⟩,
   ⟨areaIndex (1,2,8),true,(380241/1000000)⟩, ⟨areaIndex (1,2,4),true,(453239/1000000)⟩, ⟨areaIndex (1,2,3),true,(91707/250000)⟩,
   ⟨areaIndex (0,5,9),true,(311263/500000)⟩, ⟨areaIndex (0,3,5),true,(279557/500000)⟩, ⟨areaIndex (0,8,9),false,(708079/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(7863/62500)⟩, ⟨areaIndex (2,6,8),true,(138097/1000000)⟩, ⟨areaIndex (0,5,8),true,(38063/200000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 88,[16, 700, 686],⟨areaIndex (2,5,9),true,(241567/500000)⟩⟩, .regular ⟨.polynomial 89,[22, 701, 685],⟨areaIndex (2,8,9),true,(83761/250000)⟩⟩,
   .regular ⟨.polynomial 64,[697, 42, 11],⟨areaIndex (3,5,6),true,(440341/1000000)⟩⟩, .regular ⟨.polynomial 79,[698, 23, 690],⟨areaIndex (3,5,7),true,(75841/200000)⟩⟩,
   .regular ⟨.polynomial 90,[694, 692, 13],⟨areaIndex (4,5,6),true,(4872/15625)⟩⟩, .regular ⟨.polynomial 6,[742, 713, 737, 727, 18],⟨areaIndex (0,1,9),true,(134059/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 28, 9, 726, 589],⟨areaIndex (1,2,6),true,(64649/500000)⟩⟩, .regular ⟨.polynomial 85,[12, 710, 11, 712, 674],⟨areaIndex (1,2,7),true,(90417/500000)⟩⟩,
   .regular ⟨.polynomial 11,[38, 710, 8, 712, 612],⟨areaIndex (2,4,6),true,(57739/250000)⟩⟩, .regular ⟨.polynomial 12,[10, 712, 714, 713, 676],⟨areaIndex (2,5,7),true,(148571/500000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 697, 22, 705, 599],⟨areaIndex (0,5,8),true,(95167/500000)⟩⟩, .regular ⟨.polynomial 91,[713, 700, 10, 6, 34],⟨areaIndex (5,6,9),true,(58399/200000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(58399/200000)⟩, ⟨areaIndex (0,5,8),true,(95167/500000)⟩, ⟨areaIndex (2,5,7),true,(148571/500000)⟩,
   ⟨areaIndex (2,4,6),true,(57739/250000)⟩, ⟨areaIndex (1,2,7),true,(90417/500000)⟩, ⟨areaIndex (1,2,6),true,(64649/500000)⟩,
   ⟨areaIndex (0,1,9),true,(134059/1000000)⟩, ⟨areaIndex (4,5,6),true,(4872/15625)⟩, ⟨areaIndex (3,5,7),true,(75841/200000)⟩,
   ⟨areaIndex (3,5,6),true,(440341/1000000)⟩, ⟨areaIndex (2,8,9),true,(83761/250000)⟩, ⟨areaIndex (2,5,9),true,(241567/500000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 67,[9, 699, 707, 26, 601],⟨areaIndex (5,6,8),true,(62909/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 698, 721, 708, 615],⟨areaIndex (3,8,9),true,(60959/250000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 698, 737, 722, 22],⟨areaIndex (1,7,9),true,(54379/500000)⟩⟩, .regular ⟨.polynomial 24,[727, 699, 0, 54, 683],⟨areaIndex (4,7,9),true,(28999/250000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 38, 711, 9, 54, 736, 681],⟨areaIndex (1,5,6),true,(214087/1000000)⟩⟩, .regular ⟨.polynomial 92,[606, 681, 703, 47, 43, 720, 721],⟨areaIndex (3,7,9),false,(45477/200000)⟩⟩,
   .regular ⟨.polynomial 29,[738, 56, 40, 19, 20, 720, 695],⟨areaIndex (3,6,8),true,(55407/250000)⟩⟩, .regular ⟨.polynomial 34,[49, 705, 722, 45, 724, 708, 682],⟨areaIndex (3,4,7),true,(88277/500000)⟩⟩,
   .regular ⟨.polynomial 82,[746, 9, 710],⟨areaIndex (0,4,5),true,(188167/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 740, 726],⟨areaIndex (1,2,3),true,(183417/500000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 737, 13],⟨areaIndex (1,2,4),true,(226627/500000)⟩⟩, .regular ⟨.polynomial 87,[16, 45, 33],⟨areaIndex (1,2,8),true,(1521/4000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1521/4000)⟩, ⟨areaIndex (1,2,4),true,(226627/500000)⟩, ⟨areaIndex (1,2,3),true,(183417/500000)⟩,
   ⟨areaIndex (0,4,5),true,(188167/500000)⟩, ⟨areaIndex (3,4,7),true,(88277/500000)⟩, ⟨areaIndex (3,6,8),true,(55407/250000)⟩,
   ⟨areaIndex (3,7,9),false,(45477/200000)⟩, ⟨areaIndex (1,5,6),true,(214087/1000000)⟩, ⟨areaIndex (4,7,9),true,(28999/250000)⟩,
   ⟨areaIndex (1,7,9),true,(54379/500000)⟩, ⟨areaIndex (3,8,9),true,(60959/250000)⟩, ⟨areaIndex (5,6,8),true,(62909/500000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 43,[607, 732, 10],⟨areaIndex (1,3,9),true,(68833/200000)⟩⟩, .regular ⟨.polynomial 46,[730, 728, 5],⟨areaIndex (2,3,4),true,(181277/500000)⟩⟩,
   .regular ⟨.polynomial 83,[731, 16, 22],⟨areaIndex (2,3,5),true,(769347/1000000)⟩⟩, .regular ⟨.polynomial 73,[730, 727, 11],⟨areaIndex (2,4,9),true,(75499/250000)⟩⟩,
   .regular ⟨.polynomial 93,[18, 728, 714],⟨areaIndex (2,5,9),true,(241571/500000)⟩⟩, .regular ⟨.polynomial 94,[618, 11, 715],⟨areaIndex (3,5,9),false,(620869/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[720, 718, 17],⟨areaIndex (4,5,6),true,(155909/500000)⟩⟩, .regular ⟨.polynomial 54,[4],⟨areaIndex (3,4,5),false,(230653/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6],⟨areaIndex (2,4,5),false,(318723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[715, 723, 22, 759, 766, 748, 16],⟨areaIndex (1,6,8),true,(112869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[711, 736, 17, 27, 746, 6, 723],⟨areaIndex (4,6,9),true,(372633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,2, false⟩,[618, 16, 1, 755, 13, 11],⟨areaIndex (1,2,6),true,(129309/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(129309/1000000)⟩, ⟨areaIndex (4,6,9),true,(372633/1000000)⟩, ⟨areaIndex (1,6,8),true,(112869/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(318723/500000)⟩, ⟨areaIndex (3,4,5),false,(230653/1000000)⟩, ⟨areaIndex (4,5,6),true,(155909/500000)⟩,
   ⟨areaIndex (3,5,9),false,(620869/1000000)⟩, ⟨areaIndex (2,5,9),true,(241571/500000)⟩, ⟨areaIndex (2,4,9),true,(75499/250000)⟩,
   ⟨areaIndex (2,3,5),true,(769347/1000000)⟩, ⟨areaIndex (2,3,4),true,(181277/500000)⟩, ⟨areaIndex (1,3,9),true,(68833/200000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[619, 17, 2, 756, 11, 744],⟨areaIndex (1,6,9),true,(174149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[708, 2, 0, 752, 771, 16, 43],⟨areaIndex (0,5,6),true,(53097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[705, 18, 741, 743, 16, 15],⟨areaIndex (1,2,7),true,(180839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[706, 19, 742, 744, 6, 7],⟨areaIndex (4,5,7),false,(407179/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(407179/1000000)⟩, ⟨areaIndex (1,2,7),true,(180839/1000000)⟩, ⟨areaIndex (0,5,6),true,(53097/250000)⟩,
   ⟨areaIndex (1,6,9),true,(174149/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(53097/250000)⟩, ⟨areaIndex (1,2,3),true,(183417/500000)⟩, ⟨areaIndex (1,2,4),true,(226627/500000)⟩,
   ⟨areaIndex (1,2,6),true,(129309/1000000)⟩, ⟨areaIndex (1,2,7),true,(180839/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(214087/1000000)⟩, ⟨areaIndex (1,6,8),true,(112869/1000000)⟩, ⟨areaIndex (1,6,9),true,(174149/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(318723/500000)⟩,
   ⟨areaIndex (2,4,6),true,(57739/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(75499/250000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(241571/500000)⟩, ⟨areaIndex (2,8,9),true,(83761/250000)⟩,
   ⟨areaIndex (3,5,7),false,(121621/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),false,(620869/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(155909/500000)⟩, ⟨areaIndex (4,5,7),false,(407179/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(58399/200000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hsub : exported.all (state58.contains) = true := by decide +kernel
  intro e he
  exact hb59 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlmStage0
