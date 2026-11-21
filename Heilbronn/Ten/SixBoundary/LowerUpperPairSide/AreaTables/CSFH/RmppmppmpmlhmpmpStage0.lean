module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((308913/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((308913/500000),(881577/1000000)), ((88899/125000),(1)), ((2529/20000),(597551/1000000)), ((14411/100000),(341761/500000)), ((63049/125000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(571709/1000000)), ((38947/62500),(437703/500000)), ((770867/1000000),(1)), ((119863/1000000),(137127/250000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (0,6,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(1043053247349/2000000000000)⟩, ⟨areaIndex (4,5,8),false,(20763783081/62500000000)⟩, ⟨areaIndex (3,8,9),false,(1039445106843/2000000000000)⟩,
   ⟨areaIndex (3,5,9),false,(808446369/1000000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(755543/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(503182244133/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,8),false,(146823979293/400000000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(144937808613/250000000000)⟩, ⟨areaIndex (0,2,9),false,(528454130757/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(367298043589/500000000000)⟩,
   ⟨areaIndex (0,2,7),false,(101547147909/200000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(116820352777/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(2938727721/15625000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(9023921541/80000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(105062191387/250000000000)⟩, ⟨areaIndex (0,1,8),true,(187832495553/2000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(167080558053/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (1043053247349/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (20763783081/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (1039445106843/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (808446369/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1083693/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1509655531387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (755543/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (503182244133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) true false
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (146823979293/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (144937808613/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (528454130757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (367298043589/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (101547147909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844492432641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (116820352777/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (2938727721/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (9023921541/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (105062191387/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (187832495553/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (167080558053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 3 4 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 4 6

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 0 3 6 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 0 4 6 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 0 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 7 0 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 8 9 0 1 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,6)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,6,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,6,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,6,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-21609/15625),[(0,3,4)]), ((21609/15625),[(1,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (2,3,4) true true
          [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((43/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (43/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(0,6,7)]), ((1),[(2,6,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,8) 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,4,7) 6

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,7,8) 6

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,5) 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 1 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 7 0 3 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,3,4)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,2,6,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,3,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (4,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,2,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (3,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 3 2 4 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 7 0 2 3 4

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 6 8 0 3 4 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,5,6,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,2,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,2,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 67, 32],⟨areaIndex (0,4,5),true,(298799/1000000)⟩⟩, .regular ⟨.polynomial 1,[86, 62, 80, 77, 21],⟨areaIndex (0,1,9),true,(399/4000)⟩⟩,
   .regular ⟨.polynomial 2,[80, 73, 79, 75, 20],⟨areaIndex (0,2,6),true,(8937/50000)⟩⟩, .regular ⟨.polynomial 3,[80, 64, 22, 17, 16],⟨areaIndex (0,2,8),true,(326837/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[78, 75, 77, 3, 22],⟨areaIndex (0,5,6),true,(79629/500000)⟩⟩, .regular ⟨.polynomial 5,[82, 47, 1, 52, 9],⟨areaIndex (0,2,7),true,(175211/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 48, 53, 51, 10],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 7,[58, 34, 51, 42, 10],⟨areaIndex (2,5,8),true,(111929/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[78, 50, 71, 55, 29],⟨areaIndex (4,7,8),true,(51103/500000)⟩⟩, .regular ⟨.polynomial 9,[81, 36, 70, 44, 11],⟨areaIndex (0,5,8),true,(17411/100000)⟩⟩,
   .regular ⟨.polynomial 9,[82, 37, 71, 45, 22],⟨areaIndex (3,8,9),true,(179833/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 13, 83, 38, 72],⟨areaIndex (3,5,8),false,(84859/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(84859/250000)⟩, ⟨areaIndex (3,8,9),true,(179833/1000000)⟩, ⟨areaIndex (0,5,8),true,(17411/100000)⟩,
   ⟨areaIndex (4,7,8),true,(51103/500000)⟩, ⟨areaIndex (2,5,8),true,(111929/1000000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(175211/1000000)⟩, ⟨areaIndex (0,5,6),true,(79629/500000)⟩, ⟨areaIndex (0,2,8),true,(326837/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(8937/50000)⟩, ⟨areaIndex (0,1,9),true,(399/4000)⟩, ⟨areaIndex (0,4,5),true,(298799/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[87, 65, 48, 92, 80, 69, 28],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 11,[97, 60, 70, 90, 93, 65, 21],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩,
   .regular ⟨.polynomial 12,[89, 60, 85, 65, 87, 62, 36],⟨areaIndex (3,4,6),true,(39961/200000)⟩⟩, .regular ⟨.polynomial 13,[88, 7, 79, 66, 87, 61, 37],⟨areaIndex (3,6,8),true,(130039/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[87, 9, 81, 64, 86, 62, 38],⟨areaIndex (4,6,7),true,(132813/1000000)⟩⟩, .regular ⟨.polynomial 15,[86, 51, 78, 56, 85, 52, 34],⟨areaIndex (4,8,9),true,(11009/62500)⟩⟩,
   .regular ⟨.polynomial 16,[87, 51, 0, 4, 79, 56, 31],⟨areaIndex (3,7,8),true,(21351/200000)⟩⟩, .regular ⟨.polynomial 17,[101, 1, 73, 88, 17, 51, 30],⟨areaIndex (1,4,8),true,(25621/250000)⟩⟩,
   .regular ⟨.polynomial 18,[104, 46, 77, 81, 100, 9, 26],⟨areaIndex (0,3,7),true,(128761/1000000)⟩⟩, .regular ⟨.polynomial 19,[94, 92, 6],⟨areaIndex (0,3,4),true,(77161/200000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 86, 6],⟨areaIndex (0,3,8),true,(316039/1000000)⟩⟩, .regular ⟨.polynomial 21,[92, 13, 55],⟨areaIndex (0,4,5),true,(36011/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(36011/100000)⟩, ⟨areaIndex (0,3,8),true,(316039/1000000)⟩, ⟨areaIndex (0,3,4),true,(77161/200000)⟩,
   ⟨areaIndex (0,3,7),true,(128761/1000000)⟩, ⟨areaIndex (1,4,8),true,(25621/250000)⟩, ⟨areaIndex (3,7,8),true,(21351/200000)⟩,
   ⟨areaIndex (4,8,9),true,(11009/62500)⟩, ⟨areaIndex (4,6,7),true,(132813/1000000)⟩, ⟨areaIndex (3,6,8),true,(130039/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(39961/200000)⟩, ⟨areaIndex (0,3,7),true,(58953/500000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[95, 89, 7],⟨areaIndex (0,4,7),true,(318813/1000000)⟩⟩, .regular ⟨.polynomial 23,[84, 12, 72],⟨areaIndex (1,2,4),true,(311947/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[73, 69, 9],⟨areaIndex (2,4,6),true,(318813/1000000)⟩⟩, .regular ⟨.polynomial 25,[74, 69, 18],⟨areaIndex (2,4,8),true,(144103/500000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 9, 57],⟨areaIndex (3,5,7),true,(58551/200000)⟩⟩, .regular ⟨.polynomial 27,[64, 18, 56],⟨areaIndex (3,5,9),true,(365833/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [70, 34] ⟨areaIndex (2,4,9),true,(131223/1000000)⟩, .regular ⟨.polynomial 29,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[80],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[57, 83, 12, 27, 102, 5, 70],⟨areaIndex (4,7,8),true,(122763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[57, 81, 9, 28, 57],⟨areaIndex (0,2,7),false,(117441/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[58, 82, 10, 29, 11, 83],⟨areaIndex (4,5,7),true,(144483/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(144483/500000)⟩, ⟨areaIndex (0,2,7),false,(117441/250000)⟩, ⟨areaIndex (4,7,8),true,(122763/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(131223/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(365833/1000000)⟩, ⟨areaIndex (3,5,7),true,(58551/200000)⟩, ⟨areaIndex (2,4,8),true,(144103/500000)⟩,
   ⟨areaIndex (2,4,6),true,(318813/1000000)⟩, ⟨areaIndex (1,2,4),true,(311947/1000000)⟩, ⟨areaIndex (0,4,7),true,(318813/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[59, 83, 11, 30, 104, 5],⟨areaIndex (4,7,9),true,(120667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[59, 83, 32, 34, 100, 79, 66],⟨areaIndex (6,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[56, 23, 109, 111, 112, 14],⟨areaIndex (0,5,6),true,(169093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[57, 24, 110, 112, 124, 99, 13],⟨areaIndex (1,2,6),true,(157959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[57, 75, 30, 17, 57],⟨areaIndex (0,5,8),false,(235549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[58, 76, 31, 18, 119, 92],⟨areaIndex (2,3,8),true,(146803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[55, 5, 104, 17, 127, 16, 100],⟨areaIndex (1,2,7),true,(23227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[53, 69, 105, 106, 21, 80, 79],⟨areaIndex (3,4,7),true,(129041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[53, 94, 101, 1, 125, 41, 117],⟨areaIndex (0,6,7),true,(104489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[52, 77, 100, 25, 102, 1, 16],⟨areaIndex (3,7,8),true,(12391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 81, 38, 4, 131, 130, 128],⟨areaIndex (0,1,8),true,(1604/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[52, 11, 40, 94, 96, 83, 17],⟨areaIndex (3,7,9),true,(121781/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(121781/1000000)⟩, ⟨areaIndex (0,1,8),true,(1604/15625)⟩, ⟨areaIndex (3,7,8),true,(12391/100000)⟩,
   ⟨areaIndex (0,6,7),true,(104489/1000000)⟩, ⟨areaIndex (3,4,7),true,(129041/1000000)⟩, ⟨areaIndex (1,2,7),true,(23227/200000)⟩,
   ⟨areaIndex (2,3,8),true,(146803/500000)⟩, ⟨areaIndex (0,5,8),false,(235549/500000)⟩, ⟨areaIndex (1,2,6),true,(157959/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(169093/1000000)⟩, ⟨areaIndex (6,7,8),true,(115293/1000000)⟩, ⟨areaIndex (4,7,9),true,(120667/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[53, 80, 40, 20, 97, 84, 18],⟨areaIndex (3,8,9),true,(91097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[53, 15, 91, 96, 134, 132, 2],⟨areaIndex (0,1,7),true,(26843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[54, 16, 92, 97, 98, 42],⟨areaIndex (2,5,7),true,(5533/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[55, 17, 93, 98, 19, 90, 39],⟨areaIndex (3,5,7),false,(637951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[56, 18, 94, 99, 57, 53],⟨areaIndex (4,5,7),false,(635979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 82, 7, 88, 137, 135, 3],⟨areaIndex (0,1,8),true,(53251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 83, 20, 86, 102, 3],⟨areaIndex (2,5,8),true,(121711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 84, 21, 87, 28, 101, 98],⟨areaIndex (2,6,8),true,(6301/50000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (21609/15625)⟩ [34, 81] ⟨areaIndex (1,3,4),true,(222859/1000000)⟩, .regular ⟨.polynomial 32,[12, 100],⟨areaIndex (0,2,4),true,(704339/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[55, 122, 2],⟨areaIndex (0,2,8),true,(1243/3125)⟩⟩, .regular ⟨.polynomial 34,[38, 121, 11],⟨areaIndex (0,3,9),true,(171771/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(171771/500000)⟩, ⟨areaIndex (0,2,8),true,(1243/3125)⟩, ⟨areaIndex (0,2,4),true,(704339/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(222859/1000000)⟩, ⟨areaIndex (2,6,8),true,(6301/50000)⟩, ⟨areaIndex (2,5,8),true,(121711/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(53251/500000)⟩, ⟨areaIndex (4,5,7),false,(635979/1000000)⟩, ⟨areaIndex (3,5,7),false,(637951/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(5533/40000)⟩, ⟨areaIndex (0,1,7),true,(26843/250000)⟩, ⟨areaIndex (3,8,9),true,(91097/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[131, 15, 43],⟨areaIndex (0,4,7),true,(165151/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 125, 23],⟨areaIndex (0,7,8),true,(156391/500000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 118, 108],⟨areaIndex (1,2,5),true,(343959/1000000)⟩⟩, .regular ⟨.polynomial 38,[98, 14, 90],⟨areaIndex (3,5,9),true,(184097/500000)⟩⟩,
   .regular ⟨.polynomial 2,[142, 135, 6, 137, 82],⟨areaIndex (0,2,6),true,(180399/1000000)⟩⟩, .regular ⟨.polynomial 39,[43, 126, 5, 134, 78],⟨areaIndex (0,3,8),true,(10641/31250)⟩⟩,
   .regular ⟨.polynomial 5,[8, 108, 7, 113, 70],⟨areaIndex (0,2,7),true,(189159/1000000)⟩⟩, .regular ⟨.polynomial 6,[115, 109, 114, 12, 71],⟨areaIndex (2,5,7),true,(35001/250000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 104, 46, 37, 81],⟨areaIndex (2,3,4),true,(26389/200000)⟩⟩, .regular ⟨.polynomial 41,[117, 98, 1, 101, 16],⟨areaIndex (2,5,8),true,(121957/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 112, 8, 117, 35],⟨areaIndex (4,7,8),true,(7957/62500)⟩⟩, .regular ⟨.polynomial 9,[5, 98, 132, 106, 73],⟨areaIndex (0,5,8),true,(185117/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(185117/1000000)⟩, ⟨areaIndex (4,7,8),true,(7957/62500)⟩, ⟨areaIndex (2,5,8),true,(121957/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(26389/200000)⟩, ⟨areaIndex (2,5,7),true,(35001/250000)⟩, ⟨areaIndex (0,2,7),true,(189159/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(10641/31250)⟩, ⟨areaIndex (0,2,6),true,(180399/1000000)⟩, ⟨areaIndex (3,5,9),true,(184097/500000)⟩,
   ⟨areaIndex (1,2,5),true,(343959/1000000)⟩, ⟨areaIndex (0,7,8),true,(156391/500000)⟩, ⟨areaIndex (0,4,7),true,(165151/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[6, 99, 133, 107, 31],⟨areaIndex (3,8,9),true,(3191/15625)⟩⟩, .regular ⟨.polynomial 9,[32, 75, 7, 100, 134],⟨areaIndex (3,5,8),false,(153583/500000)⟩⟩,
   .regular ⟨.polynomial 12,[52, 120, 145, 125, 147, 122, 96],⟨areaIndex (3,4,6),true,(212607/1000000)⟩⟩, .regular ⟨.polynomial 14,[146, 7, 30, 123, 14, 121, 97],⟨areaIndex (4,6,7),true,(149829/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 8, 32, 13, 133, 124, 44],⟨areaIndex (1,4,7),true,(2414/15625)⟩⟩, .regular ⟨.polynomial 43,[55, 118, 113, 10, 17, 124, 90],⟨areaIndex (2,3,7),true,(48527/500000)⟩⟩,
   .regular ⟨.polynomial 15,[147, 14, 139, 117, 146, 113, 95],⟨areaIndex (4,8,9),true,(5799/31250)⟩⟩, .regular ⟨.polynomial 16,[148, 31, 0, 58, 140, 35, 92],⟨areaIndex (3,7,8),true,(70883/500000)⟩⟩,
   .regular ⟨.polynomial 18,[164, 106, 137, 141, 30, 7, 86],⟨areaIndex (0,3,7),true,(27131/200000)⟩⟩, .regular ⟨.polynomial 44,[104, 59, 48],⟨areaIndex (0,2,3),false,(200443/250000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 1, 4],⟨areaIndex (0,2,3),true,(105467/250000)⟩⟩, .regular ⟨.polynomial 46,[18, 147, 27],⟨areaIndex (0,2,8),true,(399419/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(399419/1000000)⟩, ⟨areaIndex (0,2,3),true,(105467/250000)⟩, ⟨areaIndex (0,2,3),false,(200443/250000)⟩,
   ⟨areaIndex (0,3,7),true,(27131/200000)⟩, ⟨areaIndex (3,7,8),true,(70883/500000)⟩, ⟨areaIndex (4,8,9),true,(5799/31250)⟩,
   ⟨areaIndex (2,3,7),true,(48527/500000)⟩, ⟨areaIndex (1,4,7),true,(2414/15625)⟩, ⟨areaIndex (4,6,7),true,(149829/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(212607/1000000)⟩, ⟨areaIndex (3,5,8),false,(153583/500000)⟩, ⟨areaIndex (3,8,9),true,(3191/15625)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[157, 155, 9],⟨areaIndex (0,3,4),true,(398607/1000000)⟩⟩, .regular ⟨.polynomial 47,[102, 19, 120],⟨areaIndex (0,5,8),false,(3573/8000)⟩⟩,
   .regular ⟨.polynomial 21,[155, 14, 118],⟨areaIndex (0,4,5),true,(371117/1000000)⟩⟩, .regular ⟨.polynomial 22,[158, 42, 11],⟨areaIndex (0,4,7),true,(173659/500000)⟩⟩,
   .regular ⟨.polynomial 23,[45, 11, 135],⟨areaIndex (1,2,4),true,(363631/1000000)⟩⟩, .regular ⟨.polynomial 24,[136, 132, 13],⟨areaIndex (2,4,6),true,(335829/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 132, 19],⟨areaIndex (2,4,8),true,(9791/31250)⟩⟩, .regular ⟨.polynomial 26,[126, 11, 120],⟨areaIndex (3,5,7),true,(163883/500000)⟩⟩,
   .regular ⟨.polynomial 27,[127, 19, 119],⟨areaIndex (3,5,9),true,(24389/62500)⟩⟩, .regular ⟨.polynomial 48,[125, 22, 122],⟨areaIndex (4,5,7),true,(9791/31250)⟩⟩,
   .regular ⟨.polynomial 30,[25],⟨areaIndex (2,4,5),false,(173611/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,8, false⟩,[118, 142, 7, 28, 164, 4],⟨areaIndex (4,7,8),true,(133247/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(133247/1000000)⟩, ⟨areaIndex (2,4,5),false,(173611/200000)⟩, ⟨areaIndex (4,5,7),true,(9791/31250)⟩,
   ⟨areaIndex (3,5,9),true,(24389/62500)⟩, ⟨areaIndex (3,5,7),true,(163883/500000)⟩, ⟨areaIndex (2,4,8),true,(9791/31250)⟩,
   ⟨areaIndex (2,4,6),true,(335829/1000000)⟩, ⟨areaIndex (1,2,4),true,(363631/1000000)⟩, ⟨areaIndex (0,4,7),true,(173659/500000)⟩,
   ⟨areaIndex (0,4,5),true,(371117/1000000)⟩, ⟨areaIndex (0,5,8),false,(3573/8000)⟩, ⟨areaIndex (0,3,4),true,(398607/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[119, 143, 8, 29, 164, 65],⟨areaIndex (4,7,9),true,(12491/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[119, 143, 58, 32, 35, 139, 126],⟨areaIndex (6,7,8),true,(59671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[116, 23, 169, 171, 15, 40],⟨areaIndex (0,2,6),true,(90329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[117, 24, 170, 172, 173, 12],⟨areaIndex (0,5,6),true,(170859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 132, 28, 169, 19, 56, 8],⟨areaIndex (3,7,8),true,(38413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[114, 4, 163, 13, 186, 12, 159],⟨areaIndex (1,2,7),true,(30399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[112, 128, 164, 40, 17, 139, 138],⟨areaIndex (3,4,7),true,(130617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[112, 25, 160, 1, 184, 4, 176],⟨areaIndex (0,6,7),true,(52373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 10, 36, 151, 153, 140, 11],⟨areaIndex (3,7,9),true,(124843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[109, 9, 147, 152, 190, 188, 51],⟨areaIndex (0,1,7),true,(1688/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[110, 10, 148, 153, 48, 22],⟨areaIndex (0,2,7),true,(189443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[111, 11, 149, 154, 155, 37],⟨areaIndex (2,5,7),true,(140047/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(140047/1000000)⟩, ⟨areaIndex (0,2,7),true,(189443/1000000)⟩, ⟨areaIndex (0,1,7),true,(1688/15625)⟩,
   ⟨areaIndex (3,7,9),true,(124843/1000000)⟩, ⟨areaIndex (0,6,7),true,(52373/500000)⟩, ⟨areaIndex (3,4,7),true,(130617/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30399/250000)⟩, ⟨areaIndex (3,7,8),true,(38413/250000)⟩, ⟨areaIndex (0,5,6),true,(170859/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(90329/500000)⟩, ⟨areaIndex (6,7,8),true,(59671/500000)⟩, ⟨areaIndex (4,7,9),true,(12491/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[112, 12, 150, 155, 76, 147, 34],⟨areaIndex (3,5,7),false,(158103/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[113, 13, 151, 156, 14, 110],⟨areaIndex (4,5,7),false,(313549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 139, 9, 145, 194, 192, 4],⟨areaIndex (0,1,8),true,(106717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 140, 15, 143, 159, 3],⟨areaIndex (2,5,8),true,(12369/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 141, 16, 144, 22, 158, 155],⟨areaIndex (2,6,8),true,(32253/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 156],⟨areaIndex (0,2,4),true,(176149/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 33, 36],⟨areaIndex (0,2,3),true,(52769/125000)⟩⟩, .regular ⟨.polynomial 33,[16, 179, 2],⟨areaIndex (0,2,8),true,(40267/100000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 178, 11],⟨areaIndex (0,3,9),true,(176749/500000)⟩⟩, .regular ⟨.polynomial 35,[188, 13, 41],⟨areaIndex (0,4,7),true,(13903/40000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 182, 20],⟨areaIndex (0,7,8),true,(9909/31250)⟩⟩, .regular ⟨.polynomial 50,[166, 161, 23],⟨areaIndex (2,4,8),true,(319247/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(319247/1000000)⟩, ⟨areaIndex (0,7,8),true,(9909/31250)⟩, ⟨areaIndex (0,4,7),true,(13903/40000)⟩,
   ⟨areaIndex (0,3,9),true,(176749/500000)⟩, ⟨areaIndex (0,2,8),true,(40267/100000)⟩, ⟨areaIndex (0,2,3),true,(52769/125000)⟩,
   ⟨areaIndex (0,2,4),true,(176149/250000)⟩, ⟨areaIndex (2,6,8),true,(32253/250000)⟩, ⟨areaIndex (2,5,8),true,(12369/100000)⟩,
   ⟨areaIndex (0,1,8),true,(106717/1000000)⟩, ⟨areaIndex (4,5,7),false,(313549/500000)⟩, ⟨areaIndex (3,5,7),false,(158103/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[155, 19, 149],⟨areaIndex (3,5,7),true,(84913/250000)⟩⟩, .regular ⟨.polynomial 2,[6, 192, 7, 194, 139],⟨areaIndex (0,2,6),true,(36149/200000)⟩⟩,
   .regular ⟨.polynomial 39,[37, 183, 5, 191, 135],⟨areaIndex (0,3,8),true,(351659/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 165, 7, 170, 127],⟨areaIndex (0,2,7),true,(38009/200000)⟩⟩,
   .regular ⟨.polynomial 6,[172, 166, 171, 12, 128],⟨areaIndex (2,5,7),true,(17543/125000)⟩⟩, .regular ⟨.polynomial 40,[11, 161, 40, 94, 138],⟨areaIndex (2,3,4),true,(133881/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[174, 155, 1, 158, 16],⟨areaIndex (2,5,8),true,(24747/200000)⟩⟩, .regular ⟨.polynomial 9,[4, 154, 188, 162, 129],⟨areaIndex (0,5,8),true,(187111/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 155, 189, 163, 42],⟨areaIndex (3,8,9),true,(43547/200000)⟩⟩, .regular ⟨.polynomial 9,[43, 131, 6, 156, 190],⟨areaIndex (3,5,8),false,(57469/200000)⟩⟩,
   .regular ⟨.polynomial 52,[44, 130, 199, 157, 191],⟨areaIndex (4,5,8),false,(323167/1000000)⟩⟩, .regular ⟨.polynomial 53,[178, 8, 173, 46, 11, 50, 49],⟨areaIndex (4,7,8),true,(1763/12500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1763/12500)⟩, ⟨areaIndex (4,5,8),false,(323167/1000000)⟩, ⟨areaIndex (3,5,8),false,(57469/200000)⟩,
   ⟨areaIndex (3,8,9),true,(43547/200000)⟩, ⟨areaIndex (0,5,8),true,(187111/1000000)⟩, ⟨areaIndex (2,5,8),true,(24747/200000)⟩,
   ⟨areaIndex (2,3,4),true,(133881/1000000)⟩, ⟨areaIndex (2,5,7),true,(17543/125000)⟩, ⟨areaIndex (0,2,7),true,(38009/200000)⟩,
   ⟨areaIndex (0,3,8),true,(351659/1000000)⟩, ⟨areaIndex (0,2,6),true,(36149/200000)⟩, ⟨areaIndex (3,5,7),true,(84913/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 54,[6, 26, 47, 30, 18, 189, 50],⟨areaIndex (1,4,7),true,(160219/1000000)⟩⟩, .regular ⟨.polynomial 12,[48, 179, 204, 184, 206, 181, 155],⟨areaIndex (3,4,6),true,(214141/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[205, 9, 30, 182, 16, 180, 156],⟨areaIndex (4,6,7),true,(15217/100000)⟩⟩, .regular ⟨.polynomial 43,[50, 176, 171, 11, 18, 182, 148],⟨areaIndex (2,3,7),true,(3111/31250)⟩⟩,
   .regular ⟨.polynomial 18,[220, 162, 193, 197, 30, 7, 142],⟨areaIndex (0,3,7),true,(137767/1000000)⟩⟩, .regular ⟨.polynomial 44,[160, 52, 104],⟨areaIndex (0,2,3),false,(78897/100000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 1, 2],⟨areaIndex (0,2,3),true,(106841/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 203, 26],⟨areaIndex (0,2,8),true,(402757/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[213, 211, 6],⟨areaIndex (0,3,4),true,(400141/1000000)⟩⟩, .regular ⟨.polynomial 47,[158, 18, 176],⟨areaIndex (0,5,8),false,(217739/500000)⟩⟩,
   .regular ⟨.polynomial 22,[213, 38, 7],⟨areaIndex (0,4,7),true,(87479/250000)⟩⟩, .regular ⟨.polynomial 23,[41, 10, 190],⟨areaIndex (1,2,4),true,(74963/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(74963/200000)⟩, ⟨areaIndex (0,4,7),true,(87479/250000)⟩, ⟨areaIndex (0,5,8),false,(217739/500000)⟩,
   ⟨areaIndex (0,3,4),true,(400141/1000000)⟩, ⟨areaIndex (0,2,8),true,(402757/1000000)⟩, ⟨areaIndex (0,2,3),true,(106841/250000)⟩,
   ⟨areaIndex (0,2,3),false,(78897/100000)⟩, ⟨areaIndex (0,3,7),true,(137767/1000000)⟩, ⟨areaIndex (2,3,7),true,(3111/31250)⟩,
   ⟨areaIndex (4,6,7),true,(15217/100000)⟩, ⟨areaIndex (3,4,6),true,(214141/1000000)⟩, ⟨areaIndex (1,4,7),true,(160219/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[191, 187, 9],⟨areaIndex (2,4,6),true,(33817/100000)⟩⟩, .regular ⟨.polynomial 25,[192, 187, 13],⟨areaIndex (2,4,8),true,(1022/3125)⟩⟩,
   .regular ⟨.polynomial 27,[181, 17, 173],⟨areaIndex (3,5,9),true,(80747/200000)⟩⟩, .regular ⟨.polynomial 48,[179, 15, 176],⟨areaIndex (4,5,7),true,(1022/3125)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (2,4,5),false,(866119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[172, 196, 6, 25, 217, 118],⟨areaIndex (4,7,9),true,(125297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[172, 196, 50, 28, 31, 192, 179],⟨areaIndex (6,7,8),true,(119859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[169, 17, 222, 224, 12, 37],⟨areaIndex (0,2,6),true,(181581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[167, 184, 24, 221, 15, 49, 31],⟨areaIndex (3,7,8),true,(9783/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[166, 3, 215, 10, 238, 9, 211],⟨areaIndex (1,2,7),true,(61389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[164, 180, 216, 35, 13, 191, 190],⟨areaIndex (3,4,7),true,(65403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[164, 19, 212, 1, 236, 3, 228],⟨areaIndex (0,6,7),true,(10487/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(10487/100000)⟩, ⟨areaIndex (3,4,7),true,(65403/500000)⟩, ⟨areaIndex (1,2,7),true,(61389/500000)⟩,
   ⟨areaIndex (3,7,8),true,(9783/62500)⟩, ⟨areaIndex (0,2,6),true,(181581/1000000)⟩, ⟨areaIndex (6,7,8),true,(119859/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(125297/1000000)⟩, ⟨areaIndex (2,4,5),false,(866119/1000000)⟩, ⟨areaIndex (4,5,7),true,(1022/3125)⟩,
   ⟨areaIndex (3,5,9),true,(80747/200000)⟩, ⟨areaIndex (2,4,8),true,(1022/3125)⟩, ⟨areaIndex (2,4,6),true,(33817/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 8, 31, 203, 205, 192, 9],⟨areaIndex (3,7,9),true,(25273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[161, 25, 199, 204, 242, 240, 46],⟨areaIndex (0,1,7),true,(108069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[162, 26, 200, 205, 44, 18],⟨areaIndex (0,2,7),true,(9503/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[163, 27, 201, 206, 207, 32],⟨areaIndex (2,5,7),true,(2193/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[164, 28, 202, 207, 128, 199, 30],⟨areaIndex (3,5,7),false,(62901/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[165, 29, 203, 208, 12, 30],⟨areaIndex (4,5,7),false,(624273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 191, 9, 197, 246, 244, 4],⟨areaIndex (0,1,8),true,(106797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 192, 31, 195, 211, 3],⟨areaIndex (2,5,8),true,(15537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 193, 32, 196, 19, 210, 207],⟨areaIndex (2,6,8),true,(129523/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 208],⟨areaIndex (0,2,4),true,(8809/12500)⟩⟩,
   .regular ⟨.polynomial 49,[7, 29, 30],⟨areaIndex (0,2,3),true,(427379/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 231, 2],⟨areaIndex (0,2,8),true,(50513/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(50513/125000)⟩, ⟨areaIndex (0,2,3),true,(427379/1000000)⟩, ⟨areaIndex (0,2,4),true,(8809/12500)⟩,
   ⟨areaIndex (2,6,8),true,(129523/1000000)⟩, ⟨areaIndex (2,5,8),true,(15537/125000)⟩, ⟨areaIndex (0,1,8),true,(106797/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(624273/1000000)⟩, ⟨areaIndex (3,5,7),false,(62901/100000)⟩, ⟨areaIndex (2,5,7),true,(2193/15625)⟩,
   ⟨areaIndex (0,2,7),true,(9503/50000)⟩, ⟨areaIndex (0,1,7),true,(108069/1000000)⟩, ⟨areaIndex (3,7,9),true,(25273/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[31, 230, 11],⟨areaIndex (0,3,9),true,(89283/250000)⟩⟩, .regular ⟨.polynomial 35,[240, 13, 34],⟨areaIndex (0,4,7),true,(8751/25000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 234, 19],⟨areaIndex (0,7,8),true,(317729/1000000)⟩⟩, .regular ⟨.polynomial 51,[206, 18, 200],⟨areaIndex (3,5,7),true,(5352/15625)⟩⟩,
   .regular ⟨.polynomial 2,[5, 243, 6, 245, 190],⟨areaIndex (0,2,6),true,(45401/250000)⟩⟩, .regular ⟨.polynomial 39,[32, 234, 4, 242, 186],⟨areaIndex (0,3,8),true,(353253/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 216, 6, 221, 178],⟨areaIndex (0,2,7),true,(190313/1000000)⟩⟩, .regular ⟨.polynomial 6,[223, 217, 222, 11, 179],⟨areaIndex (2,5,7),true,(4389/31250)⟩⟩,
   .regular ⟨.polynomial 40,[10, 212, 35, 145, 189],⟨areaIndex (2,3,4),true,(134123/1000000)⟩⟩, .regular ⟨.polynomial 41,[225, 206, 1, 209, 15],⟨areaIndex (2,5,8),true,(12431/100000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 205, 239, 213, 180],⟨areaIndex (0,5,8),true,(187397/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 206, 240, 214, 37],⟨areaIndex (3,8,9),true,(223649/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(223649/1000000)⟩, ⟨areaIndex (0,5,8),true,(187397/1000000)⟩, ⟨areaIndex (2,5,8),true,(12431/100000)⟩,
   ⟨areaIndex (2,3,4),true,(134123/1000000)⟩, ⟨areaIndex (2,5,7),true,(4389/31250)⟩, ⟨areaIndex (0,2,7),true,(190313/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(353253/1000000)⟩, ⟨areaIndex (0,2,6),true,(45401/250000)⟩, ⟨areaIndex (3,5,7),true,(5352/15625)⟩,
   ⟨areaIndex (0,7,8),true,(317729/1000000)⟩, ⟨areaIndex (0,4,7),true,(8751/25000)⟩, ⟨areaIndex (0,3,9),true,(89283/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 9,[38, 182, 6, 207, 241],⟨areaIndex (3,5,8),false,(278783/1000000)⟩⟩, .regular ⟨.polynomial 52,[39, 181, 250, 208, 242],⟨areaIndex (4,5,8),false,(314791/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[229, 8, 224, 41, 36, 45, 44],⟨areaIndex (4,7,8),true,(18239/125000)⟩⟩, .regular ⟨.polynomial 54,[6, 25, 42, 29, 17, 240, 45],⟨areaIndex (1,4,7),true,(163709/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 230, 255, 235, 257, 232, 206],⟨areaIndex (3,4,6),true,(8573/40000)⟩⟩, .regular ⟨.polynomial 14,[256, 9, 29, 233, 15, 231, 207],⟨areaIndex (4,6,7),true,(152589/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 227, 222, 11, 17, 233, 199],⟨areaIndex (2,3,7),true,(100127/1000000)⟩⟩, .regular ⟨.polynomial 18,[271, 213, 244, 248, 29, 7, 193],⟨areaIndex (0,3,7),true,(2166/15625)⟩⟩,
   .regular ⟨.polynomial 44,[211, 47, 155],⟨areaIndex (0,2,3),false,(196859/250000)⟩⟩, .regular ⟨.polynomial 45,[14, 1, 2],⟨areaIndex (0,2,3),true,(53633/125000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 254, 25],⟨areaIndex (0,2,8),true,(404127/1000000)⟩⟩, .regular ⟨.polynomial 19,[264, 262, 6],⟨areaIndex (0,3,4),true,(16013/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(16013/40000)⟩, ⟨areaIndex (0,2,8),true,(404127/1000000)⟩, ⟨areaIndex (0,2,3),true,(53633/125000)⟩,
   ⟨areaIndex (0,2,3),false,(196859/250000)⟩, ⟨areaIndex (0,3,7),true,(2166/15625)⟩, ⟨areaIndex (2,3,7),true,(100127/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(152589/1000000)⟩, ⟨areaIndex (3,4,6),true,(8573/40000)⟩, ⟨areaIndex (1,4,7),true,(163709/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(18239/125000)⟩, ⟨areaIndex (4,5,8),false,(314791/1000000)⟩, ⟨areaIndex (3,5,8),false,(278783/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[209, 18, 227],⟨areaIndex (0,5,8),false,(108471/250000)⟩⟩, .regular ⟨.polynomial 22,[264, 37, 7],⟨areaIndex (0,4,7),true,(350459/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 10, 241],⟨areaIndex (1,2,4),true,(379487/1000000)⟩⟩, .regular ⟨.polynomial 24,[242, 238, 9],⟨areaIndex (2,4,6),true,(338589/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[243, 238, 13],⟨areaIndex (2,4,8),true,(41489/125000)⟩⟩, .regular ⟨.polynomial 27,[232, 17, 224],⟨areaIndex (3,5,9),true,(409649/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[230, 15, 227],⟨areaIndex (4,5,7),true,(41489/125000)⟩⟩, .regular ⟨.polynomial 30,[22],⟨areaIndex (2,4,5),false,(865877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[223, 247, 6, 25, 268, 169],⟨areaIndex (4,7,9),true,(125377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[219, 16, 272, 274, 11, 35],⟨areaIndex (0,2,6),true,(90937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 234, 23, 271, 14, 47, 30],⟨areaIndex (3,7,8),true,(157119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[216, 2, 265, 9, 288, 8, 261],⟨areaIndex (1,2,7),true,(123271/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(123271/1000000)⟩, ⟨areaIndex (3,7,8),true,(157119/1000000)⟩, ⟨areaIndex (0,2,6),true,(90937/500000)⟩,
   ⟨areaIndex (4,7,9),true,(125377/1000000)⟩, ⟨areaIndex (2,4,5),false,(865877/1000000)⟩, ⟨areaIndex (4,5,7),true,(41489/125000)⟩,
   ⟨areaIndex (3,5,9),true,(409649/1000000)⟩, ⟨areaIndex (2,4,8),true,(41489/125000)⟩, ⟨areaIndex (2,4,6),true,(338589/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(379487/1000000)⟩, ⟨areaIndex (0,4,7),true,(350459/1000000)⟩, ⟨areaIndex (0,5,8),false,(108471/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[214, 230, 266, 33, 12, 241, 240],⟨areaIndex (3,4,7),true,(32707/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[214, 18, 262, 1, 286, 3, 278],⟨areaIndex (0,6,7),true,(104909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 7, 30, 253, 255, 242, 8],⟨areaIndex (3,7,9),true,(127009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[211, 24, 249, 254, 292, 290, 44],⟨areaIndex (0,1,7),true,(54041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[212, 25, 250, 255, 42, 17],⟨areaIndex (0,2,7),true,(190317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[213, 26, 251, 256, 257, 31],⟨areaIndex (2,5,7),true,(2809/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[214, 27, 252, 257, 178, 249, 29],⟨areaIndex (3,5,7),false,(627541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[215, 28, 253, 258, 11, 29],⟨areaIndex (4,5,7),false,(622677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 241, 9, 247, 296, 294, 4],⟨areaIndex (0,1,8),true,(106831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 242, 30, 245, 261, 3],⟨areaIndex (2,5,8),true,(124629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 243, 31, 246, 18, 260, 257],⟨areaIndex (2,6,8),true,(129679/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 258],⟨areaIndex (0,2,4),true,(704759/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(704759/1000000)⟩, ⟨areaIndex (2,6,8),true,(129679/1000000)⟩, ⟨areaIndex (2,5,8),true,(124629/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(106831/1000000)⟩, ⟨areaIndex (4,5,7),false,(622677/1000000)⟩, ⟨areaIndex (3,5,7),false,(627541/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2809/20000)⟩, ⟨areaIndex (0,2,7),true,(190317/1000000)⟩, ⟨areaIndex (0,1,7),true,(54041/500000)⟩,
   ⟨areaIndex (3,7,9),true,(127009/1000000)⟩, ⟨areaIndex (0,6,7),true,(104909/1000000)⟩, ⟨areaIndex (3,4,7),true,(32707/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 49,[7, 28, 29],⟨areaIndex (0,2,3),true,(107267/250000)⟩⟩, .regular ⟨.polynomial 33,[15, 281, 2],⟨areaIndex (0,2,8),true,(404553/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 280, 11],⟨areaIndex (0,3,9),true,(358633/1000000)⟩⟩, .regular ⟨.polynomial 35,[290, 13, 33],⟨areaIndex (0,4,7),true,(175249/500000)⟩⟩,
   .regular ⟨.polynomial 51,[255, 17, 249],⟨areaIndex (3,5,7),true,(343119/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 292, 5, 294, 239],⟨areaIndex (0,2,6),true,(181881/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 283, 3, 291, 235],⟨areaIndex (0,3,8),true,(88389/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 265, 5, 270, 227],⟨areaIndex (0,2,7),true,(190397/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[272, 266, 271, 10, 228],⟨areaIndex (2,5,7),true,(28101/200000)⟩⟩, .regular ⟨.polynomial 40,[9, 261, 33, 194, 238],⟨areaIndex (2,3,4),true,(67077/500000)⟩⟩,
   .regular ⟨.polynomial 41,[274, 255, 1, 258, 14],⟨areaIndex (2,5,8),true,(124637/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 254, 288, 262, 229],⟨areaIndex (0,5,8),true,(187451/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(187451/1000000)⟩, ⟨areaIndex (2,5,8),true,(124637/1000000)⟩, ⟨areaIndex (2,3,4),true,(67077/500000)⟩,
   ⟨areaIndex (2,5,7),true,(28101/200000)⟩, ⟨areaIndex (0,2,7),true,(190397/1000000)⟩, ⟨areaIndex (0,3,8),true,(88389/250000)⟩,
   ⟨areaIndex (0,2,6),true,(181881/1000000)⟩, ⟨areaIndex (3,5,7),true,(343119/1000000)⟩, ⟨areaIndex (0,4,7),true,(175249/500000)⟩,
   ⟨areaIndex (0,3,9),true,(358633/1000000)⟩, ⟨areaIndex (0,2,8),true,(404553/1000000)⟩, ⟨areaIndex (0,2,3),true,(107267/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 9,[5, 255, 289, 263, 35],⟨areaIndex (3,8,9),true,(28067/125000)⟩⟩, .regular ⟨.polynomial 9,[36, 231, 6, 256, 290],⟨areaIndex (3,5,8),false,(277549/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 230, 299, 257, 291],⟨areaIndex (4,5,8),false,(313593/1000000)⟩⟩, .regular ⟨.polynomial 53,[278, 8, 273, 39, 34, 43, 42],⟨areaIndex (4,7,8),true,(36867/250000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 24, 40, 28, 16, 289, 43],⟨areaIndex (1,4,7),true,(82159/500000)⟩⟩, .regular ⟨.polynomial 12,[41, 279, 304, 284, 306, 281, 255],⟨areaIndex (3,4,6),true,(214347/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[305, 9, 28, 282, 14, 280, 256],⟨areaIndex (4,6,7),true,(30537/200000)⟩⟩, .regular ⟨.polynomial 43,[43, 276, 271, 11, 16, 282, 248],⟨areaIndex (2,3,7),true,(100313/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[320, 262, 293, 297, 28, 7, 242],⟨areaIndex (0,3,7),true,(27751/200000)⟩⟩, .regular ⟨.polynomial 44,[260, 45, 204],⟨areaIndex (0,2,3),false,(196813/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 1, 2],⟨areaIndex (0,2,3),true,(85893/200000)⟩⟩, .regular ⟨.polynomial 46,[17, 303, 24],⟨areaIndex (0,2,8),true,(5057/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(5057/12500)⟩, ⟨areaIndex (0,2,3),true,(85893/200000)⟩, ⟨areaIndex (0,2,3),false,(196813/250000)⟩,
   ⟨areaIndex (0,3,7),true,(27751/200000)⟩, ⟨areaIndex (2,3,7),true,(100313/1000000)⟩, ⟨areaIndex (4,6,7),true,(30537/200000)⟩,
   ⟨areaIndex (3,4,6),true,(214347/1000000)⟩, ⟨areaIndex (1,4,7),true,(82159/500000)⟩, ⟨areaIndex (4,7,8),true,(36867/250000)⟩,
   ⟨areaIndex (4,5,8),false,(313593/1000000)⟩, ⟨areaIndex (3,5,8),false,(277549/1000000)⟩, ⟨areaIndex (3,8,9),true,(28067/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[313, 311, 6],⟨areaIndex (0,3,4),true,(400347/1000000)⟩⟩, .regular ⟨.polynomial 47,[258, 18, 276],⟨areaIndex (0,5,8),false,(433581/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[311, 14, 274],⟨areaIndex (0,4,5),true,(373451/1000000)⟩⟩, .regular ⟨.polynomial 22,[314, 37, 8],⟨areaIndex (0,4,7),true,(175297/500000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 11, 291],⟨areaIndex (1,2,4),true,(380589/1000000)⟩⟩, .regular ⟨.polynomial 24,[292, 288, 10],⟨areaIndex (2,4,6),true,(67737/200000)⟩⟩,
   .regular ⟨.polynomial 25,[293, 288, 14],⟨areaIndex (2,4,8),true,(83367/250000)⟩⟩, .regular ⟨.polynomial 27,[282, 18, 274],⟨areaIndex (3,5,9),true,(51317/125000)⟩⟩,
   .regular ⟨.polynomial 48,[280, 16, 277],⟨areaIndex (4,5,7),true,(83367/250000)⟩⟩, .regular ⟨.polynomial 30,[23],⟨areaIndex (2,4,5),false,(432923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[273, 297, 6, 26, 318, 219],⟨areaIndex (4,7,9),true,(62699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[269, 17, 322, 324, 12, 35],⟨areaIndex (0,2,6),true,(22743/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(22743/125000)⟩, ⟨areaIndex (4,7,9),true,(62699/500000)⟩, ⟨areaIndex (2,4,5),false,(432923/500000)⟩,
   ⟨areaIndex (4,5,7),true,(83367/250000)⟩, ⟨areaIndex (3,5,9),true,(51317/125000)⟩, ⟨areaIndex (2,4,8),true,(83367/250000)⟩,
   ⟨areaIndex (2,4,6),true,(67737/200000)⟩, ⟨areaIndex (1,2,4),true,(380589/1000000)⟩, ⟨areaIndex (0,4,7),true,(175297/500000)⟩,
   ⟨areaIndex (0,4,5),true,(373451/1000000)⟩, ⟨areaIndex (0,5,8),false,(433581/1000000)⟩, ⟨areaIndex (0,3,4),true,(400347/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[270, 18, 323, 325, 326, 9],⟨areaIndex (0,5,6),true,(171233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[268, 285, 25, 322, 16, 48, 32],⟨areaIndex (3,7,8),true,(157223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[267, 3, 316, 10, 339, 9, 312],⟨areaIndex (1,2,7),true,(30847/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[264, 19, 312, 0, 336, 3, 328],⟨areaIndex (0,6,7),true,(104919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 7, 31, 303, 305, 292, 8],⟨areaIndex (3,7,9),true,(63553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[261, 25, 299, 304, 342, 340, 44],⟨areaIndex (0,1,7),true,(13511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[262, 26, 300, 305, 42, 18],⟨areaIndex (0,2,7),true,(95199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[263, 27, 301, 306, 307, 32],⟨areaIndex (2,5,7),true,(140507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[264, 28, 302, 307, 228, 299, 30],⟨areaIndex (3,5,7),false,(627329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[265, 29, 303, 308, 11, 30],⟨areaIndex (4,5,7),false,(622451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 291, 8, 297, 346, 344, 4],⟨areaIndex (0,1,8),true,(106837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 292, 31, 295, 311, 3],⟨areaIndex (2,5,8),true,(124683/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(124683/1000000)⟩, ⟨areaIndex (0,1,8),true,(106837/1000000)⟩, ⟨areaIndex (4,5,7),false,(622451/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(627329/1000000)⟩, ⟨areaIndex (2,5,7),true,(140507/1000000)⟩, ⟨areaIndex (0,2,7),true,(95199/500000)⟩,
   ⟨areaIndex (0,1,7),true,(13511/125000)⟩, ⟨areaIndex (3,7,9),true,(63553/500000)⟩, ⟨areaIndex (0,6,7),true,(104919/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30847/250000)⟩, ⟨areaIndex (3,7,8),true,(157223/1000000)⟩, ⟨areaIndex (0,5,6),true,(171233/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 293, 32, 296, 18, 310, 307],⟨areaIndex (2,6,8),true,(129707/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 308],⟨areaIndex (0,2,4),true,(704769/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 29, 30],⟨areaIndex (0,2,3),true,(214733/500000)⟩⟩, .regular ⟨.polynomial 33,[15, 331, 2],⟨areaIndex (0,2,8),true,(404651/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 330, 11],⟨areaIndex (0,3,9),true,(358861/1000000)⟩⟩, .regular ⟨.polynomial 35,[340, 13, 34],⟨areaIndex (0,4,7),true,(87651/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 341, 4, 343, 288],⟨areaIndex (0,2,6),true,(90973/500000)⟩⟩, .regular ⟨.polynomial 39,[30, 332, 2, 340, 284],⟨areaIndex (0,3,8),true,(176799/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 314, 4, 319, 276],⟨areaIndex (0,2,7),true,(38083/200000)⟩⟩, .regular ⟨.polynomial 6,[321, 315, 320, 9, 277],⟨areaIndex (2,5,7),true,(70257/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 310, 33, 243, 287],⟨areaIndex (2,3,4),true,(67079/500000)⟩⟩, .regular ⟨.polynomial 41,[323, 304, 1, 307, 13],⟨areaIndex (2,5,8),true,(31171/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(31171/250000)⟩, ⟨areaIndex (2,3,4),true,(67079/500000)⟩, ⟨areaIndex (2,5,7),true,(70257/500000)⟩,
   ⟨areaIndex (0,2,7),true,(38083/200000)⟩, ⟨areaIndex (0,3,8),true,(176799/500000)⟩, ⟨areaIndex (0,2,6),true,(90973/500000)⟩,
   ⟨areaIndex (0,4,7),true,(87651/250000)⟩, ⟨areaIndex (0,3,9),true,(358861/1000000)⟩, ⟨areaIndex (0,2,8),true,(404651/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(214733/500000)⟩, ⟨areaIndex (0,2,4),true,(704769/1000000)⟩, ⟨areaIndex (2,6,8),true,(129707/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 9,[4, 303, 337, 311, 34],⟨areaIndex (3,8,9),true,(112351/500000)⟩⟩, .regular ⟨.polynomial 52,[35, 277, 346, 304, 338],⟨areaIndex (4,5,8),false,(62673/200000)⟩⟩,
   .regular ⟨.polynomial 53,[325, 6, 320, 37, 31, 41, 40],⟨areaIndex (4,7,8),true,(147839/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 21, 38, 24, 13, 336, 41],⟨areaIndex (1,4,7),true,(164423/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 326, 351, 331, 353, 328, 302],⟨areaIndex (3,4,6),true,(4287/20000)⟩⟩, .regular ⟨.polynomial 14,[352, 7, 25, 329, 11, 327, 303],⟨areaIndex (4,6,7),true,(38177/250000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 323, 318, 9, 13, 329, 295],⟨areaIndex (2,3,7),true,(50171/500000)⟩⟩, .regular ⟨.polynomial 18,[367, 309, 340, 344, 25, 6, 289],⟨areaIndex (0,3,7),true,(138781/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[307, 43, 251],⟨areaIndex (0,2,3),false,(78723/100000)⟩⟩, .regular ⟨.polynomial 45,[12, 1, 2],⟨areaIndex (0,2,3),true,(214769/500000)⟩⟩,
   .regular ⟨.polynomial 19,[359, 357, 5],⟨areaIndex (0,3,4),true,(8007/20000)⟩⟩, .regular ⟨.polynomial 47,[304, 15, 322],⟨areaIndex (0,5,8),false,(433539/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(433539/1000000)⟩, ⟨areaIndex (0,3,4),true,(8007/20000)⟩, ⟨areaIndex (0,2,3),true,(214769/500000)⟩,
   ⟨areaIndex (0,2,3),false,(78723/100000)⟩, ⟨areaIndex (0,3,7),true,(138781/1000000)⟩, ⟨areaIndex (2,3,7),true,(50171/500000)⟩,
   ⟨areaIndex (4,6,7),true,(38177/250000)⟩, ⟨areaIndex (3,4,6),true,(4287/20000)⟩, ⟨areaIndex (1,4,7),true,(164423/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(147839/1000000)⟩, ⟨areaIndex (4,5,8),false,(62673/200000)⟩, ⟨areaIndex (3,8,9),true,(112351/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[359, 32, 6],⟨areaIndex (0,4,7),true,(350627/1000000)⟩⟩, .regular ⟨.polynomial 23,[34, 9, 336],⟨areaIndex (1,2,4),true,(380811/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[337, 333, 8],⟨areaIndex (2,4,6),true,(84677/250000)⟩⟩, .regular ⟨.polynomial 25,[338, 333, 12],⟨areaIndex (2,4,8),true,(333839/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[327, 15, 319],⟨areaIndex (3,5,9),true,(205351/500000)⟩⟩, .regular ⟨.polynomial 48,[325, 14, 322],⟨areaIndex (4,5,7),true,(333839/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19],⟨areaIndex (2,4,5),false,(432921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[318, 342, 6, 22, 363, 264],⟨areaIndex (4,7,9),true,(62701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[318, 342, 43, 25, 357, 336, 323],⟨areaIndex (6,8,9),true,(206083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[315, 16, 368, 370, 11, 31],⟨areaIndex (0,2,6),true,(90979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[311, 2, 360, 9, 383, 8, 356],⟨areaIndex (1,2,7),true,(123411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[308, 16, 356, 0, 380, 1, 372],⟨areaIndex (0,6,7),true,(2623/25000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(2623/25000)⟩, ⟨areaIndex (1,2,7),true,(123411/1000000)⟩, ⟨areaIndex (0,2,6),true,(90979/500000)⟩,
   ⟨areaIndex (6,8,9),true,(206083/1000000)⟩, ⟨areaIndex (4,7,9),true,(62701/500000)⟩, ⟨areaIndex (2,4,5),false,(432921/500000)⟩,
   ⟨areaIndex (4,5,7),true,(333839/1000000)⟩, ⟨areaIndex (3,5,9),true,(205351/500000)⟩, ⟨areaIndex (2,4,8),true,(333839/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(84677/250000)⟩, ⟨areaIndex (1,2,4),true,(380811/1000000)⟩, ⟨areaIndex (0,4,7),true,(350627/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 6, 26, 347, 349, 336, 7],⟨areaIndex (3,7,9),true,(31781/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[305, 22, 343, 348, 386, 384, 38],⟨areaIndex (0,1,7),true,(108089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[306, 23, 344, 349, 350, 26],⟨areaIndex (2,5,7),true,(28103/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[307, 24, 345, 350, 8, 25],⟨areaIndex (4,5,7),false,(622409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[0, 333, 25, 336, 352, 1],⟨areaIndex (2,5,8),true,(31173/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[1, 334, 26, 337, 14, 351, 348],⟨areaIndex (2,6,8),true,(129713/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 349],⟨areaIndex (0,2,4),true,(70477/100000)⟩⟩, .regular ⟨.polynomial 33,[9, 371, 1],⟨areaIndex (0,2,8),true,(404671/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 370, 7],⟨areaIndex (0,3,9),true,(71781/200000)⟩⟩, .regular ⟨.polynomial 35,[380, 9, 27],⟨areaIndex (0,4,7),true,(87657/250000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 371, 1, 379, 323],⟨areaIndex (0,3,8),true,(70721/200000)⟩⟩, .regular ⟨.polynomial 5,[4, 353, 3, 358, 315],⟨areaIndex (0,2,7),true,(190419/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(190419/1000000)⟩, ⟨areaIndex (0,3,8),true,(70721/200000)⟩, ⟨areaIndex (0,4,7),true,(87657/250000)⟩,
   ⟨areaIndex (0,3,9),true,(71781/200000)⟩, ⟨areaIndex (0,2,8),true,(404671/1000000)⟩, ⟨areaIndex (0,2,4),true,(70477/100000)⟩,
   ⟨areaIndex (2,6,8),true,(129713/1000000)⟩, ⟨areaIndex (2,5,8),true,(31173/250000)⟩, ⟨areaIndex (4,5,7),false,(622409/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(28103/200000)⟩, ⟨areaIndex (0,1,7),true,(108089/1000000)⟩, ⟨areaIndex (3,7,9),true,(31781/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 6,[360, 354, 359, 7, 316],⟨areaIndex (2,5,7),true,(35129/250000)⟩⟩, .regular ⟨.polynomial 40,[6, 349, 26, 282, 326],⟨areaIndex (2,3,4),true,(134159/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 283, 382, 361, 337],⟨areaIndex (4,7,9),true,(125403/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 342, 376, 350, 317],⟨areaIndex (0,5,8),true,(9373/50000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 343, 377, 351, 28],⟨areaIndex (3,8,9),true,(8989/40000)⟩⟩, .regular ⟨.polynomial 53,[364, 6, 359, 30, 25, 33, 32],⟨areaIndex (4,7,8),true,(147921/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 16, 31, 19, 11, 375, 33],⟨areaIndex (1,4,7),true,(4111/25000)⟩⟩, .regular ⟨.polynomial 14,[390, 6, 19, 367, 9, 365, 341],⟨areaIndex (4,6,7),true,(19089/125000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 361, 356, 8, 11, 367, 333],⟨areaIndex (2,3,7),true,(100347/1000000)⟩⟩, .regular ⟨.polynomial 56,[34, 24, 357, 385, 12, 352, 334],⟨areaIndex (3,6,8),true,(35373/250000)⟩⟩,
   .regular ⟨.polynomial 18,[406, 348, 379, 383, 20, 5, 328],⟨areaIndex (0,3,7),true,(4337/31250)⟩⟩, .regular ⟨.polynomial 44,[346, 36, 290],⟨areaIndex (0,2,3),false,(787227/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(787227/1000000)⟩, ⟨areaIndex (0,3,7),true,(4337/31250)⟩, ⟨areaIndex (3,6,8),true,(35373/250000)⟩,
   ⟨areaIndex (2,3,7),true,(100347/1000000)⟩, ⟨areaIndex (4,6,7),true,(19089/125000)⟩, ⟨areaIndex (1,4,7),true,(4111/25000)⟩,
   ⟨areaIndex (4,7,8),true,(147921/1000000)⟩, ⟨areaIndex (3,8,9),true,(8989/40000)⟩, ⟨areaIndex (0,5,8),true,(9373/50000)⟩,
   ⟨areaIndex (4,7,9),true,(125403/1000000)⟩, ⟨areaIndex (2,3,4),true,(134159/1000000)⟩, ⟨areaIndex (2,5,7),true,(35129/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[12, 1, 3],⟨areaIndex (0,2,3),true,(8591/20000)⟩⟩, .regular ⟨.polynomial 47,[342, 14, 360],⟨areaIndex (0,5,8),false,(108383/250000)⟩⟩,
   .regular ⟨.polynomial 21,[395, 10, 358],⟨areaIndex (0,4,5),true,(18673/50000)⟩⟩, .regular ⟨.polynomial 22,[398, 27, 7],⟨areaIndex (0,4,7),true,(43829/125000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 9, 375],⟨areaIndex (1,2,4),true,(380851/1000000)⟩⟩, .regular ⟨.polynomial 25,[376, 371, 11],⟨areaIndex (2,4,8),true,(333921/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[365, 8, 360],⟨areaIndex (3,5,6),true,(81873/250000)⟩⟩, .regular ⟨.polynomial 27,[366, 14, 358],⟨areaIndex (3,5,9),true,(16429/40000)⟩⟩,
   .regular ⟨.polynomial 48,[364, 14, 361],⟨areaIndex (4,5,7),true,(333921/1000000)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (2,4,5),false,(865841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,2, false⟩,[352, 53, 405, 407, 9, 27],⟨areaIndex (0,2,6),true,(4549/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[353, 54, 406, 408, 409, 8],⟨areaIndex (0,5,6),true,(34247/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(34247/200000)⟩, ⟨areaIndex (0,2,6),true,(4549/25000)⟩, ⟨areaIndex (2,4,5),false,(865841/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(333921/1000000)⟩, ⟨areaIndex (3,5,9),true,(16429/40000)⟩, ⟨areaIndex (3,5,6),true,(81873/250000)⟩,
   ⟨areaIndex (2,4,8),true,(333921/1000000)⟩, ⟨areaIndex (1,2,4),true,(380851/1000000)⟩, ⟨areaIndex (0,4,7),true,(43829/125000)⟩,
   ⟨areaIndex (0,4,5),true,(18673/50000)⟩, ⟨areaIndex (0,5,8),false,(108383/250000)⟩, ⟨areaIndex (0,2,3),true,(8591/20000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[349, 21, 398, 8, 421, 7, 394],⟨areaIndex (1,2,7),true,(24683/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[346, 16, 394, 0, 418, 2, 410],⟨areaIndex (0,6,7),true,(104921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 5, 25, 385, 387, 374, 6],⟨areaIndex (3,7,9),true,(63563/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 382],⟨areaIndex (0,2,4),true,(704771/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 402, 1],⟨areaIndex (0,3,9),true,(35891/100000)⟩⟩, .regular ⟨.polynomial 35,[412, 3, 21],⟨areaIndex (0,4,7),true,(350633/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 369, 403, 377, 16],⟨areaIndex (3,8,9),true,(224729/1000000)⟩⟩, .regular ⟨.polynomial 53,[390, 32, 385, 56, 13, 20, 19],⟨areaIndex (4,7,8),true,(147937/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[30, 42, 57, 7, 4, 401, 20],⟨areaIndex (1,4,7),true,(164443/1000000)⟩⟩, .regular ⟨.polynomial 14,[416, 32, 7, 393, 3, 391, 367],⟨areaIndex (4,6,7),true,(152713/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[59, 387, 382, 34, 5, 393, 359],⟨areaIndex (2,3,7),true,(25087/250000)⟩⟩, .regular ⟨.polynomial 18,[431, 373, 404, 408, 45, 4, 353],⟨areaIndex (0,3,7),true,(27757/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(27757/200000)⟩, ⟨areaIndex (2,3,7),true,(25087/250000)⟩, ⟨areaIndex (4,6,7),true,(152713/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(164443/1000000)⟩, ⟨areaIndex (4,7,8),true,(147937/1000000)⟩, ⟨areaIndex (3,8,9),true,(224729/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(350633/1000000)⟩, ⟨areaIndex (0,3,9),true,(35891/100000)⟩, ⟨areaIndex (0,2,4),true,(704771/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(63563/500000)⟩, ⟨areaIndex (0,6,7),true,(104921/1000000)⟩, ⟨areaIndex (1,2,7),true,(24683/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[419, 10, 2],⟨areaIndex (0,4,7),true,(175317/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 4, 396],⟨areaIndex (1,2,4),true,(190429/500000)⟩⟩,
   .regular ⟨.polynomial 25,[397, 392, 6],⟨areaIndex (2,4,8),true,(333937/1000000)⟩⟩, .regular ⟨.polynomial 27,[386, 8, 378],⟨areaIndex (3,5,9),true,(410729/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[384, 8, 381],⟨areaIndex (4,5,7),true,(333937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[366, 38, 415, 4, 438, 3, 411],⟨areaIndex (1,2,7),true,(15427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 1, 41, 401, 403, 390, 2],⟨areaIndex (3,7,9),true,(127127/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 417, 0],⟨areaIndex (0,3,9),true,(5608/15625)⟩⟩,
   .regular ⟨.polynomial 58,[2, 413, 9],⟨areaIndex (1,2,3),true,(79191/250000)⟩⟩, .regular ⟨.polynomial 59,[3, 12, 404],⟨areaIndex (1,2,4),true,(380859/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[405, 47, 400, 71, 7, 10, 34],⟨areaIndex (4,7,8),true,(147941/1000000)⟩⟩, .regular ⟨.polynomial 14,[430, 46, 21, 407, 10, 405, 381],⟨areaIndex (4,6,7),true,(76357/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(76357/500000)⟩, ⟨areaIndex (4,7,8),true,(147941/1000000)⟩, ⟨areaIndex (1,2,4),true,(380859/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(79191/250000)⟩, ⟨areaIndex (0,3,9),true,(5608/15625)⟩, ⟨areaIndex (3,7,9),true,(127127/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(15427/125000)⟩, ⟨areaIndex (4,5,7),true,(333937/1000000)⟩, ⟨areaIndex (3,5,9),true,(410729/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(333937/1000000)⟩, ⟨areaIndex (1,2,4),true,(190429/500000)⟩, ⟨areaIndex (0,4,7),true,(175317/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[407, 403, 0],⟨areaIndex (2,4,6),true,(169357/500000)⟩⟩, .regular ⟨.polynomial 25,[408, 403, 2],⟨areaIndex (2,4,8),true,(333941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[380, 81, 433, 435, 447, 5, 4],⟨areaIndex (1,2,6),true,(175071/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(175071/1000000)⟩, ⟨areaIndex (2,4,8),true,(333941/1000000)⟩, ⟨areaIndex (2,4,6),true,(169357/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(704771/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(4549/25000)⟩, ⟨areaIndex (0,2,7),true,(190419/1000000)⟩, ⟨areaIndex (0,3,4),true,(8007/20000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(70721/200000)⟩, ⟨areaIndex (0,3,9),true,(5608/15625)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(34247/200000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,2,6),true,(175071/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(169357/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(333941/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,6),true,(81873/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmpStage0
