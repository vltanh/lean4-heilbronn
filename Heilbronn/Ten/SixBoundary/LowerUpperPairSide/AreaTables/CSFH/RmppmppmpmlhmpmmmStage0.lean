module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(1)), ((135111/1000000),(74679/125000)), ((72063/500000),(75189/125000)), ((63143/125000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(283429/500000)), ((312209/500000),(437703/500000)), ((77867/100000),(1)), ((119863/1000000),(545331/1000000))]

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
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) true, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(165552226407/500000000000)⟩, ⟨areaIndex (3,8,9),false,(1039445106843/2000000000000)⟩, ⟨areaIndex (3,5,9),false,(80772069/100000000)⟩,
   ⟨areaIndex (3,5,8),false,(687974127/2000000000)⟩, ⟨areaIndex (3,4,5),false,(263709/1000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(373183/1000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,5,8),false,(55368903717/100000000000)⟩, ⟨areaIndex (1,4,9),false,(415920876857/500000000000)⟩, ⟨areaIndex (1,4,8),false,(48214666193/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(255303780749/500000000000)⟩,
   ⟨areaIndex (1,2,9),false,(211556253471/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(755543/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(55754381151/125000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩, ⟨areaIndex (0,1,2),false,(147094425147/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(736291/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(47147010099/250000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(244696219251/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(736291/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(60662957541/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(565084181121/2000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(188100115293/2000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(84079123143/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (165552226407/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80772069/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (687974127/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (263709/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (373183/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (55368903717/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (415920876857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (48214666193/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (255303780749/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (211556253471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (55754381151/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (76655357151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (295789305763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (147094425147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (47147010099/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (244696219251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (60662957541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (565084181121/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (188100115293/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (84079123143/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,4,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,6,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 1 3 4 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 1 4 6 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 5 1 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 7 1 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 0 1 2 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,3,4,6)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,6,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,6,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,6,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-105741/100000),[(1,3,4)]), ((105741/100000),[(0,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 3 4 5 0 1 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-1),[(1,8,9),(0,1,9)]), ((105741/100000),[(1,8,9)]), ((-105741/100000),[(0,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 9 8 5 0 1 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(1,7,8),(0,1,7)]), ((-1023/1000),[(1,7,8)]), ((1023/1000),[(0,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,8) 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,8) 6

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,7,8) 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,0,2,6,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,3,4)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,3,4,5)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,3,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 7 1 3 4 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(0,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,3,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,4,5,6)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,5,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,6,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,3,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[73, 72, 31],⟨areaIndex (0,4,5),true,(12293/40000)⟩⟩, .regular ⟨.polynomial 1,[18, 60, 49],⟨areaIndex (1,2,7),false,(201941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[72, 62, 71, 67, 16],⟨areaIndex (1,2,6),true,(88609/500000)⟩⟩, .regular ⟨.polynomial 3,[72, 56, 18, 14, 13],⟨areaIndex (1,2,8),true,(333757/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 64, 69, 65, 18],⟨areaIndex (1,5,6),true,(223241/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 62, 67, 65, 19],⟨areaIndex (1,6,9),true,(88609/500000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 59, 64, 0, 16],⟨areaIndex (1,6,8),true,(48701/500000)⟩⟩, .regular ⟨.polynomial 7,[85, 76, 32, 14, 28],⟨areaIndex (1,2,3),true,(2109/5000)⟩⟩,
   .regular ⟨.polynomial 8,[85, 50, 83, 56, 13],⟨areaIndex (0,2,7),true,(167609/1000000)⟩⟩, .regular ⟨.polynomial 9,[78, 59, 77, 61, 27],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 52, 6, 58, 15],⟨areaIndex (1,2,7),true,(176399/1000000)⟩⟩, .regular ⟨.polynomial 11,[60, 53, 59, 56, 16],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(135077/1000000)⟩, ⟨areaIndex (1,2,7),true,(176399/1000000)⟩, ⟨areaIndex (2,4,9),true,(108869/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(167609/1000000)⟩, ⟨areaIndex (1,2,3),true,(2109/5000)⟩, ⟨areaIndex (1,6,8),true,(48701/500000)⟩,
   ⟨areaIndex (1,6,9),true,(88609/500000)⟩, ⟨areaIndex (1,5,6),true,(223241/1000000)⟩, ⟨areaIndex (1,2,8),true,(333757/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(88609/500000)⟩, ⟨areaIndex (1,2,7),false,(201941/500000)⟩, ⟨areaIndex (0,4,5),true,(12293/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[94, 60, 89, 71, 29],⟨areaIndex (0,4,7),true,(16857/62500)⟩⟩, .regular ⟨.polynomial 13,[95, 60, 86, 82, 34],⟨areaIndex (1,4,8),true,(12643/100000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 4, 71, 62, 31],⟨areaIndex (4,7,9),true,(122333/1000000)⟩⟩, .regular ⟨.polynomial 15,[66, 43, 59, 50, 17],⟨areaIndex (2,5,8),true,(116899/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 58, 70, 64, 14],⟨areaIndex (4,7,8),true,(16061/125000)⟩⟩, .regular ⟨.polynomial 17,[80, 45, 70, 52, 26],⟨areaIndex (3,8,9),true,(163429/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[85, 64, 78, 69, 83, 67, 34],⟨areaIndex (3,4,6),true,(204881/1000000)⟩⟩, .regular ⟨.polynomial 19,[79, 7, 74, 68, 78, 65, 35],⟨areaIndex (4,6,7),true,(66409/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 54, 73, 59, 77, 55, 33],⟨areaIndex (4,8,9),true,(165989/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 53, 0, 85, 74, 59, 31],⟨areaIndex (3,7,8),true,(110281/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[106, 7, 91, 93, 104, 63, 43],⟨areaIndex (1,7,9),true,(6491/62500)⟩⟩, .regular ⟨.polynomial 23,[88, 83, 4],⟨areaIndex (1,3,4),true,(390881/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(390881/1000000)⟩, ⟨areaIndex (1,7,9),true,(6491/62500)⟩, ⟨areaIndex (3,7,8),true,(110281/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(165989/1000000)⟩, ⟨areaIndex (4,6,7),true,(66409/500000)⟩, ⟨areaIndex (3,4,6),true,(204881/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(163429/1000000)⟩, ⟨areaIndex (4,7,8),true,(16061/125000)⟩, ⟨areaIndex (2,5,8),true,(116899/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(122333/1000000)⟩, ⟨areaIndex (1,4,8),true,(12643/100000)⟩, ⟨areaIndex (0,4,7),true,(16857/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[88, 1, 56],⟨areaIndex (1,3,9),true,(4529/15625)⟩⟩, .regular ⟨.polynomial 25,[85, 80, 5],⟨areaIndex (1,4,7),true,(159409/500000)⟩⟩,
   .regular ⟨.polynomial 26,[81, 19, 53],⟨areaIndex (1,7,8),true,(141701/500000)⟩⟩, .regular ⟨.polynomial 27,[75, 70, 7],⟨areaIndex (2,4,6),true,(159409/500000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 70, 11],⟨areaIndex (2,4,8),true,(39311/125000)⟩⟩, .regular ⟨.polynomial 29,[64, 7, 59],⟨areaIndex (3,5,7),true,(296281/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 12, 58],⟨areaIndex (3,5,9),true,(349429/1000000)⟩⟩, .support 31 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (105741/100000)⟩ [7, 55] ⟨areaIndex (0,3,4),true,(86099/500000)⟩,
   .support 32 ⟨areaIndex (1,8,9), areaIndex (0,1,9), areaIndex (0,8,9), (105741/100000)⟩ [85, 54] ⟨areaIndex (0,8,9),true,(401257/1000000)⟩, .support 33 ⟨areaIndex (1,7,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [6, 56] ⟨areaIndex (0,7,8),true,(88611/500000)⟩,
   .support 34 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [74, 39] ⟨areaIndex (2,4,9),true,(131223/1000000)⟩, .regular ⟨.polynomial 35,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(131223/1000000)⟩, ⟨areaIndex (0,7,8),true,(88611/500000)⟩,
   ⟨areaIndex (0,8,9),true,(401257/1000000)⟩, ⟨areaIndex (0,3,4),true,(86099/500000)⟩, ⟨areaIndex (3,5,9),true,(349429/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(296281/1000000)⟩, ⟨areaIndex (2,4,8),true,(39311/125000)⟩, ⟨areaIndex (2,4,6),true,(159409/500000)⟩,
   ⟨areaIndex (1,7,8),true,(141701/500000)⟩, ⟨areaIndex (1,4,7),true,(159409/500000)⟩, ⟨areaIndex (1,3,9),true,(4529/15625)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[85],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[58, 85, 24, 28, 115, 89],⟨areaIndex (2,3,7),true,(95727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[58, 69, 110, 111, 118, 98, 33],⟨areaIndex (1,6,8),true,(10861/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[58, 65, 110, 5, 7, 76, 75],⟨areaIndex (3,4,7),true,(25687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[57, 12, 100, 37, 97, 5],⟨areaIndex (4,6,9),true,(3009/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[58, 89, 15, 30, 58],⟨areaIndex (1,2,7),false,(11377/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, false⟩,[59, 90, 16, 31, 103, 91],⟨areaIndex (4,5,7),true,(42979/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,8, false⟩,[60, 91, 17, 32, 29, 14],⟨areaIndex (4,7,8),true,(7219/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,9, true⟩,[61, 92, 18, 33, 101, 9],⟨areaIndex (4,7,9),true,(68553/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[61, 91, 40, 42, 18, 87, 75],⟨areaIndex (6,7,8),true,(57911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[60, 27, 106, 111, 38, 115],⟨areaIndex (1,2,6),true,(203227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[61, 28, 107, 112, 22, 104],⟨areaIndex (1,6,9),true,(35839/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(35839/200000)⟩, ⟨areaIndex (1,2,6),true,(203227/1000000)⟩, ⟨areaIndex (6,7,8),true,(57911/500000)⟩,
   ⟨areaIndex (4,7,9),true,(68553/500000)⟩, ⟨areaIndex (4,7,8),true,(7219/50000)⟩, ⟨areaIndex (4,5,7),true,(42979/125000)⟩,
   ⟨areaIndex (1,2,7),false,(11377/31250)⟩, ⟨areaIndex (4,6,9),true,(3009/10000)⟩, ⟨areaIndex (3,4,7),true,(25687/250000)⟩,
   ⟨areaIndex (1,6,8),true,(10861/100000)⟩, ⟨areaIndex (2,3,7),true,(95727/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[62, 29, 108, 113, 66, 11],⟨areaIndex (2,3,6),false,(496929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[61, 80, 105, 35, 113, 9, 19],⟨areaIndex (3,7,8),true,(62119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[60, 9, 2, 110, 129, 123, 17],⟨areaIndex (0,6,8),true,(127843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[59, 77, 28, 24, 27, 88, 87],⟨areaIndex (3,4,7),true,(1297/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 85, 95, 14, 136, 135, 132],⟨areaIndex (0,1,7),true,(127809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[59, 10, 41, 101, 103, 89, 22],⟨areaIndex (3,7,9),true,(120051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[60, 85, 38, 25, 104, 90, 23],⟨areaIndex (3,8,9),true,(46119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[60, 11, 97, 103, 104, 39],⟨areaIndex (2,5,7),true,(69589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[61, 12, 98, 104, 20, 95, 59],⟨areaIndex (3,5,7),false,(159683/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[62, 13, 99, 105, 63, 57],⟨areaIndex (4,5,7),false,(635787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 88, 8, 93, 141, 139, 5],⟨areaIndex (0,1,8),true,(2503/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 89, 9, 94, 110, 3],⟨areaIndex (2,5,8),true,(127469/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127469/1000000)⟩, ⟨areaIndex (0,1,8),true,(2503/20000)⟩, ⟨areaIndex (4,5,7),false,(635787/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(159683/250000)⟩, ⟨areaIndex (2,5,7),true,(69589/500000)⟩, ⟨areaIndex (3,8,9),true,(46119/250000)⟩,
   ⟨areaIndex (3,7,9),true,(120051/1000000)⟩, ⟨areaIndex (0,1,7),true,(127809/1000000)⟩, ⟨areaIndex (3,4,7),true,(1297/10000)⟩,
   ⟨areaIndex (0,6,8),true,(127843/1000000)⟩, ⟨areaIndex (3,7,8),true,(62119/500000)⟩, ⟨areaIndex (2,3,6),false,(496929/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 90, 16, 91, 32, 106, 103],⟨areaIndex (2,6,8),true,(126031/1000000)⟩⟩, .regular ⟨.polynomial 37,[137, 10, 0],⟨areaIndex (0,2,8),true,(173437/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 23, 1],⟨areaIndex (1,2,8),true,(109467/250000)⟩⟩, .regular ⟨.polynomial 39,[118, 24, 17],⟨areaIndex (1,7,8),true,(39679/125000)⟩⟩,
   .regular ⟨.polynomial 40,[112, 106, 20],⟨areaIndex (2,4,8),true,(16519/50000)⟩⟩, .regular ⟨.polynomial 41,[100, 10, 93],⟨areaIndex (3,5,9),true,(92619/250000)⟩⟩,
   .regular ⟨.polynomial 42,[149, 127, 147, 42, 79],⟨areaIndex (0,1,4),true,(10913/62500)⟩⟩, .regular ⟨.polynomial 7,[145, 136, 92, 30, 88],⟨areaIndex (1,2,3),true,(22211/50000)⟩⟩,
   .regular ⟨.polynomial 8,[145, 110, 6, 116, 73],⟨areaIndex (0,2,7),true,(3573/20000)⟩⟩, .regular ⟨.polynomial 10,[138, 111, 6, 117, 74],⟨areaIndex (1,2,7),true,(48567/250000)⟩⟩,
   .regular ⟨.polynomial 43,[122, 14, 121, 118, 76],⟨areaIndex (2,3,7),true,(96369/1000000)⟩⟩, .regular ⟨.polynomial 11,[120, 113, 119, 11, 76],⟨areaIndex (2,5,7),true,(140993/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(140993/1000000)⟩, ⟨areaIndex (2,3,7),true,(96369/1000000)⟩, ⟨areaIndex (1,2,7),true,(48567/250000)⟩,
   ⟨areaIndex (0,2,7),true,(3573/20000)⟩, ⟨areaIndex (1,2,3),true,(22211/50000)⟩, ⟨areaIndex (0,1,4),true,(10913/62500)⟩,
   ⟨areaIndex (3,5,9),true,(92619/250000)⟩, ⟨areaIndex (2,4,8),true,(16519/50000)⟩, ⟨areaIndex (1,7,8),true,(39679/125000)⟩,
   ⟨areaIndex (1,2,8),true,(109467/250000)⟩, ⟨areaIndex (0,2,8),true,(173437/500000)⟩, ⟨areaIndex (2,6,8),true,(126031/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[150, 105, 146, 1, 23],⟨areaIndex (0,3,7),true,(147917/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 121, 150, 47, 90],⟨areaIndex (0,4,7),true,(3061/10000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 9, 147, 143, 95],⟨areaIndex (1,4,8),true,(17331/125000)⟩⟩, .regular ⟨.polynomial 45,[144, 111, 51, 40, 85],⟨areaIndex (2,3,4),true,(557/4000)⟩⟩,
   .regular ⟨.polynomial 46,[127, 106, 4, 111, 19],⟨areaIndex (2,5,8),true,(127733/1000000)⟩⟩, .regular ⟨.polynomial 16,[51, 119, 13, 125, 35],⟨areaIndex (4,7,8),true,(162529/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 124, 138, 129, 143, 127, 94],⟨areaIndex (3,4,6),true,(54573/250000)⟩⟩, .regular ⟨.polynomial 19,[139, 7, 134, 128, 53, 125, 95],⟨areaIndex (4,6,7),true,(138299/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 14, 133, 119, 137, 115, 93],⟨areaIndex (4,8,9),true,(182241/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 27, 0, 145, 134, 29, 91],⟨areaIndex (3,7,8),true,(9287/62500)⟩⟩,
   .regular ⟨.polynomial 22,[166, 37, 151, 153, 15, 123, 103],⟨areaIndex (1,7,9),true,(21219/200000)⟩⟩, .regular ⟨.polynomial 47,[100, 59, 46],⟨areaIndex (1,2,3),false,(691001/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(691001/1000000)⟩, ⟨areaIndex (1,7,9),true,(21219/200000)⟩, ⟨areaIndex (3,7,8),true,(9287/62500)⟩,
   ⟨areaIndex (4,8,9),true,(182241/1000000)⟩, ⟨areaIndex (4,6,7),true,(138299/1000000)⟩, ⟨areaIndex (3,4,6),true,(54573/250000)⟩,
   ⟨areaIndex (4,7,8),true,(162529/1000000)⟩, ⟨areaIndex (2,5,8),true,(127733/1000000)⟩, ⟨areaIndex (2,3,4),true,(557/4000)⟩,
   ⟨areaIndex (1,4,8),true,(17331/125000)⟩, ⟨areaIndex (0,4,7),true,(3061/10000)⟩, ⟨areaIndex (0,3,7),true,(147917/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[60, 97, 88],⟨areaIndex (1,4,5),false,(862999/1000000)⟩⟩, .regular ⟨.polynomial 23,[150, 145, 6],⟨areaIndex (1,3,4),true,(101073/250000)⟩⟩,
   .regular ⟨.polynomial 25,[146, 141, 6],⟨areaIndex (1,4,7),true,(324299/1000000)⟩⟩, .regular ⟨.polynomial 27,[135, 130, 7],⟨areaIndex (2,4,6),true,(324299/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[136, 130, 10],⟨areaIndex (2,4,8),true,(348529/1000000)⟩⟩, .regular ⟨.polynomial 29,[124, 7, 119],⟨areaIndex (3,5,7),true,(5228/15625)⟩⟩,
   .regular ⟨.polynomial 36,[14],⟨areaIndex (2,4,5),false,(3443/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[112, 139, 17, 22, 169, 15],⟨areaIndex (2,3,7),true,(10143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[112, 123, 164, 165, 19, 40, 2],⟨areaIndex (3,7,8),true,(156441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[110, 141, 6, 23, 110],⟨areaIndex (1,2,7),false,(358583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,5, false⟩,[111, 142, 7, 24, 155, 143],⟨areaIndex (4,5,7),true,(174367/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,9, true⟩,[112, 143, 8, 25, 152, 60],⟨areaIndex (4,7,9),true,(138033/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(138033/1000000)⟩, ⟨areaIndex (4,5,7),true,(174367/500000)⟩, ⟨areaIndex (1,2,7),false,(358583/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(156441/1000000)⟩, ⟨areaIndex (2,3,7),true,(10143/100000)⟩, ⟨areaIndex (2,4,5),false,(3443/4000)⟩,
   ⟨areaIndex (3,5,7),true,(5228/15625)⟩, ⟨areaIndex (2,4,8),true,(348529/1000000)⟩, ⟨areaIndex (2,4,6),true,(324299/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(324299/1000000)⟩, ⟨areaIndex (1,3,4),true,(101073/250000)⟩, ⟨areaIndex (1,4,5),false,(862999/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[112, 142, 91, 49, 32, 138, 126],⟨areaIndex (6,7,8),true,(119901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[111, 18, 157, 162, 29, 166],⟨areaIndex (1,2,6),true,(20731/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[112, 19, 158, 163, 14, 61],⟨areaIndex (2,3,6),false,(495023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[109, 3, 16, 12, 40, 172, 66],⟨areaIndex (0,7,8),true,(21851/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[108, 126, 17, 36, 14, 137, 136],⟨areaIndex (3,4,7),true,(131353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[2, 134, 144, 9, 185, 184, 181],⟨areaIndex (0,1,7),true,(127943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 7, 30, 150, 152, 138, 36],⟨areaIndex (3,7,9),true,(122979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[12, 134, 26, 14, 119, 18],⟨areaIndex (1,5,8),false,(504147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 135, 27, 15, 154, 140, 38],⟨areaIndex (3,8,9),true,(205353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[110, 27, 147, 153, 154, 28],⟨areaIndex (2,5,7),true,(70519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[111, 28, 148, 154, 15, 106],⟨areaIndex (4,5,7),false,(62211/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[50, 137, 14, 142, 190, 188, 5],⟨areaIndex (0,1,8),true,(125169/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(125169/1000000)⟩, ⟨areaIndex (4,5,7),false,(62211/100000)⟩, ⟨areaIndex (2,5,7),true,(70519/500000)⟩,
   ⟨areaIndex (3,8,9),true,(205353/1000000)⟩, ⟨areaIndex (1,5,8),false,(504147/1000000)⟩, ⟨areaIndex (3,7,9),true,(122979/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127943/1000000)⟩, ⟨areaIndex (3,4,7),true,(131353/1000000)⟩, ⟨areaIndex (0,7,8),true,(21851/100000)⟩,
   ⟨areaIndex (2,3,6),false,(495023/1000000)⟩, ⟨areaIndex (1,2,6),true,(20731/100000)⟩, ⟨areaIndex (6,7,8),true,(119901/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[51, 138, 15, 143, 159, 2],⟨areaIndex (2,5,8),true,(127739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 139, 31, 140, 21, 155, 152],⟨areaIndex (2,6,8),true,(127577/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 181, 136],⟨areaIndex (0,8,9),true,(40451/100000)⟩⟩, .regular ⟨.polynomial 38,[13, 72, 1],⟨areaIndex (1,2,8),true,(443497/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[176, 29, 9],⟨areaIndex (1,3,9),true,(161037/500000)⟩⟩, .regular ⟨.polynomial 39,[168, 74, 16],⟨areaIndex (1,7,8),true,(321511/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[149, 21, 144],⟨areaIndex (3,5,7),true,(342441/1000000)⟩⟩, .regular ⟨.polynomial 41,[150, 10, 143],⟨areaIndex (3,5,9),true,(391353/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[199, 177, 197, 30, 129],⟨areaIndex (0,1,4),true,(43967/250000)⟩⟩, .regular ⟨.polynomial 52,[31, 170, 4, 42, 127],⟨areaIndex (1,3,8),true,(19549/50000)⟩⟩,
   .regular ⟨.polynomial 10,[187, 160, 6, 166, 123],⟨areaIndex (1,2,7),true,(97617/500000)⟩⟩, .regular ⟨.polynomial 43,[43, 13, 170, 167, 28],⟨areaIndex (2,3,7),true,(102369/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(102369/1000000)⟩, ⟨areaIndex (1,2,7),true,(97617/500000)⟩, ⟨areaIndex (1,3,8),true,(19549/50000)⟩,
   ⟨areaIndex (0,1,4),true,(43967/250000)⟩, ⟨areaIndex (3,5,9),true,(391353/1000000)⟩, ⟨areaIndex (3,5,7),true,(342441/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(321511/1000000)⟩, ⟨areaIndex (1,3,9),true,(161037/500000)⟩, ⟨areaIndex (1,2,8),true,(443497/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(40451/100000)⟩, ⟨areaIndex (2,6,8),true,(127577/1000000)⟩, ⟨areaIndex (2,5,8),true,(127739/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[169, 162, 168, 11, 125],⟨areaIndex (2,5,7),true,(141039/1000000)⟩⟩, .regular ⟨.polynomial 44,[199, 154, 195, 1, 22],⟨areaIndex (0,3,7),true,(149613/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 33, 195, 191, 143],⟨areaIndex (1,4,8),true,(7137/50000)⟩⟩, .regular ⟨.polynomial 45,[192, 159, 37, 88, 133],⟨areaIndex (2,3,4),true,(70683/500000)⟩⟩,
   .regular ⟨.polynomial 46,[175, 154, 3, 159, 67],⟨areaIndex (2,5,8),true,(6387/50000)⟩⟩, .regular ⟨.polynomial 16,[38, 167, 11, 173, 31],⟨areaIndex (4,7,8),true,(167493/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 127, 8, 154, 179],⟨areaIndex (3,5,8),false,(10161/31250)⟩⟩, .regular ⟨.polynomial 18,[41, 173, 187, 178, 192, 176, 143],⟨areaIndex (3,4,6),true,(219899/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[188, 7, 183, 177, 41, 174, 144],⟨areaIndex (4,6,7),true,(69481/500000)⟩⟩, .regular ⟨.polynomial 53,[43, 170, 165, 10, 16, 177, 139],⟨areaIndex (2,3,7),true,(51517/500000)⟩⟩,
   .regular ⟨.polynomial 22,[214, 34, 199, 201, 13, 171, 151],⟨areaIndex (1,7,9),true,(53163/500000)⟩⟩, .regular ⟨.polynomial 47,[148, 45, 94],⟨areaIndex (1,2,3),false,(67759/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(67759/100000)⟩, ⟨areaIndex (1,7,9),true,(53163/500000)⟩, ⟨areaIndex (2,3,7),true,(51517/500000)⟩,
   ⟨areaIndex (4,6,7),true,(69481/500000)⟩, ⟨areaIndex (3,4,6),true,(219899/1000000)⟩, ⟨areaIndex (3,5,8),false,(10161/31250)⟩,
   ⟨areaIndex (4,7,8),true,(167493/1000000)⟩, ⟨areaIndex (2,5,8),true,(6387/50000)⟩, ⟨areaIndex (2,3,4),true,(70683/500000)⟩,
   ⟨areaIndex (1,4,8),true,(7137/50000)⟩, ⟨areaIndex (0,3,7),true,(149613/1000000)⟩, ⟨areaIndex (2,5,7),true,(141039/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[46, 145, 136],⟨areaIndex (1,4,5),false,(212397/250000)⟩⟩, .regular ⟨.polynomial 23,[198, 193, 5],⟨areaIndex (1,3,4),true,(405899/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[198, 3, 31],⟨areaIndex (1,3,9),true,(64461/200000)⟩⟩, .regular ⟨.polynomial 25,[195, 190, 6],⟨areaIndex (1,4,7),true,(162481/500000)⟩⟩,
   .regular ⟨.polynomial 27,[184, 179, 7],⟨areaIndex (2,4,6),true,(162481/500000)⟩⟩, .regular ⟨.polynomial 28,[185, 179, 11],⟨areaIndex (2,4,8),true,(353493/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[169, 12, 168],⟨areaIndex (4,5,7),true,(353493/1000000)⟩⟩, .regular ⟨.polynomial 36,[15],⟨areaIndex (2,4,5),false,(429317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[160, 171, 212, 213, 18, 39, 25],⟨areaIndex (3,7,8),true,(79421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[158, 4, 201, 43, 198, 106],⟨areaIndex (4,6,9),true,(76599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[159, 190, 6, 23, 159],⟨areaIndex (1,2,7),false,(2237/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,4,9, true⟩,[160, 191, 7, 24, 200, 108],⟨areaIndex (4,7,9),true,(27629/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(27629/200000)⟩, ⟨areaIndex (1,2,7),false,(2237/6250)⟩, ⟨areaIndex (4,6,9),true,(76599/250000)⟩,
   ⟨areaIndex (3,7,8),true,(79421/500000)⟩, ⟨areaIndex (2,4,5),false,(429317/500000)⟩, ⟨areaIndex (4,5,7),true,(353493/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(353493/1000000)⟩, ⟨areaIndex (2,4,6),true,(162481/500000)⟩, ⟨areaIndex (1,4,7),true,(162481/500000)⟩,
   ⟨areaIndex (1,3,9),true,(64461/200000)⟩, ⟨areaIndex (1,3,4),true,(405899/1000000)⟩, ⟨areaIndex (1,4,5),false,(212397/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[160, 190, 139, 46, 30, 186, 174],⟨areaIndex (6,7,8),true,(12039/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[159, 17, 205, 210, 10, 202],⟨areaIndex (1,6,9),true,(37021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[160, 18, 206, 211, 14, 109],⟨areaIndex (2,3,6),false,(486497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[157, 5, 1, 207, 24, 200],⟨areaIndex (1,6,8),true,(13669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[158, 4, 17, 12, 40, 221, 37],⟨areaIndex (0,7,8),true,(110017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[157, 175, 18, 35, 15, 186, 185],⟨areaIndex (3,4,7),true,(131551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 183, 193, 20, 234, 233, 230],⟨areaIndex (0,1,7),true,(32139/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[4, 184, 194, 21, 229, 225],⟨areaIndex (0,3,7),true,(152363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 13, 31, 200, 202, 188, 36],⟨areaIndex (3,7,9),true,(25063/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[13, 184, 28, 15, 169, 20],⟨areaIndex (1,5,8),false,(122959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 185, 29, 16, 204, 190, 38],⟨areaIndex (3,8,9),true,(215829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[160, 29, 197, 203, 119, 194, 28],⟨areaIndex (3,5,7),false,(1271/2000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(1271/2000)⟩, ⟨areaIndex (3,8,9),true,(215829/1000000)⟩, ⟨areaIndex (1,5,8),false,(122959/250000)⟩,
   ⟨areaIndex (3,7,9),true,(25063/200000)⟩, ⟨areaIndex (0,3,7),true,(152363/1000000)⟩, ⟨areaIndex (0,1,7),true,(32139/250000)⟩,
   ⟨areaIndex (3,4,7),true,(131551/1000000)⟩, ⟨areaIndex (0,7,8),true,(110017/500000)⟩, ⟨areaIndex (1,6,8),true,(13669/125000)⟩,
   ⟨areaIndex (2,3,6),false,(486497/1000000)⟩, ⟨areaIndex (1,6,9),true,(37021/200000)⟩, ⟨areaIndex (6,7,8),true,(12039/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[161, 30, 198, 204, 16, 156],⟨areaIndex (4,5,7),false,(7759/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 187, 16, 192, 240, 238, 6],⟨areaIndex (0,1,8),true,(62711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 188, 17, 193, 209, 37],⟨areaIndex (2,5,8),true,(128389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 189, 33, 190, 22, 205, 202],⟨areaIndex (2,6,8),true,(127753/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 231, 186],⟨areaIndex (0,8,9),true,(203017/500000)⟩⟩, .regular ⟨.polynomial 38,[63, 13, 1],⟨areaIndex (1,2,8),true,(88883/200000)⟩⟩,
   .regular ⟨.polynomial 50,[226, 31, 9],⟨areaIndex (1,3,9),true,(324641/1000000)⟩⟩, .regular ⟨.polynomial 39,[218, 15, 18],⟨areaIndex (1,7,8),true,(161371/500000)⟩⟩,
   .regular ⟨.polynomial 51,[199, 23, 194],⟨areaIndex (3,5,7),true,(172421/500000)⟩⟩, .regular ⟨.polynomial 41,[200, 10, 193],⟨areaIndex (3,5,9),true,(401829/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[249, 227, 247, 32, 179],⟨areaIndex (0,1,4),true,(176019/1000000)⟩⟩, .regular ⟨.polynomial 5,[232, 224, 4, 227, 181],⟨areaIndex (1,6,9),true,(185531/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(185531/1000000)⟩, ⟨areaIndex (0,1,4),true,(176019/1000000)⟩, ⟨areaIndex (3,5,9),true,(401829/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(172421/500000)⟩, ⟨areaIndex (1,7,8),true,(161371/500000)⟩, ⟨areaIndex (1,3,9),true,(324641/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(88883/200000)⟩, ⟨areaIndex (0,8,9),true,(203017/500000)⟩, ⟨areaIndex (2,6,8),true,(127753/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(128389/1000000)⟩, ⟨areaIndex (0,1,8),true,(62711/500000)⟩, ⟨areaIndex (4,5,7),false,(7759/12500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[34, 221, 5, 45, 178],⟨areaIndex (1,3,8),true,(78869/200000)⟩⟩, .regular ⟨.polynomial 6,[229, 222, 46, 1, 179],⟨areaIndex (1,6,8),true,(4377/40000)⟩⟩,
   .regular ⟨.polynomial 10,[239, 212, 8, 218, 175],⟨areaIndex (1,2,7),true,(3053/15625)⟩⟩, .regular ⟨.polynomial 11,[220, 213, 219, 12, 176],⟨areaIndex (2,5,7),true,(141151/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 34, 245, 241, 193],⟨areaIndex (1,4,8),true,(143791/1000000)⟩⟩, .regular ⟨.polynomial 45,[242, 209, 39, 138, 183],⟨areaIndex (2,3,4),true,(141619/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[225, 204, 2, 209, 18],⟨areaIndex (2,5,8),true,(64203/500000)⟩⟩, .regular ⟨.polynomial 16,[39, 217, 11, 223, 32],⟨areaIndex (4,7,8),true,(33659/200000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 177, 7, 204, 229],⟨areaIndex (3,5,8),false,(157741/500000)⟩⟩, .regular ⟨.polynomial 18,[43, 223, 237, 228, 242, 226, 193],⟨areaIndex (3,4,6),true,(55023/250000)⟩⟩,
   .regular ⟨.polynomial 19,[238, 6, 233, 227, 42, 224, 194],⟨areaIndex (4,6,7),true,(27811/200000)⟩⟩, .regular ⟨.polynomial 53,[45, 220, 215, 8, 16, 227, 189],⟨areaIndex (2,3,7),true,(103519/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(103519/1000000)⟩, ⟨areaIndex (4,6,7),true,(27811/200000)⟩, ⟨areaIndex (3,4,6),true,(55023/250000)⟩,
   ⟨areaIndex (3,5,8),false,(157741/500000)⟩, ⟨areaIndex (4,7,8),true,(33659/200000)⟩, ⟨areaIndex (2,5,8),true,(64203/500000)⟩,
   ⟨areaIndex (2,3,4),true,(141619/1000000)⟩, ⟨areaIndex (1,4,8),true,(143791/1000000)⟩, ⟨areaIndex (2,5,7),true,(141151/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3053/15625)⟩, ⟨areaIndex (1,6,8),true,(4377/40000)⟩, ⟨areaIndex (1,3,8),true,(78869/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[264, 36, 249, 251, 13, 221, 201],⟨areaIndex (1,7,9),true,(53177/500000)⟩⟩, .regular ⟨.polynomial 47,[198, 47, 144],⟨areaIndex (1,2,3),false,(675983/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 195, 186],⟨areaIndex (1,4,5),false,(847981/1000000)⟩⟩, .regular ⟨.polynomial 23,[248, 243, 5],⟨areaIndex (1,3,4),true,(101523/250000)⟩⟩,
   .regular ⟨.polynomial 24,[248, 3, 31],⟨areaIndex (1,3,9),true,(324669/1000000)⟩⟩, .regular ⟨.polynomial 25,[245, 240, 6],⟨areaIndex (1,4,7),true,(65011/200000)⟩⟩,
   .regular ⟨.polynomial 26,[241, 16, 41],⟨areaIndex (1,7,8),true,(64563/200000)⟩⟩, .regular ⟨.polynomial 27,[235, 230, 8],⟨areaIndex (2,4,6),true,(65011/200000)⟩⟩,
   .regular ⟨.polynomial 28,[236, 230, 12],⟨areaIndex (2,4,8),true,(70859/200000)⟩⟩, .regular ⟨.polynomial 54,[220, 13, 219],⟨areaIndex (4,5,7),true,(70859/200000)⟩⟩,
   .regular ⟨.polynomial 36,[16],⟨areaIndex (2,4,5),false,(858381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[211, 222, 263, 264, 39, 41, 26],⟨areaIndex (3,7,8),true,(15961/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15961/100000)⟩, ⟨areaIndex (2,4,5),false,(858381/1000000)⟩, ⟨areaIndex (4,5,7),true,(70859/200000)⟩,
   ⟨areaIndex (2,4,8),true,(70859/200000)⟩, ⟨areaIndex (2,4,6),true,(65011/200000)⟩, ⟨areaIndex (1,7,8),true,(64563/200000)⟩,
   ⟨areaIndex (1,4,7),true,(65011/200000)⟩, ⟨areaIndex (1,3,9),true,(324669/1000000)⟩, ⟨areaIndex (1,3,4),true,(101523/250000)⟩,
   ⟨areaIndex (1,4,5),false,(847981/1000000)⟩, ⟨areaIndex (1,2,3),false,(675983/1000000)⟩, ⟨areaIndex (1,7,9),true,(53177/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[209, 4, 252, 94, 249, 157],⟨areaIndex (4,6,9),true,(306479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[210, 241, 7, 22, 210],⟨areaIndex (1,2,7),false,(357827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,9, true⟩,[211, 242, 8, 23, 251, 159],⟨areaIndex (4,7,9),true,(138161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[211, 241, 190, 97, 8, 237, 225],⟨areaIndex (6,7,8),true,(60273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[210, 18, 256, 261, 11, 253],⟨areaIndex (1,6,9),true,(2899/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[211, 19, 257, 262, 15, 160],⟨areaIndex (2,3,6),false,(19419/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[208, 5, 1, 258, 25, 251],⟨areaIndex (1,6,8),true,(5483/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[209, 4, 18, 13, 41, 272, 38],⟨areaIndex (0,7,8),true,(220707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[208, 226, 19, 13, 16, 237, 236],⟨areaIndex (3,4,7),true,(5263/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 234, 244, 21, 285, 284, 281],⟨areaIndex (0,1,7),true,(128631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[4, 235, 245, 22, 280, 276],⟨areaIndex (0,3,7),true,(19097/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 13, 31, 251, 253, 239, 37],⟨areaIndex (3,7,9),true,(126459/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126459/1000000)⟩, ⟨areaIndex (0,3,7),true,(19097/125000)⟩, ⟨areaIndex (0,1,7),true,(128631/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5263/40000)⟩, ⟨areaIndex (0,7,8),true,(220707/1000000)⟩, ⟨areaIndex (1,6,8),true,(5483/50000)⟩,
   ⟨areaIndex (2,3,6),false,(19419/40000)⟩, ⟨areaIndex (1,6,9),true,(2899/15625)⟩, ⟨areaIndex (6,7,8),true,(60273/500000)⟩,
   ⟨areaIndex (4,7,9),true,(138161/1000000)⟩, ⟨areaIndex (1,2,7),false,(357827/1000000)⟩, ⟨areaIndex (4,6,9),true,(306479/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[13, 235, 29, 15, 220, 21],⟨areaIndex (1,5,8),false,(61271/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 236, 30, 16, 255, 241, 39],⟨areaIndex (3,8,9),true,(55117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[211, 30, 248, 254, 255, 31],⟨areaIndex (2,5,7),true,(141153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[212, 31, 249, 255, 171, 246, 30],⟨areaIndex (3,5,7),false,(7923/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[213, 32, 250, 256, 17, 208],⟨areaIndex (4,5,7),false,(310277/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 239, 17, 244, 292, 290, 7],⟨areaIndex (0,1,8),true,(62759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 240, 18, 245, 261, 3],⟨areaIndex (2,5,8),true,(64371/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 241, 35, 242, 23, 257, 254],⟨areaIndex (2,6,8),true,(127777/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 283, 238],⟨areaIndex (0,8,9),true,(406707/1000000)⟩⟩, .regular ⟨.polynomial 38,[115, 14, 1],⟨areaIndex (1,2,8),true,(444747/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[278, 33, 10],⟨areaIndex (1,3,9),true,(325813/1000000)⟩⟩, .regular ⟨.polynomial 39,[270, 16, 19],⟨areaIndex (1,7,8),true,(161603/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(161603/500000)⟩, ⟨areaIndex (1,3,9),true,(325813/1000000)⟩, ⟨areaIndex (1,2,8),true,(444747/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(406707/1000000)⟩, ⟨areaIndex (2,6,8),true,(127777/1000000)⟩, ⟨areaIndex (2,5,8),true,(64371/500000)⟩,
   ⟨areaIndex (0,1,8),true,(62759/500000)⟩, ⟨areaIndex (4,5,7),false,(310277/500000)⟩, ⟨areaIndex (3,5,7),false,(7923/12500)⟩,
   ⟨areaIndex (2,5,7),true,(141153/1000000)⟩, ⟨areaIndex (3,8,9),true,(55117/250000)⟩, ⟨areaIndex (1,5,8),false,(61271/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 51,[251, 24, 246],⟨areaIndex (3,5,7),true,(34561/100000)⟩⟩, .regular ⟨.polynomial 41,[252, 11, 245],⟨areaIndex (3,5,9),true,(101617/250000)⟩⟩,
   .regular ⟨.polynomial 42,[301, 279, 299, 34, 231],⟨areaIndex (0,1,4),true,(176037/1000000)⟩⟩, .regular ⟨.polynomial 5,[284, 276, 4, 279, 233],⟨areaIndex (1,6,9),true,(11609/62500)⟩⟩,
   .regular ⟨.polynomial 52,[36, 273, 5, 47, 230],⟨areaIndex (1,3,8),true,(395119/1000000)⟩⟩, .regular ⟨.polynomial 6,[281, 274, 48, 1, 231],⟨areaIndex (1,6,8),true,(1714/15625)⟩⟩,
   .regular ⟨.polynomial 10,[291, 264, 8, 270, 227],⟨areaIndex (1,2,7),true,(195449/1000000)⟩⟩, .regular ⟨.polynomial 11,[272, 265, 271, 12, 228],⟨areaIndex (2,5,7),true,(141211/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 35, 297, 293, 245],⟨areaIndex (1,4,8),true,(143959/1000000)⟩⟩, .regular ⟨.polynomial 45,[294, 261, 41, 190, 235],⟨areaIndex (2,3,4),true,(2833/20000)⟩⟩,
   .regular ⟨.polynomial 46,[277, 256, 2, 261, 18],⟨areaIndex (2,5,8),true,(128751/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 269, 11, 275, 33],⟨areaIndex (4,7,8),true,(42121/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(42121/250000)⟩, ⟨areaIndex (2,5,8),true,(128751/1000000)⟩, ⟨areaIndex (2,3,4),true,(2833/20000)⟩,
   ⟨areaIndex (1,4,8),true,(143959/1000000)⟩, ⟨areaIndex (2,5,7),true,(141211/1000000)⟩, ⟨areaIndex (1,2,7),true,(195449/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(1714/15625)⟩, ⟨areaIndex (1,3,8),true,(395119/1000000)⟩, ⟨areaIndex (1,6,9),true,(11609/62500)⟩,
   ⟨areaIndex (0,1,4),true,(176037/1000000)⟩, ⟨areaIndex (3,5,9),true,(101617/250000)⟩, ⟨areaIndex (3,5,7),true,(34561/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[23, 229, 7, 256, 281],⟨areaIndex (3,5,8),false,(314129/1000000)⟩⟩, .regular ⟨.polynomial 18,[45, 275, 289, 280, 294, 278, 245],⟨areaIndex (3,4,6),true,(44023/200000)⟩⟩,
   .regular ⟨.polynomial 19,[290, 6, 285, 279, 44, 276, 246],⟨areaIndex (4,6,7),true,(139073/1000000)⟩⟩, .regular ⟨.polynomial 53,[47, 272, 267, 8, 16, 279, 241],⟨areaIndex (2,3,7),true,(51839/500000)⟩⟩,
   .regular ⟨.polynomial 22,[316, 37, 301, 303, 13, 273, 253],⟨areaIndex (1,7,9),true,(106357/1000000)⟩⟩, .regular ⟨.polynomial 47,[250, 49, 196],⟨areaIndex (1,2,3),false,(67579/100000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 247, 238],⟨areaIndex (1,4,5),false,(211947/250000)⟩⟩, .regular ⟨.polynomial 23,[300, 295, 5],⟨areaIndex (1,3,4),true,(81223/200000)⟩⟩,
   .regular ⟨.polynomial 24,[300, 3, 32],⟨areaIndex (1,3,9),true,(40727/125000)⟩⟩, .regular ⟨.polynomial 25,[297, 292, 6],⟨areaIndex (1,4,7),true,(325073/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[293, 16, 42],⟨areaIndex (1,7,8),true,(161621/500000)⟩⟩, .regular ⟨.polynomial 27,[287, 282, 8],⟨areaIndex (2,4,6),true,(325073/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(325073/1000000)⟩, ⟨areaIndex (1,7,8),true,(161621/500000)⟩, ⟨areaIndex (1,4,7),true,(325073/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40727/125000)⟩, ⟨areaIndex (1,3,4),true,(81223/200000)⟩, ⟨areaIndex (1,4,5),false,(211947/250000)⟩,
   ⟨areaIndex (1,2,3),false,(67579/100000)⟩, ⟨areaIndex (1,7,9),true,(106357/1000000)⟩, ⟨areaIndex (2,3,7),true,(51839/500000)⟩,
   ⟨areaIndex (4,6,7),true,(139073/1000000)⟩, ⟨areaIndex (3,4,6),true,(44023/200000)⟩, ⟨areaIndex (3,5,8),false,(314129/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[288, 282, 12],⟨areaIndex (2,4,8),true,(88621/250000)⟩⟩, .regular ⟨.polynomial 54,[272, 13, 271],⟨areaIndex (4,5,7),true,(88621/250000)⟩⟩,
   .regular ⟨.polynomial 36,[16],⟨areaIndex (2,4,5),false,(17167/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[263, 274, 315, 316, 40, 42, 26],⟨areaIndex (3,7,8),true,(15977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[261, 4, 304, 146, 301, 209],⟨areaIndex (4,6,9),true,(61299/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[262, 293, 7, 22, 262],⟨areaIndex (1,2,7),false,(357809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,4,9, true⟩,[263, 294, 8, 23, 303, 211],⟨areaIndex (4,7,9),true,(34541/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[263, 293, 242, 149, 8, 289, 277],⟨areaIndex (6,7,8),true,(120597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[262, 18, 308, 313, 11, 305],⟨areaIndex (1,6,9),true,(37149/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[263, 19, 309, 314, 15, 212],⟨areaIndex (2,3,6),false,(485353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[260, 5, 1, 310, 25, 303],⟨areaIndex (1,6,8),true,(54867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[261, 4, 18, 13, 41, 324, 38],⟨areaIndex (0,7,8),true,(220993/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(220993/1000000)⟩, ⟨areaIndex (1,6,8),true,(54867/500000)⟩, ⟨areaIndex (2,3,6),false,(485353/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(37149/200000)⟩, ⟨areaIndex (6,7,8),true,(120597/1000000)⟩, ⟨areaIndex (4,7,9),true,(34541/250000)⟩,
   ⟨areaIndex (1,2,7),false,(357809/1000000)⟩, ⟨areaIndex (4,6,9),true,(61299/200000)⟩, ⟨areaIndex (3,7,8),true,(15977/100000)⟩,
   ⟨areaIndex (2,4,5),false,(17167/20000)⟩, ⟨areaIndex (4,5,7),true,(88621/250000)⟩, ⟨areaIndex (2,4,8),true,(88621/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[260, 278, 19, 13, 16, 289, 288],⟨areaIndex (3,4,7),true,(131577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 286, 296, 21, 337, 336, 333],⟨areaIndex (0,1,7),true,(402/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[4, 287, 297, 22, 332, 328],⟨areaIndex (0,3,7),true,(30569/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 13, 31, 303, 305, 291, 37],⟨areaIndex (3,7,9),true,(126963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[13, 287, 29, 15, 272, 21],⟨areaIndex (1,5,8),false,(122469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 288, 30, 16, 307, 293, 39],⟨areaIndex (3,8,9),true,(27807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[263, 30, 300, 306, 307, 31],⟨areaIndex (2,5,7),true,(141213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[264, 31, 301, 307, 223, 298, 30],⟨areaIndex (3,5,7),false,(79201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[265, 32, 302, 308, 17, 260],⟨areaIndex (4,5,7),false,(620533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 291, 17, 296, 344, 342, 7],⟨areaIndex (0,1,8),true,(125531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 292, 18, 297, 313, 3],⟨areaIndex (2,5,8),true,(64399/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 293, 35, 294, 23, 309, 306],⟨areaIndex (2,6,8),true,(127781/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(127781/1000000)⟩, ⟨areaIndex (2,5,8),true,(64399/500000)⟩, ⟨areaIndex (0,1,8),true,(125531/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(620533/1000000)⟩, ⟨areaIndex (3,5,7),false,(79201/125000)⟩, ⟨areaIndex (2,5,7),true,(141213/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(27807/125000)⟩, ⟨areaIndex (1,5,8),false,(122469/250000)⟩, ⟨areaIndex (3,7,9),true,(126963/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(30569/200000)⟩, ⟨areaIndex (0,1,7),true,(402/3125)⟩, ⟨areaIndex (3,4,7),true,(131577/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[12, 335, 290],⟨areaIndex (0,8,9),true,(406993/1000000)⟩⟩, .regular ⟨.polynomial 38,[167, 14, 1],⟨areaIndex (1,2,8),true,(17793/40000)⟩⟩,
   .regular ⟨.polynomial 50,[330, 33, 10],⟨areaIndex (1,3,9),true,(4079/12500)⟩⟩, .regular ⟨.polynomial 39,[322, 16, 19],⟨areaIndex (1,7,8),true,(323331/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[303, 24, 298],⟨areaIndex (3,5,7),true,(34577/100000)⟩⟩, .regular ⟨.polynomial 41,[304, 11, 297],⟨areaIndex (3,5,9),true,(51057/125000)⟩⟩,
   .regular ⟨.polynomial 42,[353, 331, 351, 34, 283],⟨areaIndex (0,1,4),true,(176039/1000000)⟩⟩, .regular ⟨.polynomial 5,[336, 328, 4, 331, 285],⟨areaIndex (1,6,9),true,(46459/250000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 325, 5, 47, 282],⟨areaIndex (1,3,8),true,(98823/250000)⟩⟩, .regular ⟨.polynomial 6,[333, 326, 48, 1, 283],⟨areaIndex (1,6,8),true,(439/4000)⟩⟩,
   .regular ⟨.polynomial 10,[343, 316, 8, 322, 279],⟨areaIndex (1,2,7),true,(97731/500000)⟩⟩, .regular ⟨.polynomial 11,[324, 317, 323, 12, 280],⟨areaIndex (2,5,7),true,(141221/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(141221/1000000)⟩, ⟨areaIndex (1,2,7),true,(97731/500000)⟩, ⟨areaIndex (1,6,8),true,(439/4000)⟩,
   ⟨areaIndex (1,3,8),true,(98823/250000)⟩, ⟨areaIndex (1,6,9),true,(46459/250000)⟩, ⟨areaIndex (0,1,4),true,(176039/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(51057/125000)⟩, ⟨areaIndex (3,5,7),true,(34577/100000)⟩, ⟨areaIndex (1,7,8),true,(323331/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(4079/12500)⟩, ⟨areaIndex (1,2,8),true,(17793/40000)⟩, ⟨areaIndex (0,8,9),true,(406993/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 13,[5, 35, 349, 345, 297],⟨areaIndex (1,4,8),true,(143997/1000000)⟩⟩, .regular ⟨.polynomial 45,[346, 313, 41, 242, 287],⟨areaIndex (2,3,4),true,(141653/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[329, 308, 2, 313, 18],⟨areaIndex (2,5,8),true,(128799/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 321, 11, 327, 33],⟨areaIndex (4,7,8),true,(16853/100000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 281, 7, 308, 333],⟨areaIndex (3,5,8),false,(313887/1000000)⟩⟩, .regular ⟨.polynomial 18,[45, 327, 341, 332, 346, 330, 297],⟨areaIndex (3,4,6),true,(110059/500000)⟩⟩,
   .regular ⟨.polynomial 19,[342, 6, 337, 331, 44, 328, 298],⟨areaIndex (4,6,7),true,(139077/1000000)⟩⟩, .regular ⟨.polynomial 53,[47, 324, 319, 8, 16, 331, 293],⟨areaIndex (2,3,7),true,(51869/500000)⟩⟩,
   .regular ⟨.polynomial 22,[368, 37, 353, 355, 13, 325, 305],⟨areaIndex (1,7,9),true,(53179/500000)⟩⟩, .regular ⟨.polynomial 47,[302, 49, 248],⟨areaIndex (1,2,3),false,(675767/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 299, 290],⟨areaIndex (1,4,5),false,(169553/200000)⟩⟩, .regular ⟨.polynomial 23,[352, 347, 5],⟨areaIndex (1,3,4),true,(203059/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(203059/500000)⟩, ⟨areaIndex (1,4,5),false,(169553/200000)⟩, ⟨areaIndex (1,2,3),false,(675767/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(53179/500000)⟩, ⟨areaIndex (2,3,7),true,(51869/500000)⟩, ⟨areaIndex (4,6,7),true,(139077/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(110059/500000)⟩, ⟨areaIndex (3,5,8),false,(313887/1000000)⟩, ⟨areaIndex (4,7,8),true,(16853/100000)⟩,
   ⟨areaIndex (2,5,8),true,(128799/1000000)⟩, ⟨areaIndex (2,3,4),true,(141653/1000000)⟩, ⟨areaIndex (1,4,8),true,(143997/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[352, 3, 32],⟨areaIndex (1,3,9),true,(326321/1000000)⟩⟩, .regular ⟨.polynomial 25,[349, 344, 6],⟨areaIndex (1,4,7),true,(325077/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[345, 16, 42],⟨areaIndex (1,7,8),true,(323347/1000000)⟩⟩, .regular ⟨.polynomial 27,[339, 334, 8],⟨areaIndex (2,4,6),true,(325077/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[340, 334, 12],⟨areaIndex (2,4,8),true,(35453/100000)⟩⟩, .regular ⟨.polynomial 54,[324, 13, 323],⟨areaIndex (4,5,7),true,(35453/100000)⟩⟩,
   .regular ⟨.polynomial 36,[16],⟨areaIndex (2,4,5),false,(858347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[315, 326, 367, 368, 40, 42, 26],⟨areaIndex (3,7,8),true,(159799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,1,2, true⟩,[313, 4, 356, 198, 313],⟨areaIndex (1,2,6),false,(71561/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,9, true⟩,[314, 5, 357, 199, 354, 262],⟨areaIndex (4,6,9),true,(306499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,2, true⟩,[315, 346, 8, 23, 315],⟨areaIndex (1,2,7),false,(71561/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[315, 345, 294, 201, 8, 341, 329],⟨areaIndex (6,7,8),true,(12061/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(12061/100000)⟩, ⟨areaIndex (1,2,7),false,(71561/200000)⟩, ⟨areaIndex (4,6,9),true,(306499/1000000)⟩,
   ⟨areaIndex (1,2,6),false,(71561/200000)⟩, ⟨areaIndex (3,7,8),true,(159799/1000000)⟩, ⟨areaIndex (2,4,5),false,(858347/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(35453/100000)⟩, ⟨areaIndex (2,4,8),true,(35453/100000)⟩, ⟨areaIndex (2,4,6),true,(325077/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(323347/1000000)⟩, ⟨areaIndex (1,4,7),true,(325077/1000000)⟩, ⟨areaIndex (1,3,9),true,(326321/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[314, 18, 360, 365, 11, 357],⟨areaIndex (1,6,9),true,(185837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[315, 19, 361, 366, 15, 264],⟨areaIndex (2,3,6),false,(242669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,2,4, true⟩,[316, 20, 362, 367, 319, 24],⟨areaIndex (2,4,6),false,(9349/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[313, 5, 2, 363, 41, 376, 38],⟨areaIndex (0,6,8),true,(14009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[314, 6, 3, 364, 27, 357],⟨areaIndex (1,6,8),true,(54879/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[313, 331, 20, 14, 17, 342, 341],⟨areaIndex (3,4,7),true,(65789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[4, 339, 349, 22, 384, 380],⟨areaIndex (0,3,7),true,(152861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 13, 31, 355, 357, 343, 37],⟨areaIndex (3,7,9),true,(63589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[13, 339, 29, 15, 324, 21],⟨areaIndex (1,5,8),false,(244909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 340, 30, 16, 359, 345, 39],⟨areaIndex (3,8,9),true,(44659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[315, 30, 352, 358, 274, 349, 29],⟨areaIndex (3,5,7),false,(316783/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 341, 15, 346, 362, 35],⟨areaIndex (2,5,8),true,(16101/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16101/125000)⟩, ⟨areaIndex (3,5,7),false,(316783/500000)⟩, ⟨areaIndex (3,8,9),true,(44659/200000)⟩,
   ⟨areaIndex (1,5,8),false,(244909/500000)⟩, ⟨areaIndex (3,7,9),true,(63589/500000)⟩, ⟨areaIndex (0,3,7),true,(152861/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65789/500000)⟩, ⟨areaIndex (1,6,8),true,(54879/500000)⟩, ⟨areaIndex (0,6,8),true,(14009/100000)⟩,
   ⟨areaIndex (2,4,6),false,(9349/20000)⟩, ⟨areaIndex (2,3,6),false,(242669/500000)⟩, ⟨areaIndex (1,6,9),true,(185837/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 55 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [24, 336] ⟨areaIndex (0,3,4),true,(54987/250000)⟩, .regular ⟨.polynomial 37,[389, 9, 49],⟨areaIndex (0,2,8),true,(360871/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[378, 29, 6],⟨areaIndex (1,3,9),true,(40817/125000)⟩⟩, .regular ⟨.polynomial 39,[370, 10, 15],⟨areaIndex (1,7,8),true,(40421/125000)⟩⟩,
   .regular ⟨.polynomial 51,[351, 20, 346],⟨areaIndex (3,5,7),true,(345799/1000000)⟩⟩, .regular ⟨.polynomial 41,[352, 7, 345],⟨areaIndex (3,5,9),true,(81859/200000)⟩⟩,
   .regular ⟨.polynomial 56,[396, 391, 4, 5, 339],⟨areaIndex (0,3,8),true,(163247/1000000)⟩⟩, .regular ⟨.polynomial 5,[384, 376, 4, 379, 333],⟨areaIndex (1,6,9),true,(46469/250000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 373, 5, 43, 330],⟨areaIndex (1,3,8),true,(197673/500000)⟩⟩, .regular ⟨.polynomial 6,[381, 374, 44, 1, 331],⟨areaIndex (1,6,8),true,(21953/200000)⟩⟩,
   .regular ⟨.polynomial 11,[371, 364, 370, 10, 327],⟨areaIndex (2,5,7),true,(70611/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 30, 396, 392, 344],⟨areaIndex (1,4,8),true,(72003/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(72003/500000)⟩, ⟨areaIndex (2,5,7),true,(70611/500000)⟩, ⟨areaIndex (1,6,8),true,(21953/200000)⟩,
   ⟨areaIndex (1,3,8),true,(197673/500000)⟩, ⟨areaIndex (1,6,9),true,(46469/250000)⟩, ⟨areaIndex (0,3,8),true,(163247/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(81859/200000)⟩, ⟨areaIndex (3,5,7),true,(345799/1000000)⟩, ⟨areaIndex (1,7,8),true,(40421/125000)⟩,
   ⟨areaIndex (1,3,9),true,(40817/125000)⟩, ⟨areaIndex (0,2,8),true,(360871/1000000)⟩, ⟨areaIndex (0,3,4),true,(54987/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[393, 360, 36, 289, 334],⟨areaIndex (2,3,4),true,(70827/500000)⟩⟩, .regular ⟨.polynomial 16,[35, 367, 9, 373, 26],⟨areaIndex (4,7,8),true,(84271/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 327, 5, 354, 379],⟨areaIndex (3,5,8),false,(313837/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 399, 362],⟨areaIndex (0,3,5),true,(94393/250000)⟩⟩,
   .regular ⟨.polynomial 47,[345, 40, 291],⟨areaIndex (1,2,3),false,(168941/250000)⟩⟩, .regular ⟨.polynomial 26,[384, 7, 29],⟨areaIndex (1,7,8),true,(2587/8000)⟩⟩,
   .regular ⟨.polynomial 58,[379, 27, 376],⟨areaIndex (4,5,6),true,(6391/20000)⟩⟩, .regular ⟨.polynomial 28,[379, 373, 5],⟨areaIndex (2,4,8),true,(177271/500000)⟩⟩,
   .regular ⟨.polynomial 54,[363, 6, 362],⟨areaIndex (4,5,7),true,(177271/500000)⟩⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(429173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[354, 365, 406, 407, 27, 28, 17],⟨areaIndex (3,7,8),true,(31961/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[351, 381, 330, 237, 5, 377, 365],⟨areaIndex (6,7,8),true,(120613/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(120613/1000000)⟩, ⟨areaIndex (3,7,8),true,(31961/200000)⟩, ⟨areaIndex (2,4,5),false,(429173/500000)⟩,
   ⟨areaIndex (4,5,7),true,(177271/500000)⟩, ⟨areaIndex (2,4,8),true,(177271/500000)⟩, ⟨areaIndex (4,5,6),true,(6391/20000)⟩,
   ⟨areaIndex (1,7,8),true,(2587/8000)⟩, ⟨areaIndex (1,2,3),false,(168941/250000)⟩, ⟨areaIndex (0,3,5),true,(94393/250000)⟩,
   ⟨areaIndex (3,5,8),false,(313837/1000000)⟩, ⟨areaIndex (4,7,8),true,(84271/500000)⟩, ⟨areaIndex (2,3,4),true,(70827/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[350, 54, 396, 401, 417, 8, 335],⟨areaIndex (0,5,6),true,(183867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,2,3, true⟩,[351, 55, 397, 402, 8, 300],⟨areaIndex (2,3,6),false,(60667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[348, 40, 18, 398, 14, 391],⟨areaIndex (1,6,8),true,(109767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 6, 16, 387, 389, 375, 21],⟨areaIndex (3,7,9),true,(127269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 371, 28, 8, 390, 376, 22],⟨areaIndex (3,8,9),true,(111823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[346, 15, 383, 389, 305, 380, 14],⟨areaIndex (3,5,7),false,(633557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 372, 7, 377, 393, 19],⟨areaIndex (2,5,8),true,(12881/100000)⟩⟩, .regular ⟨.polynomial 38,[245, 4, 79],⟨areaIndex (1,2,8),true,(222429/500000)⟩⟩,
   .regular ⟨.polynomial 50,[408, 59, 4],⟨areaIndex (1,3,9),true,(326627/1000000)⟩⟩, .regular ⟨.polynomial 39,[400, 6, 9],⟨areaIndex (1,7,8),true,(16169/50000)⟩⟩,
   .regular ⟨.polynomial 41,[381, 5, 374],⟨areaIndex (3,5,9),true,(204823/500000)⟩⟩, .regular ⟨.polynomial 5,[412, 404, 2, 407, 361],⟨areaIndex (1,6,9),true,(46473/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(46473/250000)⟩, ⟨areaIndex (3,5,9),true,(204823/500000)⟩, ⟨areaIndex (1,7,8),true,(16169/50000)⟩,
   ⟨areaIndex (1,3,9),true,(326627/1000000)⟩, ⟨areaIndex (1,2,8),true,(222429/500000)⟩, ⟨areaIndex (2,5,8),true,(12881/100000)⟩,
   ⟨areaIndex (3,5,7),false,(633557/1000000)⟩, ⟨areaIndex (3,8,9),true,(111823/500000)⟩, ⟨areaIndex (3,7,9),true,(127269/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(109767/1000000)⟩, ⟨areaIndex (2,3,6),false,(60667/125000)⟩, ⟨areaIndex (0,5,6),true,(183867/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 6,[408, 401, 24, 0, 358],⟨areaIndex (1,6,8),true,(10977/100000)⟩⟩, .regular ⟨.polynomial 10,[418, 391, 5, 397, 354],⟨areaIndex (1,2,7),true,(48867/250000)⟩⟩,
   .regular ⟨.polynomial 11,[399, 392, 398, 7, 355],⟨areaIndex (2,5,7),true,(141223/1000000)⟩⟩, .regular ⟨.polynomial 13,[80, 19, 424, 420, 372],⟨areaIndex (1,4,8),true,(144009/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 394, 6, 400, 53],⟨areaIndex (4,7,8),true,(33709/200000)⟩⟩, .regular ⟨.polynomial 26,[408, 4, 17],⟨areaIndex (1,7,8),true,(323383/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[402, 396, 1],⟨areaIndex (2,4,8),true,(70909/200000)⟩⟩, .regular ⟨.polynomial 59,[4, 396, 384],⟨areaIndex (2,5,9),true,(327223/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[387, 3, 386],⟨areaIndex (4,5,7),true,(70909/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[373, 403, 352, 259, 3, 399, 387],⟨areaIndex (6,7,8),true,(60307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,8, true⟩,[368, 60, 10, 418, 6, 411],⟨areaIndex (1,6,8),true,(109771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[25, 2, 8, 407, 409, 395, 12],⟨areaIndex (3,7,9),true,(127307/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(127307/1000000)⟩, ⟨areaIndex (1,6,8),true,(109771/1000000)⟩, ⟨areaIndex (6,7,8),true,(60307/500000)⟩,
   ⟨areaIndex (4,5,7),true,(70909/200000)⟩, ⟨areaIndex (2,5,9),true,(327223/1000000)⟩, ⟨areaIndex (2,4,8),true,(70909/200000)⟩,
   ⟨areaIndex (1,7,8),true,(323383/1000000)⟩, ⟨areaIndex (4,7,8),true,(33709/200000)⟩, ⟨areaIndex (1,4,8),true,(144009/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(141223/1000000)⟩, ⟨areaIndex (1,2,7),true,(48867/250000)⟩, ⟨areaIndex (1,6,8),true,(10977/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[26, 391, 17, 5, 410, 396, 13],⟨areaIndex (3,8,9),true,(13987/62500)⟩⟩, .regular ⟨.polynomial 50,[425, 76, 1],⟨areaIndex (1,3,9),true,(65333/200000)⟩⟩,
   .regular ⟨.polynomial 39,[417, 3, 4],⟨areaIndex (1,7,8),true,(64677/200000)⟩⟩, .regular ⟨.polynomial 41,[398, 2, 391],⟨areaIndex (3,5,9),true,(6403/15625)⟩⟩,
   .regular ⟨.polynomial 5,[429, 421, 2, 424, 378],⟨areaIndex (1,6,9),true,(185899/1000000)⟩⟩, .regular ⟨.polynomial 6,[425, 418, 13, 0, 375],⟨areaIndex (1,6,8),true,(27443/250000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 408, 3, 414, 67],⟨areaIndex (4,7,8),true,(168547/1000000)⟩⟩, .regular ⟨.polynomial 53,[79, 408, 403, 17, 5, 415, 377],⟨areaIndex (2,3,7),true,(51889/500000)⟩⟩,
   .regular ⟨.polynomial 60,[270, 2, 104],⟨areaIndex (1,2,8),true,(444863/1000000)⟩⟩, .regular ⟨.polynomial 26,[424, 3, 11],⟨areaIndex (1,7,8),true,(161693/500000)⟩⟩,
   .regular ⟨.polynomial 28,[418, 412, 3],⟨areaIndex (2,4,8),true,(354547/1000000)⟩⟩, .regular ⟨.polynomial 54,[402, 4, 401],⟨areaIndex (4,5,7),true,(354547/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(354547/1000000)⟩, ⟨areaIndex (2,4,8),true,(354547/1000000)⟩, ⟨areaIndex (1,7,8),true,(161693/500000)⟩,
   ⟨areaIndex (1,2,8),true,(444863/1000000)⟩, ⟨areaIndex (2,3,7),true,(51889/500000)⟩, ⟨areaIndex (4,7,8),true,(168547/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(27443/250000)⟩, ⟨areaIndex (1,6,9),true,(185899/1000000)⟩, ⟨areaIndex (3,5,9),true,(6403/15625)⟩,
   ⟨areaIndex (1,7,8),true,(64677/200000)⟩, ⟨areaIndex (1,3,9),true,(65333/200000)⟩, ⟨areaIndex (3,8,9),true,(13987/62500)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[34, 405, 415, 4, 450, 446],⟨areaIndex (0,3,7),true,(15287/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[39, 1, 22, 421, 423, 409, 9],⟨areaIndex (3,7,9),true,(127323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[379, 7, 416, 422, 443, 5],⟨areaIndex (1,2,7),true,(195469/1000000)⟩⟩, .regular ⟨.polynomial 61,[2, 446, 1],⟨areaIndex (0,3,9),true,(373193/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(373193/1000000)⟩, ⟨areaIndex (1,2,7),true,(195469/1000000)⟩, ⟨areaIndex (3,7,9),true,(127323/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(15287/100000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(373193/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(183867/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(22211/50000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,6),true,(20731/100000)⟩, ⟨areaIndex (1,2,6),false,(71561/200000)⟩, ⟨areaIndex (1,2,7),true,(195469/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(71561/200000)⟩, ⟨areaIndex (1,3,4),true,(203059/500000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(325077/1000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(223241/1000000)⟩, ⟨areaIndex (1,7,8),true,(161693/500000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,6),false,(60667/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,6),true,(325077/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(354547/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(327223/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(6391/20000)⟩,
   ⟨areaIndex (4,5,7),true,(354547/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmmStage0
