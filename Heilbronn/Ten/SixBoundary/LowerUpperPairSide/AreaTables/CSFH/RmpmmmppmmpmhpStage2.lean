module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmHp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhpStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120643/1000000),(290163/1000000)), ((105759/1000000),(285133/1000000)), ((582309/1000000),(876491/1000000)), ((121221/200000),(907/1000)), ((458097/1000000),(168727/250000)), ((10381/12500),(1)), ((2963/25000),(36461/125000)), ((561221/1000000),(758689/1000000)), ((152583/250000),(845189/1000000)), ((53411/250000),(10459/20000)), ((379879/1000000),(615831/1000000)), ((64271/125000),(82077/100000)), ((430171/500000),(1)), ((24129/200000),(525267/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) false, Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,8,9) false, Bracket.fact (6,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,6,9),false,(78988264051/125000000000)⟩, ⟨areaIndex (4,5,9),false,(32429666009/50000000000)⟩, ⟨areaIndex (4,5,6),false,(74033864333/250000000000)⟩,
   ⟨areaIndex (3,5,6),false,(2673479/6250000)⟩, ⟨areaIndex (2,8,9),false,(5614475511/12500000000)⟩, ⟨areaIndex (2,6,9),false,(280255311881/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(723558701503/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(120733866151/250000000000)⟩, ⟨areaIndex (2,4,5),false,(8863504377/12500000000)⟩,
   ⟨areaIndex (2,3,4),false,(132587821/250000000)⟩, ⟨areaIndex (1,6,9),false,(169227814801/250000000000)⟩, ⟨areaIndex (1,5,9),false,(949792712653/1000000000000)⟩,
   ⟨areaIndex (1,5,8),false,(59687581443/100000000000)⟩, ⟨areaIndex (1,5,6),false,(266167189951/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(85173318199/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(168727/250000)⟩, ⟨areaIndex (1,2,9),false,(101210021361/250000000000)⟩, ⟨areaIndex (1,2,5),false,(192683/250000)⟩,
   ⟨areaIndex (1,2,4),false,(192683/250000)⟩, ⟨areaIndex (0,6,9),false,(7975572037/12500000000)⟩, ⟨areaIndex (0,5,9),false,(879357/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(32062235577/125000000000)⟩, ⟨areaIndex (0,4,9),false,(439678041903/500000000000)⟩, ⟨areaIndex (0,4,5),false,(148371268539/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(15507173127/31250000000)⟩, ⟨areaIndex (0,2,5),false,(770748496287/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(11162465901/31250000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(458097/1000000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(102640950479/250000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(179080570729/1000000000000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(2489804139/6250000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(333229225261/1000000000000)⟩,
   ⟨areaIndex (1,3,5),true,(1226405253/1600000000)⟩, ⟨areaIndex (1,3,4),true,(14453643/40000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(2387474837/15625000000)⟩, ⟨areaIndex (1,2,6),true,(20847676487/125000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(96114815841/500000000000)⟩, ⟨areaIndex (0,2,4),true,(136566818361/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(3243576607/31250000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(74133056667/500000000000)⟩, ⟨areaIndex (0,1,3),true,(85992487829/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (78988264051/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (32429666009/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (74033864333/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (2673479/6250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (5614475511/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (280255311881/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (723558701503/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (120733866151/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (8863504377/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (132587821/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (169227814801/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (949792712653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (59687581443/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,6) false false
      [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5])] (266167189951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (85173318199/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (168727/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (101210021361/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (192683/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (192683/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (7975572037/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (879357/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (32062235577/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (439678041903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (148371268539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (15507173127/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (770748496287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (11162465901/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,6) true true
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (102640950479/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,6,7) false true
      [((1),[6, 9]), ((-1),[1, 9]), ((-1),[7, 8]), ((1),[1, 7])] (179080570729/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (2489804139/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,6) true true
      [((-1),[7]), ((1),[1, 7]), ((1),[3, 6]), ((-1),[1, 3])] (333229225261/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1226405253/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (14453643/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (2387474837/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (20847676487/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,6) true true
      [((-1),[2, 7]), ((1),[0, 2]), ((-1),[0, 6])] (96114815841/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (136566818361/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (3243576607/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (74133056667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85992487829/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,6,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,3,4) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (2,4,9) 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,6,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 6 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 1 6 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 3 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 6 0 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 0 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 6 1 2 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 8 1 3 6 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 0 1 3 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 0 1 4 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 1 2 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 1 4 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 9 2 3 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 6 9 2 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,6,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,6,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,6,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,6,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[(2,6,9),(2,8,9)]), ((1023/1000),[(2,6,9)]), ((-1023/1000),[(2,6,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[(3,5,9),(3,5,6)]), ((-20164/15625),[(3,5,9)]), ((20164/15625),[(3,6,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 5) (b := 6)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 6) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 6) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,5,8) 6

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,6,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,6) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,5,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,6,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (3,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,5,9) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (4,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,6,7) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (4,6,9) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨5,1,4,6,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 6 1 2 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 4 3 5 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 6 7 0 3 5 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 7 8 1 2 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,2,3,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,3,6,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((-1),[(4,6,7),(1,4,7)]), ((-1023/1000),[(4,6,7)]), ((1023/1000),[(1,4,6)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation76 : Relation := .fan (1,4,7) 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (2,3,6) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 1 7 0 4 6 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (4,5,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,4,5,6)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (4,5,9) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 1 4 2 5 8 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 1 8 0 4 6 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,5,6)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,4,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (1,5,6,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def terms87 : SignedPoly := [((1),[(2,6,9),(0,6,9)]), ((1023/1000),[(2,6,9)]), ((1023/1000),[(0,2,9)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 6) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   clause87_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 77, 30],⟨areaIndex (0,5,7),false,(693357/1000000)⟩⟩, .regular ⟨.polynomial 1,[76, 67, 53],⟨areaIndex (1,2,4),true,(169399/500000)⟩⟩,
   .regular ⟨.polynomial 2,[78, 66, 52],⟨areaIndex (1,2,5),true,(352781/1000000)⟩⟩, .regular ⟨.polynomial 3,[17, 69, 36],⟨areaIndex (1,8,9),false,(332867/500000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 65, 32],⟨areaIndex (1,6,9),true,(9127/25000)⟩⟩, .regular ⟨.polynomial 5,[14, 62, 58],⟨areaIndex (3,4,7),false,(10761/31250)⟩⟩,
   .regular ⟨.polynomial 6,[13, 59, 52],⟨areaIndex (4,7,9),false,(37117/125000)⟩⟩, .regular ⟨.polynomial 7,[66, 60, 64, 62, 16],⟨areaIndex (2,5,7),true,(101013/500000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 61, 65, 62, 17],⟨areaIndex (2,6,7),true,(60459/500000)⟩⟩, .regular ⟨.polynomial 9,[77, 61, 75, 64, 27],⟨areaIndex (4,5,8),true,(20669/200000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 60, 74, 69, 27],⟨areaIndex (3,5,6),true,(17623/100000)⟩⟩, .regular ⟨.polynomial 11,[79, 61, 75, 66, 28],⟨areaIndex (4,5,6),true,(20669/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(20669/200000)⟩, ⟨areaIndex (3,5,6),true,(17623/100000)⟩, ⟨areaIndex (4,5,8),true,(20669/200000)⟩,
   ⟨areaIndex (2,6,7),true,(60459/500000)⟩, ⟨areaIndex (2,5,7),true,(101013/500000)⟩, ⟨areaIndex (4,7,9),false,(37117/125000)⟩,
   ⟨areaIndex (3,4,7),false,(10761/31250)⟩, ⟨areaIndex (1,6,9),true,(9127/25000)⟩, ⟨areaIndex (1,8,9),false,(332867/500000)⟩,
   ⟨areaIndex (1,2,5),true,(352781/1000000)⟩, ⟨areaIndex (1,2,4),true,(169399/500000)⟩, ⟨areaIndex (0,5,7),false,(693357/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 61, 75, 62, 29],⟨areaIndex (5,6,9),true,(58703/500000)⟩⟩, .regular ⟨.polynomial 13,[100, 64, 94, 87, 27],⟨areaIndex (0,2,9),true,(6861/62500)⟩⟩,
   .regular ⟨.polynomial 14,[0, 43, 92, 59, 20],⟨areaIndex (0,8,9),true,(281711/1000000)⟩⟩, .regular ⟨.polynomial 15,[96, 43, 92, 50, 8],⟨areaIndex (0,6,9),true,(152371/500000)⟩⟩,
   .regular ⟨.polynomial 15,[97, 44, 93, 51, 35],⟨areaIndex (4,7,9),true,(70911/500000)⟩⟩, .regular ⟨.polynomial 16,[95, 45, 94, 4, 36],⟨areaIndex (5,7,9),true,(29567/250000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 47, 81, 63, 14],⟨areaIndex (2,5,9),true,(303837/1000000)⟩⟩, .regular ⟨.polynomial 18,[47, 105, 96, 73, 3, 72, 26],⟨areaIndex (0,6,7),true,(27201/125000)⟩⟩,
   .regular ⟨.polynomial 19,[47, 106, 5, 73, 97, 72, 27],⟨areaIndex (0,7,8),true,(88677/500000)⟩⟩, .regular ⟨.polynomial 20,[49, 19, 82, 75, 16, 74, 28],⟨areaIndex (1,6,7),true,(7571/40000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 73, 51, 82, 62, 74, 30],⟨areaIndex (3,8,9),true,(109777/1000000)⟩⟩, .regular ⟨.polynomial 22,[102, 71, 52, 108, 8, 73, 43],⟨areaIndex (2,6,8),true,(138643/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(138643/1000000)⟩, ⟨areaIndex (3,8,9),true,(109777/1000000)⟩, ⟨areaIndex (1,6,7),true,(7571/40000)⟩,
   ⟨areaIndex (0,7,8),true,(88677/500000)⟩, ⟨areaIndex (0,6,7),true,(27201/125000)⟩, ⟨areaIndex (2,5,9),true,(303837/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29567/250000)⟩, ⟨areaIndex (4,7,9),true,(70911/500000)⟩, ⟨areaIndex (0,6,9),true,(152371/500000)⟩,
   ⟨areaIndex (0,8,9),true,(281711/1000000)⟩, ⟨areaIndex (0,2,9),true,(6861/62500)⟩, ⟨areaIndex (5,6,9),true,(58703/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6, 106, 101, 14, 102, 58, 23],⟨areaIndex (4,8,9),true,(122811/1000000)⟩⟩, .regular ⟨.polynomial 24,[76, 89, 90, 75, 99, 13, 43],⟨areaIndex (5,6,9),true,(32469/250000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 55, 21, 67, 95, 58, 38],⟨areaIndex (3,6,9),true,(6091/40000)⟩⟩, .regular ⟨.polynomial 26,[119, 9, 97, 105, 115, 67, 38],⟨areaIndex (0,3,7),true,(116687/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[119, 2, 111, 91, 117, 66, 48],⟨areaIndex (1,4,6),true,(124801/1000000)⟩⟩, .regular ⟨.polynomial 28,[27, 58, 81, 92, 95, 10, 30],⟨areaIndex (1,2,8),true,(23957/125000)⟩⟩,
   .regular ⟨.polynomial 29,[97, 59, 64, 93, 96, 12, 31],⟨areaIndex (1,7,8),true,(156473/1000000)⟩⟩, .regular ⟨.polynomial 30,[88, 60, 78, 71, 87, 13, 37],⟨areaIndex (3,7,8),true,(93417/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[92, 60, 85, 5, 89, 67, 37],⟨areaIndex (3,4,7),true,(14731/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 110, 72],⟨areaIndex (0,3,9),true,(302687/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[116, 13, 68],⟨areaIndex (0,4,7),true,(181677/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 112, 63],⟨areaIndex (0,6,9),true,(50451/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(50451/125000)⟩, ⟨areaIndex (0,4,7),true,(181677/500000)⟩, ⟨areaIndex (0,3,9),true,(302687/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14731/125000)⟩, ⟨areaIndex (3,7,8),true,(93417/1000000)⟩, ⟨areaIndex (1,7,8),true,(156473/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(23957/125000)⟩, ⟨areaIndex (1,4,6),true,(124801/1000000)⟩, ⟨areaIndex (0,3,7),true,(116687/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(6091/40000)⟩, ⟨areaIndex (5,6,9),true,(32469/250000)⟩, ⟨areaIndex (4,8,9),true,(122811/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[15, 113, 63],⟨areaIndex (0,8,9),true,(181677/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 103, 89],⟨areaIndex (1,2,4),true,(47207/125000)⟩⟩,
   .regular ⟨.polynomial 37,[104, 7, 72],⟨areaIndex (1,4,7),true,(342473/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 100, 67],⟨areaIndex (1,6,9),true,(15011/40000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 101, 67],⟨areaIndex (1,8,9),true,(342473/1000000)⟩⟩, .regular ⟨.polynomial 40,[98, 94, 8],⟨areaIndex (2,3,4),true,(37981/125000)⟩⟩,
   .regular ⟨.polynomial 41,[94, 18, 78],⟨areaIndex (2,4,6),true,(324643/1000000)⟩⟩, .regular ⟨.polynomial 42,[96, 89, 26],⟨areaIndex (2,4,9),true,(163911/500000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 90, 26],⟨areaIndex (2,5,9),true,(206647/500000)⟩⟩, .regular ⟨.polynomial 44,[36, 91, 73],⟨areaIndex (2,6,9),true,(153459/500000)⟩⟩,
   .regular ⟨.polynomial 45,[87, 23, 75],⟨areaIndex (3,5,9),true,(295777/1000000)⟩⟩, .regular ⟨.polynomial 46,[37, 81, 78],⟨areaIndex (4,5,7),true,(57869/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(57869/200000)⟩, ⟨areaIndex (3,5,9),true,(295777/1000000)⟩, ⟨areaIndex (2,6,9),true,(153459/500000)⟩,
   ⟨areaIndex (2,5,9),true,(206647/500000)⟩, ⟨areaIndex (2,4,9),true,(163911/500000)⟩, ⟨areaIndex (2,4,6),true,(324643/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(37981/125000)⟩, ⟨areaIndex (1,8,9),true,(342473/1000000)⟩, ⟨areaIndex (1,6,9),true,(15011/40000)⟩,
   ⟨areaIndex (1,4,7),true,(342473/1000000)⟩, ⟨areaIndex (1,2,4),true,(47207/125000)⟩, ⟨areaIndex (0,8,9),true,(181677/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[38, 23, 77],⟨areaIndex (4,5,9),true,(79789/250000)⟩⟩, .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [3, 53] ⟨areaIndex (2,6,8),true,(86081/500000)⟩,
   .regular ⟨.polynomial 49,[94],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 49,[110],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 50,[10],⟨areaIndex (2,4,5),false,(87019/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[78, 103, 133, 138, 134, 9, 4],⟨areaIndex (4,6,9),true,(365431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[79, 104, 134, 139, 132, 9],⟨areaIndex (5,6,9),true,(16701/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[80, 105, 135, 140, 18, 100, 84],⟨areaIndex (6,8,9),true,(4627/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 39, 133, 21, 149, 18, 130],⟨areaIndex (1,2,7),true,(3847/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[79, 32, 20, 139, 150, 19, 131],⟨areaIndex (1,2,8),true,(210621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[78, 3, 22, 138, 151, 55, 132],⟨areaIndex (1,2,6),true,(106117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[78, 87, 136, 39, 80, 79],⟨areaIndex (0,5,7),false,(330199/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(330199/500000)⟩, ⟨areaIndex (1,2,6),true,(106117/500000)⟩, ⟨areaIndex (1,2,8),true,(210621/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3847/31250)⟩, ⟨areaIndex (6,8,9),true,(4627/31250)⟩, ⟨areaIndex (5,6,9),true,(16701/125000)⟩,
   ⟨areaIndex (4,6,9),true,(365431/1000000)⟩, ⟨areaIndex (2,4,5),false,(87019/125000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,6,8),true,(86081/500000)⟩, ⟨areaIndex (4,5,9),true,(79789/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[79, 88, 137, 40, 151, 31, 74],⟨areaIndex (1,4,7),false,(563639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[80, 89, 138, 41, 151, 74, 72],⟨areaIndex (1,5,7),false,(139631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[81, 90, 139, 42, 143, 8],⟨areaIndex (4,7,9),true,(7721/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[82, 91, 140, 43, 142, 95, 92],⟨areaIndex (5,7,8),true,(12011/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[83, 92, 141, 44, 142, 9],⟨areaIndex (5,7,9),true,(12063/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[83, 117, 131, 7, 81, 72],⟨areaIndex (2,8,9),false,(415239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,2, true⟩,[83, 116, 130, 7, 159, 91],⟨areaIndex (0,2,6),false,(573523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[84, 117, 131, 8, 140, 25, 111],⟨areaIndex (3,4,6),true,(150821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[7, 102, 37, 134, 136, 20],⟨areaIndex (4,5,8),true,(1773/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 103, 38, 135, 134, 6],⟨areaIndex (4,8,9),true,(34997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[84, 7, 131, 31, 159, 153, 34],⟨areaIndex (0,6,7),true,(54473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[85, 1, 30, 137, 160, 154, 35],⟨areaIndex (0,6,8),true,(25383/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(25383/200000)⟩, ⟨areaIndex (0,6,7),true,(54473/250000)⟩, ⟨areaIndex (4,8,9),true,(34997/250000)⟩,
   ⟨areaIndex (4,5,8),true,(1773/15625)⟩, ⟨areaIndex (3,4,6),true,(150821/1000000)⟩, ⟨areaIndex (0,2,6),false,(573523/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(415239/1000000)⟩, ⟨areaIndex (5,7,9),true,(12063/100000)⟩, ⟨areaIndex (5,7,8),true,(12011/100000)⟩,
   ⟨areaIndex (4,7,9),true,(7721/50000)⟩, ⟨areaIndex (1,5,7),false,(139631/200000)⟩, ⟨areaIndex (1,4,7),false,(563639/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[82, 100, 133, 50, 145, 4, 114],⟨areaIndex (3,4,7),true,(137811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[82, 0, 126, 130, 166, 165, 164],⟨areaIndex (0,1,7),true,(116541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[83, 1, 127, 131, 132, 31],⟨areaIndex (2,6,7),true,(64461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[84, 2, 128, 132, 24, 119],⟨areaIndex (3,5,7),false,(286299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[85, 3, 129, 133, 23, 24],⟨areaIndex (4,5,7),false,(505663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[86, 4, 130, 134, 127, 66, 65],⟨areaIndex (5,6,7),true,(3419/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,6, true⟩,[85, 15, 124, 131, 19, 49, 38],⟨areaIndex (1,6,7),true,(6281/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 106, 125, 126, 37, 122, 121],⟨areaIndex (3,4,7),true,(140223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 16, 114, 11, 42, 77, 23],⟨areaIndex (1,2,8),true,(225809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 17, 115, 12, 123, 34, 120],⟨areaIndex (3,8,9),true,(65147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[83, 111, 12, 13, 119, 4, 110],⟨areaIndex (6,7,8),true,(123211/1000000)⟩⟩, .support 51 ⟨areaIndex (3,5,9), areaIndex (3,5,6), areaIndex (3,6,9), (20164/15625)⟩ [36, 86] ⟨areaIndex (3,6,9),true,(24717/125000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(24717/125000)⟩, ⟨areaIndex (6,7,8),true,(123211/1000000)⟩, ⟨areaIndex (3,8,9),true,(65147/500000)⟩,
   ⟨areaIndex (1,2,8),true,(225809/1000000)⟩, ⟨areaIndex (3,4,7),true,(140223/1000000)⟩, ⟨areaIndex (1,6,7),true,(6281/31250)⟩,
   ⟨areaIndex (5,6,7),true,(3419/31250)⟩, ⟨areaIndex (4,5,7),false,(505663/1000000)⟩, ⟨areaIndex (3,5,7),false,(286299/500000)⟩,
   ⟨areaIndex (2,6,7),true,(64461/500000)⟩, ⟨areaIndex (0,1,7),true,(116541/1000000)⟩, ⟨areaIndex (3,4,7),true,(137811/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[6, 112],⟨areaIndex (0,5,9),true,(354629/500000)⟩⟩, .regular ⟨.polynomial 53,[7, 113],⟨areaIndex (1,5,9),true,(354629/500000)⟩⟩,
   .regular ⟨.polynomial 54,[133, 22],⟨areaIndex (2,3,5),true,(17999/25000)⟩⟩, .regular ⟨.polynomial 55,[167, 15, 119],⟨areaIndex (0,5,8),true,(62583/200000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 165, 116],⟨areaIndex (0,6,9),true,(100973/250000)⟩⟩, .regular ⟨.polynomial 57,[32, 159, 146],⟨areaIndex (1,2,3),true,(19319/62500)⟩⟩,
   .regular ⟨.polynomial 1,[9, 156, 142],⟨areaIndex (1,2,4),true,(411809/1000000)⟩⟩, .regular ⟨.polynomial 2,[32, 155, 141],⟨areaIndex (1,2,5),true,(199117/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 153, 120],⟨areaIndex (1,6,9),true,(24187/62500)⟩⟩, .regular ⟨.polynomial 5,[150, 146, 13],⟨areaIndex (2,3,4),true,(326223/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[146, 44, 130],⟨areaIndex (2,4,6),true,(179081/500000)⟩⟩, .regular ⟨.polynomial 6,[148, 141, 32],⟨areaIndex (2,4,9),true,(17021/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(17021/50000)⟩, ⟨areaIndex (2,4,6),true,(179081/500000)⟩, ⟨areaIndex (2,3,4),true,(326223/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(24187/62500)⟩, ⟨areaIndex (1,2,5),true,(199117/500000)⟩, ⟨areaIndex (1,2,4),true,(411809/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(19319/62500)⟩, ⟨areaIndex (0,6,9),true,(100973/250000)⟩, ⟨areaIndex (0,5,8),true,(62583/200000)⟩,
   ⟨areaIndex (2,3,5),true,(17999/25000)⟩, ⟨areaIndex (1,5,9),true,(354629/500000)⟩, ⟨areaIndex (0,5,9),true,(354629/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[88, 142, 31],⟨areaIndex (2,5,9),true,(51957/125000)⟩⟩, .regular ⟨.polynomial 60,[22, 143, 125],⟨areaIndex (2,6,9),true,(157461/500000)⟩⟩,
   .regular ⟨.polynomial 61,[139, 66, 34],⟨areaIndex (3,5,7),true,(306527/1000000)⟩⟩, .regular ⟨.polynomial 62,[140, 17, 128],⟨areaIndex (3,5,9),true,(158147/500000)⟩⟩,
   .regular ⟨.polynomial 63,[31, 134, 36],⟨areaIndex (4,5,7),true,(163291/500000)⟩⟩, .regular ⟨.polynomial 64,[137, 135, 18],⟨areaIndex (4,6,7),true,(309211/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[138, 32, 46],⟨areaIndex (4,6,9),true,(95263/250000)⟩⟩, .regular ⟨.polynomial 66,[13, 156, 12, 160, 112],⟨areaIndex (1,2,7),true,(7901/62500)⟩⟩,
   .regular ⟨.polynomial 7,[17, 157, 161, 159, 113],⟨areaIndex (2,5,7),true,(103289/500000)⟩⟩, .regular ⟨.polynomial 8,[163, 158, 162, 10, 114],⟨areaIndex (2,6,7),true,(337/2500)⟩⟩,
   .regular ⟨.polynomial 67,[174, 140, 172, 5, 45],⟨areaIndex (4,5,8),true,(1869/15625)⟩⟩, .regular ⟨.polynomial 10,[179, 157, 171, 20, 124],⟨areaIndex (3,5,6),true,(179363/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(179363/1000000)⟩, ⟨areaIndex (4,5,8),true,(1869/15625)⟩, ⟨areaIndex (2,6,7),true,(337/2500)⟩,
   ⟨areaIndex (2,5,7),true,(103289/500000)⟩, ⟨areaIndex (1,2,7),true,(7901/62500)⟩, ⟨areaIndex (4,6,9),true,(95263/250000)⟩,
   ⟨areaIndex (4,6,7),true,(309211/1000000)⟩, ⟨areaIndex (4,5,7),true,(163291/500000)⟩, ⟨areaIndex (3,5,9),true,(158147/500000)⟩,
   ⟨areaIndex (3,5,7),true,(306527/1000000)⟩, ⟨areaIndex (2,6,9),true,(157461/500000)⟩, ⟨areaIndex (2,5,9),true,(51957/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[172, 11, 22, 158, 125],⟨areaIndex (5,6,9),true,(135737/1000000)⟩⟩, .regular ⟨.polynomial 68,[177, 31, 173, 8, 47],⟨areaIndex (4,5,6),true,(105931/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[191, 138, 187, 7, 129],⟨areaIndex (4,7,9),true,(19587/125000)⟩⟩, .regular ⟨.polynomial 16,[26, 139, 188, 2, 130],⟨areaIndex (5,7,9),true,(30791/250000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 23, 15, 201, 186, 192, 123],⟨areaIndex (0,2,6),true,(219151/1000000)⟩⟩, .regular ⟨.polynomial 18,[141, 199, 190, 18, 24, 166, 120],⟨areaIndex (0,6,7),true,(125973/500000)⟩⟩,
   .regular ⟨.polynomial 20,[142, 23, 175, 19, 21, 167, 121],⟨areaIndex (1,6,7),true,(222799/1000000)⟩⟩, .regular ⟨.polynomial 70,[16, 167, 51, 21, 156, 168, 62],⟨areaIndex (3,7,8),true,(54829/500000)⟩⟩,
   .regular ⟨.polynomial 21,[157, 20, 145, 22, 16, 168, 63],⟨areaIndex (3,8,9),true,(8207/62500)⟩⟩, .regular ⟨.polynomial 22,[29, 19, 146, 4, 80, 167, 137],⟨areaIndex (2,6,8),true,(43417/250000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 182, 183, 168, 192, 8, 136],⟨areaIndex (5,6,9),true,(137599/1000000)⟩⟩, .regular ⟨.polynomial 26,[211, 7, 189, 34, 45, 19, 130],⟨areaIndex (0,3,7),true,(130559/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(130559/1000000)⟩, ⟨areaIndex (5,6,9),true,(137599/1000000)⟩, ⟨areaIndex (2,6,8),true,(43417/250000)⟩,
   ⟨areaIndex (3,8,9),true,(8207/62500)⟩, ⟨areaIndex (3,7,8),true,(54829/500000)⟩, ⟨areaIndex (1,6,7),true,(222799/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(125973/500000)⟩, ⟨areaIndex (0,2,6),true,(219151/1000000)⟩, ⟨areaIndex (5,7,9),true,(30791/250000)⟩,
   ⟨areaIndex (4,7,9),true,(19587/125000)⟩, ⟨areaIndex (4,5,6),true,(105931/1000000)⟩, ⟨areaIndex (5,6,9),true,(135737/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 71,[204, 148, 20, 6, 86, 42, 140],⟨areaIndex (3,6,7),true,(100839/500000)⟩⟩, .regular ⟨.polynomial 31,[27, 149, 174, 37, 178, 18, 126],⟨areaIndex (3,4,7),true,(150159/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[31, 58, 190, 169, 30, 156, 69],⟨areaIndex (1,7,8),true,(17747/100000)⟩⟩, .regular ⟨.polynomial 32,[3, 200, 162],⟨areaIndex (0,3,9),true,(316559/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 201, 152],⟨areaIndex (0,6,9),true,(218973/500000)⟩⟩, .regular ⟨.polynomial 73,[21, 195, 182],⟨areaIndex (1,2,3),true,(9763/31250)⟩⟩,
   .regular ⟨.polynomial 37,[192, 3, 160],⟨areaIndex (1,4,7),true,(36347/100000)⟩⟩, .regular ⟨.polynomial 39,[4, 188, 154],⟨areaIndex (1,8,9),true,(36347/100000)⟩⟩,
   .regular ⟨.polynomial 40,[185, 181, 6],⟨areaIndex (2,3,4),true,(336159/1000000)⟩⟩, .regular ⟨.polynomial 74,[186, 23, 8],⟨areaIndex (2,3,6),true,(214739/500000)⟩⟩,
   .regular ⟨.polynomial 41,[182, 12, 166],⟨areaIndex (2,4,6),true,(89917/250000)⟩⟩, .regular ⟨.polynomial 42,[184, 177, 20],⟨areaIndex (2,4,9),true,(42837/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(42837/125000)⟩, ⟨areaIndex (2,4,6),true,(89917/250000)⟩, ⟨areaIndex (2,3,6),true,(214739/500000)⟩,
   ⟨areaIndex (2,3,4),true,(336159/1000000)⟩, ⟨areaIndex (1,8,9),true,(36347/100000)⟩, ⟨areaIndex (1,4,7),true,(36347/100000)⟩,
   ⟨areaIndex (1,2,3),true,(9763/31250)⟩, ⟨areaIndex (0,6,9),true,(218973/500000)⟩, ⟨areaIndex (0,3,9),true,(316559/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(17747/100000)⟩, ⟨areaIndex (3,4,7),true,(150159/1000000)⟩, ⟨areaIndex (3,6,7),true,(100839/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[26, 178, 160],⟨areaIndex (2,6,9),true,(401/1250)⟩⟩, .regular ⟨.polynomial 45,[174, 16, 162],⟨areaIndex (3,5,9),true,(4958/15625)⟩⟩,
   .regular ⟨.polynomial 46,[27, 168, 70],⟨areaIndex (4,5,7),true,(166363/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 65, 164],⟨areaIndex (4,5,9),true,(88151/250000)⟩⟩,
   .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [34, 75] ⟨areaIndex (1,4,6),true,(69423/500000)⟩, .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [4, 71] ⟨areaIndex (2,6,8),true,(95293/500000)⟩,
   .regular ⟨.polynomial 49,[51],⟨areaIndex (3,4,5),false,(7001/25000)⟩⟩, .regular ⟨.polynomial 50,[10],⟨areaIndex (2,4,5),false,(663841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[165, 190, 220, 27, 221, 8, 4],⟨areaIndex (4,6,9),true,(193951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[81, 63, 27, 221, 17, 7, 180],⟨areaIndex (3,6,9),true,(215613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[162, 23, 17, 222, 235, 50, 216],⟨areaIndex (1,2,6),true,(49003/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[162, 171, 220, 29, 234, 6, 157],⟨areaIndex (1,4,7),false,(70199/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(70199/125000)⟩, ⟨areaIndex (1,2,6),true,(49003/200000)⟩, ⟨areaIndex (3,6,9),true,(215613/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(193951/500000)⟩, ⟨areaIndex (2,4,5),false,(663841/1000000)⟩, ⟨areaIndex (3,4,5),false,(7001/25000)⟩,
   ⟨areaIndex (2,6,8),true,(95293/500000)⟩, ⟨areaIndex (1,4,6),true,(69423/500000)⟩, ⟨areaIndex (4,5,9),true,(88151/250000)⟩,
   ⟨areaIndex (4,5,7),true,(166363/500000)⟩, ⟨areaIndex (3,5,9),true,(4958/15625)⟩, ⟨areaIndex (2,6,9),true,(401/1250)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[163, 172, 221, 30, 225, 3],⟨areaIndex (4,7,9),true,(31539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[164, 173, 222, 31, 57, 177, 174],⟨areaIndex (5,7,8),true,(62527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[165, 174, 223, 32, 61, 27],⟨areaIndex (5,7,9),true,(24687/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[164, 197, 211, 4, 212, 15, 11],⟨areaIndex (4,6,9),true,(77647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[4, 182, 25, 214, 216, 13],⟨areaIndex (4,5,8),true,(121069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 183, 26, 215, 214, 4],⟨areaIndex (4,8,9),true,(141041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[164, 0, 22, 216, 239, 233, 25],⟨areaIndex (0,6,8),true,(16333/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[89, 73, 36, 215, 219, 16],⟨areaIndex (4,5,6),true,(427/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[161, 30, 205, 209, 26, 61],⟨areaIndex (1,2,7),true,(31749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[162, 31, 206, 210, 61, 225, 221],⟨areaIndex (1,5,7),true,(92567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[163, 32, 207, 211, 24, 23],⟨areaIndex (2,6,7),true,(138381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[164, 33, 208, 212, 15, 16],⟨areaIndex (4,5,7),false,(120033/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(120033/250000)⟩, ⟨areaIndex (2,6,7),true,(138381/1000000)⟩, ⟨areaIndex (1,5,7),true,(92567/200000)⟩,
   ⟨areaIndex (1,2,7),true,(31749/250000)⟩, ⟨areaIndex (4,5,6),true,(427/4000)⟩, ⟨areaIndex (0,6,8),true,(16333/125000)⟩,
   ⟨areaIndex (4,8,9),true,(141041/1000000)⟩, ⟨areaIndex (4,5,8),true,(121069/1000000)⟩, ⟨areaIndex (4,6,9),true,(77647/200000)⟩,
   ⟨areaIndex (5,7,9),true,(24687/200000)⟩, ⟨areaIndex (5,7,8),true,(62527/500000)⟩, ⟨areaIndex (4,7,9),true,(31539/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[165, 34, 209, 213, 206, 48, 4],⟨areaIndex (5,6,7),true,(22111/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 11, 191, 8, 66, 65, 4],⟨areaIndex (1,2,8),true,(50743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[2, 12, 192, 9, 31, 4],⟨areaIndex (1,7,8),true,(92159/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 13, 193, 10, 201, 25, 198],⟨areaIndex (3,8,9),true,(2132/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[161, 189, 10, 11, 58, 3, 188],⟨areaIndex (6,7,8),true,(127819/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 189],⟨areaIndex (0,5,9),true,(142081/200000)⟩⟩,
   .regular ⟨.polynomial 54,[209, 16],⟨areaIndex (2,3,5),true,(90613/125000)⟩⟩, .regular ⟨.polynomial 55,[243, 12, 195],⟨areaIndex (0,5,8),true,(39583/125000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 234, 221],⟨areaIndex (1,2,3),true,(78249/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 231, 217],⟨areaIndex (1,2,4),true,(87943/200000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 230, 216],⟨areaIndex (1,2,5),true,(86203/200000)⟩⟩, .regular ⟨.polynomial 76,[233, 8, 201],⟨areaIndex (1,4,7),true,(185159/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(185159/500000)⟩, ⟨areaIndex (1,2,5),true,(86203/200000)⟩, ⟨areaIndex (1,2,4),true,(87943/200000)⟩,
   ⟨areaIndex (1,2,3),true,(78249/250000)⟩, ⟨areaIndex (0,5,8),true,(39583/125000)⟩, ⟨areaIndex (2,3,5),true,(90613/125000)⟩,
   ⟨areaIndex (0,5,9),true,(142081/200000)⟩, ⟨areaIndex (6,7,8),true,(127819/1000000)⟩, ⟨areaIndex (3,8,9),true,(2132/15625)⟩,
   ⟨areaIndex (1,7,8),true,(92159/500000)⟩, ⟨areaIndex (1,2,8),true,(50743/200000)⟩, ⟨areaIndex (5,6,7),true,(22111/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 77,[225, 13, 47],⟨areaIndex (2,3,6),true,(433059/1000000)⟩⟩, .regular ⟨.polynomial 58,[221, 31, 205],⟨areaIndex (2,4,6),true,(188293/500000)⟩⟩,
   .regular ⟨.polynomial 6,[223, 216, 25],⟨areaIndex (2,4,9),true,(68739/200000)⟩⟩, .regular ⟨.polynomial 59,[66, 217, 24],⟨areaIndex (2,5,9),true,(423013/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[213, 56, 26],⟨areaIndex (3,5,7),true,(10241/31250)⟩⟩, .regular ⟨.polynomial 62,[214, 13, 202],⟨areaIndex (3,5,9),true,(20153/62500)⟩⟩,
   .regular ⟨.polynomial 63,[25, 208, 28],⟨areaIndex (4,5,7),true,(339123/1000000)⟩⟩, .regular ⟨.polynomial 64,[211, 209, 14],⟨areaIndex (4,6,7),true,(313819/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 229, 10, 233, 185],⟨areaIndex (1,2,7),true,(131991/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 230, 234, 232, 186],⟨areaIndex (2,5,7),true,(41489/200000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 231, 235, 8, 187],⟨areaIndex (2,6,7),true,(5679/40000)⟩⟩, .regular ⟨.polynomial 67,[247, 213, 245, 4, 35],⟨areaIndex (4,5,8),true,(122129/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(122129/1000000)⟩, ⟨areaIndex (2,6,7),true,(5679/40000)⟩, ⟨areaIndex (2,5,7),true,(41489/200000)⟩,
   ⟨areaIndex (1,2,7),true,(131991/1000000)⟩, ⟨areaIndex (4,6,7),true,(313819/1000000)⟩, ⟨areaIndex (4,5,7),true,(339123/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(20153/62500)⟩, ⟨areaIndex (3,5,7),true,(10241/31250)⟩, ⟨areaIndex (2,5,9),true,(423013/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(68739/200000)⟩, ⟨areaIndex (2,4,6),true,(188293/500000)⟩, ⟨areaIndex (2,3,6),true,(433059/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[252, 230, 244, 17, 197],⟨areaIndex (3,5,6),true,(179959/1000000)⟩⟩, .regular ⟨.polynomial 68,[249, 24, 245, 6, 119],⟨areaIndex (4,5,6),true,(3383/31250)⟩⟩,
   .regular ⟨.polynomial 15,[263, 210, 259, 34, 201],⟨areaIndex (4,7,9),true,(157743/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 211, 260, 64, 202],⟨areaIndex (5,7,9),true,(123603/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 59, 12, 273, 258, 264, 195],⟨areaIndex (0,2,6),true,(49853/200000)⟩⟩, .regular ⟨.polynomial 78,[268, 246, 37, 111, 60, 17, 207],⟨areaIndex (1,6,7),true,(245717/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[214, 272, 263, 16, 61, 239, 193],⟨areaIndex (0,6,7),true,(65513/250000)⟩⟩, .regular ⟨.polynomial 70,[14, 239, 41, 58, 228, 240, 47],⟨areaIndex (3,7,8),true,(15283/125000)⟩⟩,
   .regular ⟨.polynomial 21,[229, 17, 217, 59, 14, 240, 48],⟨areaIndex (3,8,9),true,(2194/15625)⟩⟩, .regular ⟨.polynomial 24,[18, 253, 254, 239, 263, 7, 207],⟨areaIndex (5,6,9),true,(5531/40000)⟩⟩,
   .regular ⟨.polynomial 26,[282, 6, 260, 28, 116, 16, 201],⟨areaIndex (0,3,7),true,(65753/500000)⟩⟩, .regular ⟨.polynomial 71,[275, 219, 17, 4, 67, 34, 211],⟨areaIndex (3,6,7),true,(104643/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(104643/500000)⟩, ⟨areaIndex (0,3,7),true,(65753/500000)⟩, ⟨areaIndex (5,6,9),true,(5531/40000)⟩,
   ⟨areaIndex (3,8,9),true,(2194/15625)⟩, ⟨areaIndex (3,7,8),true,(15283/125000)⟩, ⟨areaIndex (0,6,7),true,(65513/250000)⟩,
   ⟨areaIndex (1,6,7),true,(245717/1000000)⟩, ⟨areaIndex (0,2,6),true,(49853/200000)⟩, ⟨areaIndex (5,7,9),true,(123603/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(157743/1000000)⟩, ⟨areaIndex (4,5,6),true,(3383/31250)⟩, ⟨areaIndex (3,5,6),true,(179959/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[63, 220, 245, 50, 249, 44, 197],⟨areaIndex (3,4,7),true,(77983/500000)⟩⟩, .regular ⟨.polynomial 72,[27, 47, 261, 240, 26, 227, 53],⟨areaIndex (1,7,8),true,(12439/62500)⟩⟩,
   .regular ⟨.polynomial 32,[3, 271, 233],⟨areaIndex (0,3,9),true,(158753/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 272, 223],⟨areaIndex (0,6,9),true,(112013/250000)⟩⟩,
   .regular ⟨.polynomial 73,[19, 266, 253],⟨areaIndex (1,2,3),true,(317991/1000000)⟩⟩, .regular ⟨.polynomial 37,[263, 3, 231],⟨areaIndex (1,4,7),true,(6016/15625)⟩⟩,
   .regular ⟨.polynomial 39,[4, 259, 225],⟨areaIndex (1,8,9),true,(6016/15625)⟩⟩, .regular ⟨.polynomial 40,[256, 252, 6],⟨areaIndex (2,3,4),true,(170983/500000)⟩⟩,
   .regular ⟨.polynomial 74,[257, 21, 8],⟨areaIndex (2,3,6),true,(444261/1000000)⟩⟩, .regular ⟨.polynomial 42,[254, 247, 18],⟨areaIndex (2,4,9),true,(343743/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 248, 230],⟨areaIndex (2,6,9),true,(13119/40000)⟩⟩, .regular ⟨.polynomial 45,[244, 14, 232],⟨areaIndex (3,5,9),true,(20401/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(20401/62500)⟩, ⟨areaIndex (2,6,9),true,(13119/40000)⟩, ⟨areaIndex (2,4,9),true,(343743/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(444261/1000000)⟩, ⟨areaIndex (2,3,4),true,(170983/500000)⟩, ⟨areaIndex (1,8,9),true,(6016/15625)⟩,
   ⟨areaIndex (1,4,7),true,(6016/15625)⟩, ⟨areaIndex (1,2,3),true,(317991/1000000)⟩, ⟨areaIndex (0,6,9),true,(112013/250000)⟩,
   ⟨areaIndex (0,3,9),true,(158753/500000)⟩, ⟨areaIndex (1,7,8),true,(12439/62500)⟩, ⟨areaIndex (3,4,7),true,(77983/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[24, 238, 58],⟨areaIndex (4,5,7),true,(340183/1000000)⟩⟩, .regular ⟨.polynomial 47,[25, 55, 234],⟨areaIndex (4,5,9),true,(35617/100000)⟩⟩,
   .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [30, 62] ⟨areaIndex (1,4,6),true,(141543/1000000)⟩, .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [4, 141] ⟨areaIndex (2,6,8),true,(6089/31250)⟩,
   .regular ⟨.polynomial 49,[45],⟨areaIndex (3,4,5),false,(34387/125000)⟩⟩, .regular ⟨.polynomial 50,[9],⟨areaIndex (2,4,5),false,(329017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[235, 260, 290, 25, 291, 8, 4],⟨areaIndex (4,6,9),true,(48753/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[151, 54, 24, 291, 16, 7, 250],⟨areaIndex (3,6,9),true,(44641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[232, 22, 16, 292, 305, 45, 286],⟨areaIndex (1,2,6),true,(132613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[232, 241, 290, 26, 304, 6, 227],⟨areaIndex (1,4,7),false,(561199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[233, 242, 291, 27, 295, 3],⟨areaIndex (4,7,9),true,(39501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[234, 243, 292, 28, 51, 247, 244],⟨areaIndex (5,7,8),true,(157/1250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(157/1250)⟩, ⟨areaIndex (4,7,9),true,(39501/250000)⟩, ⟨areaIndex (1,4,7),false,(561199/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(132613/500000)⟩, ⟨areaIndex (3,6,9),true,(44641/200000)⟩, ⟨areaIndex (4,6,9),true,(48753/125000)⟩,
   ⟨areaIndex (2,4,5),false,(329017/500000)⟩, ⟨areaIndex (3,4,5),false,(34387/125000)⟩, ⟨areaIndex (2,6,8),true,(6089/31250)⟩,
   ⟨areaIndex (1,4,6),true,(141543/1000000)⟩, ⟨areaIndex (4,5,9),true,(35617/100000)⟩, ⟨areaIndex (4,5,7),true,(340183/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[235, 244, 293, 29, 54, 26],⟨areaIndex (5,7,9),true,(123701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[234, 267, 281, 4, 282, 15, 11],⟨areaIndex (4,6,9),true,(195141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[4, 252, 24, 284, 286, 13],⟨areaIndex (4,5,8),true,(12239/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 253, 25, 285, 284, 4],⟨areaIndex (4,8,9),true,(141191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[234, 0, 21, 286, 309, 303, 24],⟨areaIndex (0,6,8),true,(131767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[159, 64, 35, 285, 289, 16],⟨areaIndex (4,5,6),true,(54199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[231, 29, 275, 279, 25, 56],⟨areaIndex (1,2,7),true,(132867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[232, 30, 276, 280, 22, 53],⟨areaIndex (2,6,7),true,(7197/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[233, 31, 277, 281, 14, 15],⟨areaIndex (4,5,7),false,(237747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[234, 32, 278, 282, 275, 44, 3],⟨areaIndex (5,6,7),true,(27737/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 10, 260, 7, 60, 59, 3],⟨areaIndex (1,2,8),true,(272233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[228, 256, 7, 8, 51, 1, 255],⟨areaIndex (6,7,8),true,(128569/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(128569/1000000)⟩, ⟨areaIndex (1,2,8),true,(272233/1000000)⟩, ⟨areaIndex (5,6,7),true,(27737/250000)⟩,
   ⟨areaIndex (4,5,7),false,(237747/500000)⟩, ⟨areaIndex (2,6,7),true,(7197/50000)⟩, ⟨areaIndex (1,2,7),true,(132867/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(54199/500000)⟩, ⟨areaIndex (0,6,8),true,(131767/1000000)⟩, ⟨areaIndex (4,8,9),true,(141191/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(12239/100000)⟩, ⟨areaIndex (4,6,9),true,(195141/500000)⟩, ⟨areaIndex (5,7,9),true,(123701/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[2, 256],⟨areaIndex (0,5,9),true,(355399/500000)⟩⟩, .regular ⟨.polynomial 54,[276, 13],⟨areaIndex (2,3,5),true,(14509/20000)⟩⟩,
   .regular ⟨.polynomial 55,[310, 9, 262],⟨areaIndex (0,5,8),true,(317767/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 301, 288],⟨areaIndex (1,2,3),true,(318867/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 298, 284],⟨areaIndex (1,2,4),true,(458233/1000000)⟩⟩, .regular ⟨.polynomial 2,[20, 297, 283],⟨areaIndex (1,2,5),true,(225613/500000)⟩⟩,
   .regular ⟨.polynomial 77,[291, 10, 42],⟨areaIndex (2,3,6),true,(223113/500000)⟩⟩, .regular ⟨.polynomial 58,[287, 27, 271],⟨areaIndex (2,4,6),true,(23803/62500)⟩⟩,
   .regular ⟨.polynomial 6,[289, 282, 21],⟨areaIndex (2,4,9),true,(86001/250000)⟩⟩, .regular ⟨.polynomial 59,[59, 283, 20],⟨areaIndex (2,5,9),true,(212073/500000)⟩⟩,
   .regular ⟨.polynomial 61,[279, 50, 22],⟨areaIndex (3,5,7),true,(5326/15625)⟩⟩, .regular ⟨.polynomial 63,[20, 273, 23],⟨areaIndex (4,5,7),true,(34099/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(34099/100000)⟩, ⟨areaIndex (3,5,7),true,(5326/15625)⟩, ⟨areaIndex (2,5,9),true,(212073/500000)⟩,
   ⟨areaIndex (2,4,9),true,(86001/250000)⟩, ⟨areaIndex (2,4,6),true,(23803/62500)⟩, ⟨areaIndex (2,3,6),true,(223113/500000)⟩,
   ⟨areaIndex (1,2,5),true,(225613/500000)⟩, ⟨areaIndex (1,2,4),true,(458233/1000000)⟩, ⟨areaIndex (1,2,3),true,(318867/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(317767/1000000)⟩, ⟨areaIndex (2,3,5),true,(14509/20000)⟩, ⟨areaIndex (0,5,9),true,(355399/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 64,[276, 274, 12],⟨areaIndex (4,6,7),true,(314569/1000000)⟩⟩, .regular ⟨.polynomial 66,[9, 294, 8, 298, 250],⟨areaIndex (1,2,7),true,(34067/250000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 295, 299, 6, 251],⟨areaIndex (2,6,7),true,(145031/1000000)⟩⟩, .regular ⟨.polynomial 67,[311, 277, 309, 3, 29],⟨areaIndex (4,5,8),true,(30631/250000)⟩⟩,
   .regular ⟨.polynomial 10,[316, 294, 308, 14, 261],⟨areaIndex (3,5,6),true,(7201/40000)⟩⟩, .regular ⟨.polynomial 68,[313, 19, 309, 5, 183],⟨areaIndex (4,5,6),true,(108729/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[327, 274, 323, 28, 265],⟨areaIndex (4,7,9),true,(79021/500000)⟩⟩, .regular ⟨.polynomial 16,[18, 275, 324, 57, 266],⟨areaIndex (5,7,9),true,(61879/500000)⟩⟩,
   .regular ⟨.polynomial 69,[14, 52, 10, 337, 322, 328, 259],⟨areaIndex (0,2,6),true,(32937/125000)⟩⟩, .regular ⟨.polynomial 78,[332, 310, 31, 175, 53, 51, 271],⟨areaIndex (1,6,7),true,(128869/500000)⟩⟩,
   .regular ⟨.polynomial 18,[278, 336, 327, 14, 54, 303, 257],⟨areaIndex (0,6,7),true,(264819/1000000)⟩⟩, .regular ⟨.polynomial 70,[12, 303, 35, 51, 292, 304, 41],⟨areaIndex (3,7,8),true,(126589/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(126589/1000000)⟩, ⟨areaIndex (0,6,7),true,(264819/1000000)⟩, ⟨areaIndex (1,6,7),true,(128869/500000)⟩,
   ⟨areaIndex (0,2,6),true,(32937/125000)⟩, ⟨areaIndex (5,7,9),true,(61879/500000)⟩, ⟨areaIndex (4,7,9),true,(79021/500000)⟩,
   ⟨areaIndex (4,5,6),true,(108729/1000000)⟩, ⟨areaIndex (3,5,6),true,(7201/40000)⟩, ⟨areaIndex (4,5,8),true,(30631/250000)⟩,
   ⟨areaIndex (2,6,7),true,(145031/1000000)⟩, ⟨areaIndex (1,2,7),true,(34067/250000)⟩, ⟨areaIndex (4,6,7),true,(314569/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[293, 15, 281, 52, 48, 304, 42],⟨areaIndex (3,8,9),true,(3577/25000)⟩⟩, .regular ⟨.polynomial 24,[16, 317, 318, 303, 327, 7, 271],⟨areaIndex (5,6,9),true,(138369/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[346, 6, 324, 25, 180, 50, 265],⟨areaIndex (0,3,7),true,(132059/1000000)⟩⟩, .regular ⟨.polynomial 71,[339, 283, 51, 4, 60, 29, 275],⟨areaIndex (3,6,7),true,(52939/250000)⟩⟩,
   .regular ⟨.polynomial 31,[56, 284, 309, 44, 313, 38, 261],⟨areaIndex (3,4,7),true,(2477/15625)⟩⟩, .regular ⟨.polynomial 72,[24, 41, 325, 304, 23, 291, 47],⟨areaIndex (1,7,8),true,(12971/62500)⟩⟩,
   .regular ⟨.polynomial 32,[3, 335, 297],⟨areaIndex (0,3,9),true,(318059/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 336, 287],⟨areaIndex (0,6,9),true,(450819/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 330, 317],⟨areaIndex (1,2,3),true,(80567/250000)⟩⟩, .regular ⟨.polynomial 37,[327, 3, 295],⟨areaIndex (1,4,7),true,(6149/15625)⟩⟩,
   .regular ⟨.polynomial 39,[4, 323, 289],⟨areaIndex (1,8,9),true,(6149/15625)⟩⟩, .regular ⟨.polynomial 40,[320, 316, 6],⟨areaIndex (2,3,4),true,(21533/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(21533/62500)⟩, ⟨areaIndex (1,8,9),true,(6149/15625)⟩, ⟨areaIndex (1,4,7),true,(6149/15625)⟩,
   ⟨areaIndex (1,2,3),true,(80567/250000)⟩, ⟨areaIndex (0,6,9),true,(450819/1000000)⟩, ⟨areaIndex (0,3,9),true,(318059/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(12971/62500)⟩, ⟨areaIndex (3,4,7),true,(2477/15625)⟩, ⟨areaIndex (3,6,7),true,(52939/250000)⟩,
   ⟨areaIndex (0,3,7),true,(132059/1000000)⟩, ⟨areaIndex (5,6,9),true,(138369/1000000)⟩, ⟨areaIndex (3,8,9),true,(3577/25000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 74,[321, 21, 8],⟨areaIndex (2,3,6),true,(449787/1000000)⟩⟩, .regular ⟨.polynomial 42,[318, 311, 18],⟨areaIndex (2,4,9),true,(172021/500000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 312, 294],⟨areaIndex (2,6,9),true,(331031/1000000)⟩⟩, .regular ⟨.polynomial 45,[308, 14, 296],⟨areaIndex (3,5,9),true,(8227/25000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 302, 52],⟨areaIndex (4,5,7),true,(85281/250000)⟩⟩, .regular ⟨.polynomial 47,[25, 49, 298],⟨areaIndex (4,5,9),true,(71343/200000)⟩⟩,
   .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [29, 56] ⟨areaIndex (1,4,6),true,(71001/500000)⟩, .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [4, 205] ⟨areaIndex (2,6,8),true,(24583/125000)⟩,
   .regular ⟨.polynomial 49,[42],⟨areaIndex (3,4,5),false,(5491/20000)⟩⟩, .regular ⟨.polynomial 50,[9],⟨areaIndex (2,4,5),false,(40967/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[299, 324, 354, 25, 355, 8, 4],⟨areaIndex (4,6,9),true,(390601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[215, 49, 24, 355, 16, 7, 314],⟨areaIndex (3,6,9),true,(112739/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(112739/500000)⟩, ⟨areaIndex (4,6,9),true,(390601/1000000)⟩, ⟨areaIndex (2,4,5),false,(40967/62500)⟩,
   ⟨areaIndex (3,4,5),false,(5491/20000)⟩, ⟨areaIndex (2,6,8),true,(24583/125000)⟩, ⟨areaIndex (1,4,6),true,(71001/500000)⟩,
   ⟨areaIndex (4,5,9),true,(71343/200000)⟩, ⟨areaIndex (4,5,7),true,(85281/250000)⟩, ⟨areaIndex (3,5,9),true,(8227/25000)⟩,
   ⟨areaIndex (2,6,9),true,(331031/1000000)⟩, ⟨areaIndex (2,4,9),true,(172021/500000)⟩, ⟨areaIndex (2,3,6),true,(449787/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[296, 22, 16, 356, 369, 42, 350],⟨areaIndex (1,2,6),true,(276651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[296, 305, 354, 26, 368, 6, 291],⟨areaIndex (1,4,7),false,(140283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[297, 306, 355, 27, 359, 3],⟨areaIndex (4,7,9),true,(19761/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[298, 307, 356, 28, 48, 311, 308],⟨areaIndex (5,7,8),true,(125761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[297, 330, 344, 3, 345, 14, 10],⟨areaIndex (4,6,9),true,(195409/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[3, 315, 23, 347, 349, 12],⟨areaIndex (4,5,8),true,(383/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 316, 24, 348, 347, 3],⟨areaIndex (4,8,9),true,(70611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[297, 0, 20, 349, 372, 366, 23],⟨areaIndex (0,6,8),true,(132069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[222, 58, 34, 348, 352, 15],⟨areaIndex (4,5,6),true,(108747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[294, 28, 338, 342, 24, 52],⟨areaIndex (1,2,7),true,(27373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[295, 29, 339, 343, 21, 50],⟨areaIndex (2,6,7),true,(18207/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[296, 30, 340, 344, 13, 14],⟨areaIndex (4,5,7),false,(94747/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(94747/200000)⟩, ⟨areaIndex (2,6,7),true,(18207/125000)⟩, ⟨areaIndex (1,2,7),true,(27373/200000)⟩,
   ⟨areaIndex (4,5,6),true,(108747/1000000)⟩, ⟨areaIndex (0,6,8),true,(132069/1000000)⟩, ⟨areaIndex (4,8,9),true,(70611/500000)⟩,
   ⟨areaIndex (4,5,8),true,(383/3125)⟩, ⟨areaIndex (4,6,9),true,(195409/500000)⟩, ⟨areaIndex (5,7,8),true,(125761/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(19761/125000)⟩, ⟨areaIndex (1,4,7),false,(140283/250000)⟩, ⟨areaIndex (1,2,6),true,(276651/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[297, 31, 341, 345, 338, 43, 3],⟨areaIndex (5,6,7),true,(111021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 9, 323, 7, 56, 55, 3],⟨areaIndex (1,2,8),true,(28389/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[291, 319, 7, 8, 49, 1, 318],⟨areaIndex (6,7,8),true,(128693/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 319],⟨areaIndex (0,5,9),true,(710871/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[339, 12],⟨areaIndex (2,3,5),true,(725611/1000000)⟩⟩, .regular ⟨.polynomial 55,[373, 9, 325],⟨areaIndex (0,5,8),true,(318069/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 364, 351],⟨areaIndex (1,2,3),true,(64573/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 361, 347],⟨areaIndex (1,2,4),true,(46989/100000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 360, 346],⟨areaIndex (1,2,5),true,(462651/1000000)⟩⟩, .regular ⟨.polynomial 77,[354, 10, 41],⟨areaIndex (2,3,6),true,(112603/250000)⟩⟩,
   .regular ⟨.polynomial 58,[350, 26, 334],⟨areaIndex (2,4,6),true,(47833/125000)⟩⟩, .regular ⟨.polynomial 6,[352, 345, 20],⟨areaIndex (2,4,9),true,(43011/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(43011/125000)⟩, ⟨areaIndex (2,4,6),true,(47833/125000)⟩, ⟨areaIndex (2,3,6),true,(112603/250000)⟩,
   ⟨areaIndex (1,2,5),true,(462651/1000000)⟩, ⟨areaIndex (1,2,4),true,(46989/100000)⟩, ⟨areaIndex (1,2,3),true,(64573/200000)⟩,
   ⟨areaIndex (0,5,8),true,(318069/1000000)⟩, ⟨areaIndex (2,3,5),true,(725611/1000000)⟩, ⟨areaIndex (0,5,9),true,(710871/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(128693/1000000)⟩, ⟨areaIndex (1,2,8),true,(28389/100000)⟩, ⟨areaIndex (5,6,7),true,(111021/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 61,[341, 48, 20],⟨areaIndex (3,5,7),true,(6907/20000)⟩⟩, .regular ⟨.polynomial 63,[19, 335, 21],⟨areaIndex (4,5,7),true,(341321/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[338, 336, 11],⟨areaIndex (4,6,7),true,(314693/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 356, 7, 360, 312],⟨areaIndex (1,2,7),true,(139013/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 357, 361, 5, 313],⟨areaIndex (2,6,7),true,(36521/250000)⟩⟩, .regular ⟨.polynomial 67,[373, 339, 371, 3, 27],⟨areaIndex (4,5,8),true,(122593/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[378, 356, 370, 13, 323],⟨areaIndex (3,5,6),true,(36009/200000)⟩⟩, .regular ⟨.polynomial 68,[375, 18, 371, 5, 245],⟨areaIndex (4,5,6),true,(21763/200000)⟩⟩,
   .regular ⟨.polynomial 15,[389, 336, 385, 27, 327],⟨areaIndex (4,7,9),true,(3953/25000)⟩⟩, .regular ⟨.polynomial 16,[17, 337, 386, 55, 328],⟨areaIndex (5,7,9),true,(123783/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[393, 371, 29, 236, 50, 48, 332],⟨areaIndex (1,6,7),true,(32923/125000)⟩⟩, .regular ⟨.polynomial 18,[339, 397, 388, 12, 51, 364, 318],⟨areaIndex (0,6,7),true,(265701/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(265701/1000000)⟩, ⟨areaIndex (1,6,7),true,(32923/125000)⟩, ⟨areaIndex (5,7,9),true,(123783/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3953/25000)⟩, ⟨areaIndex (4,5,6),true,(21763/200000)⟩, ⟨areaIndex (3,5,6),true,(36009/200000)⟩,
   ⟨areaIndex (4,5,8),true,(122593/1000000)⟩, ⟨areaIndex (2,6,7),true,(36521/250000)⟩, ⟨areaIndex (1,2,7),true,(139013/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(314693/1000000)⟩, ⟨areaIndex (4,5,7),true,(341321/1000000)⟩, ⟨areaIndex (3,5,7),true,(6907/20000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[11, 364, 32, 48, 353, 365, 38],⟨areaIndex (3,7,8),true,(16037/125000)⟩⟩, .regular ⟨.polynomial 21,[354, 13, 342, 49, 45, 365, 39],⟨areaIndex (3,8,9),true,(144393/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 378, 379, 364, 388, 6, 332],⟨areaIndex (5,6,9),true,(13839/100000)⟩⟩, .regular ⟨.polynomial 26,[407, 5, 385, 23, 241, 47, 326],⟨areaIndex (0,3,7),true,(66199/500000)⟩⟩,
   .regular ⟨.polynomial 71,[400, 344, 48, 4, 57, 27, 336],⟨areaIndex (3,6,7),true,(42597/200000)⟩⟩, .regular ⟨.polynomial 31,[53, 345, 370, 41, 374, 36, 322],⟨areaIndex (3,4,7),true,(7971/50000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 38, 386, 365, 21, 352, 44],⟨areaIndex (1,7,8),true,(106159/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 396, 358],⟨areaIndex (0,3,9),true,(159199/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 397, 348],⟨areaIndex (0,6,9),true,(451701/1000000)⟩⟩, .regular ⟨.polynomial 73,[17, 391, 378],⟨areaIndex (1,2,3),true,(325013/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[388, 3, 356],⟨areaIndex (1,4,7),true,(199159/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 384, 350],⟨areaIndex (1,8,9),true,(199159/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(199159/500000)⟩, ⟨areaIndex (1,4,7),true,(199159/500000)⟩, ⟨areaIndex (1,2,3),true,(325013/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(451701/1000000)⟩, ⟨areaIndex (0,3,9),true,(159199/500000)⟩, ⟨areaIndex (1,7,8),true,(106159/500000)⟩,
   ⟨areaIndex (3,4,7),true,(7971/50000)⟩, ⟨areaIndex (3,6,7),true,(42597/200000)⟩, ⟨areaIndex (0,3,7),true,(66199/500000)⟩,
   ⟨areaIndex (5,6,9),true,(13839/100000)⟩, ⟨areaIndex (3,8,9),true,(144393/1000000)⟩, ⟨areaIndex (3,7,8),true,(16037/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[381, 377, 6],⟨areaIndex (2,3,4),true,(17271/50000)⟩⟩, .regular ⟨.polynomial 74,[382, 20, 8],⟨areaIndex (2,3,6),true,(452069/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[379, 372, 17],⟨areaIndex (2,4,9),true,(8603/25000)⟩⟩, .regular ⟨.polynomial 44,[22, 373, 355],⟨areaIndex (2,6,9),true,(83021/250000)⟩⟩,
   .regular ⟨.polynomial 45,[369, 14, 357],⟨areaIndex (3,5,9),true,(330393/1000000)⟩⟩, .regular ⟨.polynomial 46,[23, 363, 49],⟨areaIndex (4,5,7),true,(170677/500000)⟩⟩,
   .regular ⟨.polynomial 79,[42, 323, 20],⟨areaIndex (4,5,9),false,(80861/125000)⟩⟩, .regular ⟨.polynomial 47,[25, 48, 360],⟨areaIndex (4,5,9),true,(71363/200000)⟩⟩,
   .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [29, 54] ⟨areaIndex (1,4,6),true,(71039/500000)⟩, .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 267] ⟨areaIndex (2,6,8),true,(19729/100000)⟩,
   .regular ⟨.polynomial 49,[41],⟨areaIndex (3,4,5),false,(274389/1000000)⟩⟩, .regular ⟨.polynomial 50,[10],⟨areaIndex (2,4,5),false,(32729/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(32729/50000)⟩, ⟨areaIndex (3,4,5),false,(274389/1000000)⟩, ⟨areaIndex (2,6,8),true,(19729/100000)⟩,
   ⟨areaIndex (1,4,6),true,(71039/500000)⟩, ⟨areaIndex (4,5,9),true,(71363/200000)⟩, ⟨areaIndex (4,5,9),false,(80861/125000)⟩,
   ⟨areaIndex (4,5,7),true,(170677/500000)⟩, ⟨areaIndex (3,5,9),true,(330393/1000000)⟩, ⟨areaIndex (2,6,9),true,(83021/250000)⟩,
   ⟨areaIndex (2,4,9),true,(8603/25000)⟩, ⟨areaIndex (2,3,6),true,(452069/1000000)⟩, ⟨areaIndex (2,3,4),true,(17271/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[276, 47, 24, 416, 16, 7, 375],⟨areaIndex (3,6,9),true,(226403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[357, 22, 16, 417, 430, 40, 411],⟨areaIndex (1,2,6),true,(282879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[357, 366, 415, 26, 429, 5, 352],⟨areaIndex (1,4,7),false,(561121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[358, 367, 416, 27, 45, 371, 368],⟨areaIndex (5,7,8),true,(25161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[357, 390, 404, 2, 405, 13, 8],⟨areaIndex (4,6,9),true,(390997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[2, 375, 22, 407, 409, 11],⟨areaIndex (4,5,8),true,(122601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 376, 23, 408, 407, 33],⟨areaIndex (4,8,9),true,(14123/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[357, 0, 19, 409, 432, 426, 22],⟨areaIndex (0,6,8),true,(66083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[282, 55, 33, 408, 412, 14],⟨areaIndex (4,5,6),true,(108819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[354, 27, 398, 402, 23, 49],⟨areaIndex (1,2,7),true,(13939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[355, 28, 399, 403, 20, 47],⟨areaIndex (2,6,7),true,(73187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[356, 29, 400, 404, 11, 12],⟨areaIndex (4,5,7),false,(59141/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(59141/125000)⟩, ⟨areaIndex (2,6,7),true,(73187/500000)⟩, ⟨areaIndex (1,2,7),true,(13939/100000)⟩,
   ⟨areaIndex (4,5,6),true,(108819/1000000)⟩, ⟨areaIndex (0,6,8),true,(66083/500000)⟩, ⟨areaIndex (4,8,9),true,(14123/100000)⟩,
   ⟨areaIndex (4,5,8),true,(122601/1000000)⟩, ⟨areaIndex (4,6,9),true,(390997/1000000)⟩, ⟨areaIndex (5,7,8),true,(25161/200000)⟩,
   ⟨areaIndex (1,4,7),false,(561121/1000000)⟩, ⟨areaIndex (1,2,6),true,(282879/1000000)⟩, ⟨areaIndex (3,6,9),true,(226403/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[357, 30, 401, 405, 398, 41, 3],⟨areaIndex (5,6,7),true,(111037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 9, 383, 7, 53, 52, 3],⟨areaIndex (1,2,8),true,(290811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[19, 379, 7, 8, 47, 1, 378],⟨areaIndex (6,7,8),true,(128809/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 379],⟨areaIndex (0,5,9),true,(710887/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[399, 12],⟨areaIndex (2,3,5),true,(145131/200000)⟩⟩, .regular ⟨.polynomial 55,[433, 9, 385],⟨areaIndex (0,5,8),true,(159083/500000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 424, 411],⟨areaIndex (1,2,3),true,(32539/100000)⟩⟩, .regular ⟨.polynomial 1,[5, 421, 407],⟨areaIndex (1,2,4),true,(476811/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 420, 406],⟨areaIndex (1,2,5),true,(468879/1000000)⟩⟩, .regular ⟨.polynomial 77,[414, 10, 40],⟨areaIndex (2,3,6),true,(452359/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[410, 24, 394],⟨areaIndex (2,4,6),true,(38329/100000)⟩⟩, .regular ⟨.polynomial 61,[400, 46, 19],⟨areaIndex (3,5,7),true,(347101/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(347101/1000000)⟩, ⟨areaIndex (2,4,6),true,(38329/100000)⟩, ⟨areaIndex (2,3,6),true,(452359/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(468879/1000000)⟩, ⟨areaIndex (1,2,4),true,(476811/1000000)⟩, ⟨areaIndex (1,2,3),true,(32539/100000)⟩,
   ⟨areaIndex (0,5,8),true,(159083/500000)⟩, ⟨areaIndex (2,3,5),true,(145131/200000)⟩, ⟨areaIndex (0,5,9),true,(710887/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(128809/1000000)⟩, ⟨areaIndex (1,2,8),true,(290811/1000000)⟩, ⟨areaIndex (5,6,7),true,(111037/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 63,[18, 394, 20],⟨areaIndex (4,5,7),true,(170703/500000)⟩⟩, .regular ⟨.polynomial 64,[397, 395, 10],⟨areaIndex (4,6,7),true,(314809/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 415, 6, 419, 371],⟨areaIndex (1,2,7),true,(14067/100000)⟩⟩, .regular ⟨.polynomial 8,[5, 416, 420, 4, 372],⟨areaIndex (2,6,7),true,(29307/200000)⟩⟩,
   .regular ⟨.polynomial 67,[432, 398, 430, 3, 25],⟨areaIndex (4,5,8),true,(122609/1000000)⟩⟩, .regular ⟨.polynomial 10,[437, 415, 429, 12, 382],⟨areaIndex (3,5,6),true,(3601/20000)⟩⟩,
   .regular ⟨.polynomial 68,[434, 17, 430, 5, 304],⟨areaIndex (4,5,6),true,(27209/250000)⟩⟩, .regular ⟨.polynomial 15,[448, 395, 444, 26, 386],⟨areaIndex (4,7,9),true,(79073/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 396, 445, 53, 387],⟨areaIndex (5,7,9),true,(30947/250000)⟩⟩, .regular ⟨.polynomial 78,[452, 430, 28, 295, 48, 46, 391],⟨areaIndex (1,6,7),true,(266259/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[398, 456, 447, 11, 49, 423, 377],⟨areaIndex (0,6,7),true,(33249/125000)⟩⟩, .regular ⟨.polynomial 70,[11, 423, 31, 46, 412, 424, 35],⟨areaIndex (3,7,8),true,(64457/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(64457/500000)⟩, ⟨areaIndex (0,6,7),true,(33249/125000)⟩, ⟨areaIndex (1,6,7),true,(266259/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(30947/250000)⟩, ⟨areaIndex (4,7,9),true,(79073/500000)⟩, ⟨areaIndex (4,5,6),true,(27209/250000)⟩,
   ⟨areaIndex (3,5,6),true,(3601/20000)⟩, ⟨areaIndex (4,5,8),true,(122609/1000000)⟩, ⟨areaIndex (2,6,7),true,(29307/200000)⟩,
   ⟨areaIndex (1,2,7),true,(14067/100000)⟩, ⟨areaIndex (4,6,7),true,(314809/1000000)⟩, ⟨areaIndex (4,5,7),true,(170703/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[413, 45, 401, 47, 43, 424, 36],⟨areaIndex (3,8,9),true,(144907/1000000)⟩⟩, .regular ⟨.polynomial 24,[46, 437, 438, 423, 447, 6, 391],⟨areaIndex (5,6,9),true,(34599/250000)⟩⟩,
   .regular ⟨.polynomial 26,[466, 5, 444, 22, 300, 45, 385],⟨areaIndex (0,3,7),true,(66281/500000)⟩⟩, .regular ⟨.polynomial 71,[459, 403, 46, 4, 55, 26, 395],⟨areaIndex (3,6,7),true,(213539/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[51, 404, 429, 39, 433, 35, 381],⟨areaIndex (3,4,7),true,(159751/1000000)⟩⟩, .regular ⟨.polynomial 72,[21, 37, 445, 424, 20, 411, 41],⟨areaIndex (1,7,8),true,(107427/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 455, 417],⟨areaIndex (0,3,9),true,(159281/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 456, 407],⟨areaIndex (0,6,9),true,(56499/125000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 450, 437],⟨areaIndex (1,2,3),true,(32667/100000)⟩⟩, .regular ⟨.polynomial 37,[447, 3, 415],⟨areaIndex (1,4,7),true,(200427/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 443, 409],⟨areaIndex (1,8,9),true,(200427/500000)⟩⟩, .regular ⟨.polynomial 40,[440, 436, 6],⟨areaIndex (2,3,4),true,(345751/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(345751/1000000)⟩, ⟨areaIndex (1,8,9),true,(200427/500000)⟩, ⟨areaIndex (1,4,7),true,(200427/500000)⟩,
   ⟨areaIndex (1,2,3),true,(32667/100000)⟩, ⟨areaIndex (0,6,9),true,(56499/125000)⟩, ⟨areaIndex (0,3,9),true,(159281/500000)⟩,
   ⟨areaIndex (1,7,8),true,(107427/500000)⟩, ⟨areaIndex (3,4,7),true,(159751/1000000)⟩, ⟨areaIndex (3,6,7),true,(213539/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(66281/500000)⟩, ⟨areaIndex (5,6,9),true,(34599/250000)⟩, ⟨areaIndex (3,8,9),true,(144907/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 74,[441, 20, 8],⟨areaIndex (2,3,6),true,(226537/500000)⟩⟩, .regular ⟨.polynomial 42,[438, 431, 17],⟨areaIndex (2,4,9),true,(172073/500000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 432, 414],⟨areaIndex (2,6,9),true,(66507/200000)⟩⟩, .regular ⟨.polynomial 45,[428, 14, 416],⟨areaIndex (3,5,9),true,(330907/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 422, 48],⟨areaIndex (4,5,7),true,(170707/500000)⟩⟩, .regular ⟨.polynomial 79,[41, 382, 20],⟨areaIndex (4,5,9),false,(161569/250000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 47, 419],⟨areaIndex (4,5,9),true,(356839/1000000)⟩⟩, .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [29, 52] ⟨areaIndex (1,4,6),true,(71067/500000)⟩,
   .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 326] ⟨areaIndex (2,6,8),true,(197557/1000000)⟩, .regular ⟨.polynomial 49,[40],⟨areaIndex (3,4,5),false,(54869/200000)⟩⟩,
   .regular ⟨.polynomial 50,[10],⟨areaIndex (2,4,5),false,(654249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[335, 46, 24, 475, 16, 7, 434],⟨areaIndex (3,6,9),true,(56687/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(56687/250000)⟩, ⟨areaIndex (2,4,5),false,(654249/1000000)⟩, ⟨areaIndex (3,4,5),false,(54869/200000)⟩,
   ⟨areaIndex (2,6,8),true,(197557/1000000)⟩, ⟨areaIndex (1,4,6),true,(71067/500000)⟩, ⟨areaIndex (4,5,9),true,(356839/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(161569/250000)⟩, ⟨areaIndex (4,5,7),true,(170707/500000)⟩, ⟨areaIndex (3,5,9),true,(330907/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(66507/200000)⟩, ⟨areaIndex (2,4,9),true,(172073/500000)⟩, ⟨areaIndex (2,3,6),true,(226537/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[416, 22, 16, 476, 489, 39, 470],⟨areaIndex (1,2,6),true,(143101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[416, 425, 474, 26, 488, 5, 411],⟨areaIndex (1,4,7),false,(561113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[417, 426, 475, 27, 44, 430, 427],⟨areaIndex (5,7,8),true,(125819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[416, 449, 463, 2, 464, 13, 8],⟨areaIndex (4,6,9),true,(195537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[2, 434, 22, 466, 468, 11],⟨areaIndex (4,5,8),true,(122613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 435, 23, 467, 466, 33],⟨areaIndex (4,8,9),true,(35309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[416, 0, 19, 468, 491, 485, 22],⟨areaIndex (0,6,8),true,(66099/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[341, 54, 33, 467, 471, 14],⟨areaIndex (4,5,6),true,(108837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[413, 27, 457, 461, 23, 48],⟨areaIndex (1,2,7),true,(70447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[414, 28, 458, 462, 20, 46],⟨areaIndex (2,6,7),true,(146661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[415, 29, 459, 463, 11, 12],⟨areaIndex (4,5,7),false,(94581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[416, 30, 460, 464, 457, 41, 3],⟨areaIndex (5,6,7),true,(111041/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(111041/1000000)⟩, ⟨areaIndex (4,5,7),false,(94581/200000)⟩, ⟨areaIndex (2,6,7),true,(146661/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(70447/500000)⟩, ⟨areaIndex (4,5,6),true,(108837/1000000)⟩, ⟨areaIndex (0,6,8),true,(66099/500000)⟩,
   ⟨areaIndex (4,8,9),true,(35309/250000)⟩, ⟨areaIndex (4,5,8),true,(122613/1000000)⟩, ⟨areaIndex (4,6,9),true,(195537/500000)⟩,
   ⟨areaIndex (5,7,8),true,(125819/1000000)⟩, ⟨areaIndex (1,4,7),false,(561113/1000000)⟩, ⟨areaIndex (1,2,6),true,(143101/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 9, 442, 7, 52, 51, 3],⟨areaIndex (1,2,8),true,(294767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[19, 438, 7, 8, 47, 1, 437],⟨areaIndex (6,7,8),true,(128861/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 438],⟨areaIndex (0,5,9),true,(710891/1000000)⟩⟩, .regular ⟨.polynomial 54,[458, 12],⟨areaIndex (2,3,5),true,(725669/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[492, 9, 444],⟨areaIndex (0,5,8),true,(159099/500000)⟩⟩, .regular ⟨.polynomial 57,[8, 483, 470],⟨areaIndex (1,2,3),true,(163447/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 480, 466],⟨areaIndex (1,2,4),true,(480767/1000000)⟩⟩, .regular ⟨.polynomial 2,[18, 479, 465],⟨areaIndex (1,2,5),true,(236101/500000)⟩⟩,
   .regular ⟨.polynomial 77,[473, 10, 40],⟨areaIndex (2,3,6),true,(1133/2500)⟩⟩, .regular ⟨.polynomial 58,[469, 24, 453],⟨areaIndex (2,4,6),true,(383557/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[459, 46, 19],⟨areaIndex (3,5,7),true,(347733/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 453, 20],⟨areaIndex (4,5,7),true,(42679/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(42679/125000)⟩, ⟨areaIndex (3,5,7),true,(347733/1000000)⟩, ⟨areaIndex (2,4,6),true,(383557/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(1133/2500)⟩, ⟨areaIndex (1,2,5),true,(236101/500000)⟩, ⟨areaIndex (1,2,4),true,(480767/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(163447/500000)⟩, ⟨areaIndex (0,5,8),true,(159099/500000)⟩, ⟨areaIndex (2,3,5),true,(725669/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(710891/1000000)⟩, ⟨areaIndex (6,7,8),true,(128861/1000000)⟩, ⟨areaIndex (1,2,8),true,(294767/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 64,[456, 454, 10],⟨areaIndex (4,6,7),true,(314861/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 474, 6, 478, 430],⟨areaIndex (1,2,7),true,(141627/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 475, 479, 4, 431],⟨areaIndex (2,6,7),true,(146729/1000000)⟩⟩, .regular ⟨.polynomial 67,[491, 457, 489, 3, 25],⟨areaIndex (4,5,8),true,(15327/125000)⟩⟩,
   .regular ⟨.polynomial 10,[496, 474, 488, 12, 441],⟨areaIndex (3,5,6),true,(45013/250000)⟩⟩, .regular ⟨.polynomial 68,[493, 17, 489, 5, 363],⟨areaIndex (4,5,6),true,(108841/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[507, 454, 503, 26, 445],⟨areaIndex (4,7,9),true,(158157/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 455, 504, 53, 446],⟨areaIndex (5,7,9),true,(12379/100000)⟩⟩,
   .regular ⟨.polynomial 78,[511, 489, 28, 354, 48, 46, 450],⟨areaIndex (1,6,7),true,(33463/125000)⟩⟩, .regular ⟨.polynomial 18,[457, 515, 506, 11, 49, 482, 436],⟨areaIndex (0,6,7),true,(266099/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 482, 31, 46, 471, 483, 35],⟨areaIndex (3,7,8),true,(6457/50000)⟩⟩, .regular ⟨.polynomial 21,[472, 45, 460, 47, 43, 483, 36],⟨areaIndex (3,8,9),true,(9069/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9069/62500)⟩, ⟨areaIndex (3,7,8),true,(6457/50000)⟩, ⟨areaIndex (0,6,7),true,(266099/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(33463/125000)⟩, ⟨areaIndex (5,7,9),true,(12379/100000)⟩, ⟨areaIndex (4,7,9),true,(158157/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(108841/1000000)⟩, ⟨areaIndex (3,5,6),true,(45013/250000)⟩, ⟨areaIndex (4,5,8),true,(15327/125000)⟩,
   ⟨areaIndex (2,6,7),true,(146729/1000000)⟩, ⟨areaIndex (1,2,7),true,(141627/1000000)⟩, ⟨areaIndex (4,6,7),true,(314861/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 24,[46, 496, 497, 482, 506, 6, 450],⟨areaIndex (5,6,9),true,(173/1250)⟩⟩, .regular ⟨.polynomial 26,[525, 5, 503, 22, 359, 45, 444],⟨areaIndex (0,3,7),true,(1061/8000)⟩⟩,
   .regular ⟨.polynomial 71,[518, 462, 46, 4, 55, 26, 454],⟨areaIndex (3,6,7),true,(213757/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 463, 488, 39, 492, 35, 440],⟨areaIndex (3,4,7),true,(39969/250000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 37, 504, 483, 20, 470, 41],⟨areaIndex (1,7,8),true,(108103/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 514, 476],⟨areaIndex (0,3,9),true,(2549/8000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 515, 466],⟨areaIndex (0,6,9),true,(452099/1000000)⟩⟩, .regular ⟨.polynomial 73,[17, 509, 496],⟨areaIndex (1,2,3),true,(327627/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[506, 3, 474],⟨areaIndex (1,4,7),true,(201103/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 502, 468],⟨areaIndex (1,8,9),true,(201103/500000)⟩⟩,
   .regular ⟨.polynomial 40,[499, 495, 6],⟨areaIndex (2,3,4),true,(86469/250000)⟩⟩, .regular ⟨.polynomial 74,[500, 20, 8],⟨areaIndex (2,3,6),true,(226743/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(226743/500000)⟩, ⟨areaIndex (2,3,4),true,(86469/250000)⟩, ⟨areaIndex (1,8,9),true,(201103/500000)⟩,
   ⟨areaIndex (1,4,7),true,(201103/500000)⟩, ⟨areaIndex (1,2,3),true,(327627/1000000)⟩, ⟨areaIndex (0,6,9),true,(452099/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(2549/8000)⟩, ⟨areaIndex (1,7,8),true,(108103/500000)⟩, ⟨areaIndex (3,4,7),true,(39969/250000)⟩,
   ⟨areaIndex (3,6,7),true,(213757/1000000)⟩, ⟨areaIndex (0,3,7),true,(1061/8000)⟩, ⟨areaIndex (5,6,9),true,(173/1250)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 42,[497, 490, 17],⟨areaIndex (2,4,9),true,(344157/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 491, 473],⟨areaIndex (2,6,9),true,(332729/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[487, 14, 475],⟨areaIndex (3,5,9),true,(10347/31250)⟩⟩, .regular ⟨.polynomial 46,[23, 481, 48],⟨areaIndex (4,5,7),true,(68287/200000)⟩⟩,
   .regular ⟨.polynomial 79,[41, 441, 20],⟨areaIndex (4,5,9),false,(646051/1000000)⟩⟩, .regular ⟨.polynomial 47,[25, 47, 478],⟨areaIndex (4,5,9),true,(89213/250000)⟩⟩,
   .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [29, 52] ⟨areaIndex (1,4,6),true,(1777/12500)⟩, .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 385] ⟨areaIndex (2,6,8),true,(197673/1000000)⟩,
   .regular ⟨.polynomial 49,[40],⟨areaIndex (3,4,5),false,(274331/1000000)⟩⟩, .regular ⟨.polynomial 50,[10],⟨areaIndex (2,4,5),false,(163531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[394, 46, 24, 534, 16, 7, 493],⟨areaIndex (3,6,9),true,(113439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[475, 22, 16, 535, 548, 39, 529],⟨areaIndex (1,2,6),true,(287957/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(287957/1000000)⟩, ⟨areaIndex (3,6,9),true,(113439/500000)⟩, ⟨areaIndex (2,4,5),false,(163531/250000)⟩,
   ⟨areaIndex (3,4,5),false,(274331/1000000)⟩, ⟨areaIndex (2,6,8),true,(197673/1000000)⟩, ⟨areaIndex (1,4,6),true,(1777/12500)⟩,
   ⟨areaIndex (4,5,9),true,(89213/250000)⟩, ⟨areaIndex (4,5,9),false,(646051/1000000)⟩, ⟨areaIndex (4,5,7),true,(68287/200000)⟩,
   ⟨areaIndex (3,5,9),true,(10347/31250)⟩, ⟨areaIndex (2,6,9),true,(332729/1000000)⟩, ⟨areaIndex (2,4,9),true,(344157/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[475, 484, 533, 26, 547, 5, 470],⟨areaIndex (1,4,7),false,(561109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[476, 485, 534, 27, 44, 489, 486],⟨areaIndex (5,7,8),true,(1966/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[475, 508, 522, 2, 523, 13, 8],⟨areaIndex (4,6,9),true,(391113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[2, 493, 22, 525, 527, 11],⟨areaIndex (4,5,8),true,(122617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 494, 23, 526, 525, 33],⟨areaIndex (4,8,9),true,(141239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[475, 0, 19, 527, 550, 544, 22],⟨areaIndex (0,6,8),true,(132209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[400, 54, 33, 526, 530, 14],⟨areaIndex (4,5,6),true,(54421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[472, 27, 516, 520, 23, 48],⟨areaIndex (1,2,7),true,(35439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[473, 28, 517, 521, 20, 46],⟨areaIndex (2,6,7),true,(7339/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[474, 29, 518, 522, 11, 12],⟨areaIndex (4,5,7),false,(472821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[475, 30, 519, 523, 516, 41, 3],⟨areaIndex (5,6,7),true,(111043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 9, 501, 7, 52, 51, 3],⟨areaIndex (1,2,8),true,(296967/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(296967/1000000)⟩, ⟨areaIndex (5,6,7),true,(111043/1000000)⟩, ⟨areaIndex (4,5,7),false,(472821/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(7339/50000)⟩, ⟨areaIndex (1,2,7),true,(35439/250000)⟩, ⟨areaIndex (4,5,6),true,(54421/500000)⟩,
   ⟨areaIndex (0,6,8),true,(132209/1000000)⟩, ⟨areaIndex (4,8,9),true,(141239/1000000)⟩, ⟨areaIndex (4,5,8),true,(122617/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(391113/1000000)⟩, ⟨areaIndex (5,7,8),true,(1966/15625)⟩, ⟨areaIndex (1,4,7),false,(561109/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[19, 497, 7, 8, 47, 1, 496],⟨areaIndex (6,7,8),true,(128881/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 497],⟨areaIndex (0,5,9),true,(710893/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 498],⟨areaIndex (1,5,9),true,(710893/1000000)⟩⟩, .regular ⟨.polynomial 54,[518, 13],⟨areaIndex (2,3,5),true,(362837/500000)⟩⟩,
   .regular ⟨.polynomial 55,[552, 10, 504],⟨areaIndex (0,5,8),true,(318209/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 543, 530],⟨areaIndex (1,2,3),true,(81939/250000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 540, 526],⟨areaIndex (1,2,4),true,(482967/1000000)⟩⟩, .regular ⟨.polynomial 2,[19, 539, 525],⟨areaIndex (1,2,5),true,(473957/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[533, 11, 41],⟨areaIndex (2,3,6),true,(453537/1000000)⟩⟩, .regular ⟨.polynomial 58,[529, 25, 513],⟨areaIndex (2,4,6),true,(383673/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[519, 47, 20],⟨areaIndex (3,5,7),true,(86991/250000)⟩⟩, .regular ⟨.polynomial 63,[19, 513, 21],⟨areaIndex (4,5,7),true,(341441/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(341441/1000000)⟩, ⟨areaIndex (3,5,7),true,(86991/250000)⟩, ⟨areaIndex (2,4,6),true,(383673/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(453537/1000000)⟩, ⟨areaIndex (1,2,5),true,(473957/1000000)⟩, ⟨areaIndex (1,2,4),true,(482967/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(81939/250000)⟩, ⟨areaIndex (0,5,8),true,(318209/1000000)⟩, ⟨areaIndex (2,3,5),true,(362837/500000)⟩,
   ⟨areaIndex (1,5,9),true,(710893/1000000)⟩, ⟨areaIndex (0,5,9),true,(710893/1000000)⟩, ⟨areaIndex (6,7,8),true,(128881/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 64,[516, 514, 11],⟨areaIndex (4,6,7),true,(314881/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 534, 6, 538, 490],⟨areaIndex (1,2,7),true,(35541/250000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 535, 539, 537, 491],⟨areaIndex (2,5,7),true,(10379/50000)⟩⟩, .regular ⟨.polynomial 8,[6, 536, 540, 5, 492],⟨areaIndex (2,6,7),true,(146809/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[552, 518, 550, 4, 27],⟨areaIndex (4,5,8),true,(61309/500000)⟩⟩, .regular ⟨.polynomial 68,[553, 18, 549, 5, 423],⟨areaIndex (4,5,6),true,(27211/250000)⟩⟩,
   .regular ⟨.polynomial 15,[567, 514, 563, 27, 505],⟨areaIndex (4,7,9),true,(158163/1000000)⟩⟩, .regular ⟨.polynomial 78,[570, 548, 28, 413, 48, 46, 509],⟨areaIndex (1,6,7),true,(268453/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[516, 574, 565, 10, 49, 541, 495],⟨areaIndex (0,6,7),true,(133071/500000)⟩⟩, .regular ⟨.polynomial 70,[10, 541, 31, 46, 530, 542, 35],⟨areaIndex (3,7,8),true,(16153/125000)⟩⟩,
   .regular ⟨.polynomial 21,[531, 45, 519, 47, 43, 542, 36],⟨areaIndex (3,8,9),true,(7259/50000)⟩⟩, .regular ⟨.polynomial 24,[46, 555, 556, 541, 565, 5, 509],⟨areaIndex (5,6,9),true,(69201/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(69201/500000)⟩, ⟨areaIndex (3,8,9),true,(7259/50000)⟩, ⟨areaIndex (3,7,8),true,(16153/125000)⟩,
   ⟨areaIndex (0,6,7),true,(133071/500000)⟩, ⟨areaIndex (1,6,7),true,(268453/1000000)⟩, ⟨areaIndex (4,7,9),true,(158163/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(27211/250000)⟩, ⟨areaIndex (4,5,8),true,(61309/500000)⟩, ⟨areaIndex (2,6,7),true,(146809/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(10379/50000)⟩, ⟨areaIndex (1,2,7),true,(35541/250000)⟩, ⟨areaIndex (4,6,7),true,(314881/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 26,[584, 64, 562, 22, 418, 45, 503],⟨areaIndex (0,3,7),true,(2653/20000)⟩⟩, .regular ⟨.polynomial 71,[577, 521, 46, 4, 55, 26, 513],⟨areaIndex (3,6,7),true,(106921/500000)⟩⟩,
   .regular ⟨.polynomial 31,[51, 522, 547, 39, 551, 35, 499],⟨areaIndex (3,4,7),true,(39981/250000)⟩⟩, .regular ⟨.polynomial 72,[20, 37, 563, 542, 19, 529, 41],⟨areaIndex (1,7,8),true,(216923/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 573, 535],⟨areaIndex (0,3,9),true,(6373/20000)⟩⟩, .regular ⟨.polynomial 80,[580, 577, 11],⟨areaIndex (0,4,5),true,(73711/250000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 575, 526],⟨areaIndex (0,6,9),true,(226071/500000)⟩⟩, .regular ⟨.polynomial 73,[17, 569, 556],⟨areaIndex (1,2,3),true,(82041/250000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 561, 527],⟨areaIndex (1,8,9),true,(402923/1000000)⟩⟩, .regular ⟨.polynomial 40,[558, 554, 6],⟨areaIndex (2,3,4),true,(86481/250000)⟩⟩,
   .regular ⟨.polynomial 74,[559, 18, 8],⟨areaIndex (2,3,6),true,(453651/1000000)⟩⟩, .regular ⟨.polynomial 42,[556, 549, 16],⟨areaIndex (2,4,9),true,(344163/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(344163/1000000)⟩, ⟨areaIndex (2,3,6),true,(453651/1000000)⟩, ⟨areaIndex (2,3,4),true,(86481/250000)⟩,
   ⟨areaIndex (1,8,9),true,(402923/1000000)⟩, ⟨areaIndex (1,2,3),true,(82041/250000)⟩, ⟨areaIndex (0,6,9),true,(226071/500000)⟩,
   ⟨areaIndex (0,4,5),true,(73711/250000)⟩, ⟨areaIndex (0,3,9),true,(6373/20000)⟩, ⟨areaIndex (1,7,8),true,(216923/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(39981/250000)⟩, ⟨areaIndex (3,6,7),true,(106921/500000)⟩, ⟨areaIndex (0,3,7),true,(2653/20000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 44,[20, 550, 532],⟨areaIndex (2,6,9),true,(332809/1000000)⟩⟩, .regular ⟨.polynomial 45,[546, 14, 534],⟨areaIndex (3,5,9),true,(16559/50000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 540, 48],⟨areaIndex (4,5,7),true,(170721/500000)⟩⟩, .regular ⟨.polynomial 79,[41, 500, 79],⟨areaIndex (4,5,9),false,(645967/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 47, 537],⟨areaIndex (4,5,9),true,(356857/1000000)⟩⟩, .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 52] ⟨areaIndex (1,4,6),true,(14217/100000)⟩,
   .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 444] ⟨areaIndex (2,6,8),true,(4943/25000)⟩, .regular ⟨.polynomial 49,[39],⟨areaIndex (3,4,5),false,(137163/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10],⟨areaIndex (2,4,5),false,(163519/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[453, 46, 24, 593, 16, 7, 552],⟨areaIndex (3,6,9),true,(226929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[534, 22, 15, 594, 607, 38, 588],⟨areaIndex (1,2,6),true,(288877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[534, 543, 592, 26, 606, 5, 529],⟨areaIndex (1,4,7),false,(561107/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(561107/1000000)⟩, ⟨areaIndex (1,2,6),true,(288877/1000000)⟩, ⟨areaIndex (3,6,9),true,(226929/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(163519/250000)⟩, ⟨areaIndex (3,4,5),false,(137163/500000)⟩, ⟨areaIndex (2,6,8),true,(4943/25000)⟩,
   ⟨areaIndex (1,4,6),true,(14217/100000)⟩, ⟨areaIndex (4,5,9),true,(356857/1000000)⟩, ⟨areaIndex (4,5,9),false,(645967/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(170721/500000)⟩, ⟨areaIndex (3,5,9),true,(16559/50000)⟩, ⟨areaIndex (2,6,9),true,(332809/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[535, 544, 593, 27, 43, 548, 545],⟨areaIndex (5,7,8),true,(5033/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[536, 545, 594, 28, 47, 25],⟨areaIndex (5,7,9),true,(123791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[535, 568, 582, 3, 583, 14, 9],⟨areaIndex (4,6,9),true,(391133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[3, 553, 23, 585, 587, 12],⟨areaIndex (4,5,8),true,(122619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 554, 24, 586, 585, 33],⟨areaIndex (4,8,9),true,(3531/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[535, 0, 20, 587, 610, 604, 22],⟨areaIndex (0,6,8),true,(66107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,7, true⟩,[460, 55, 34, 586, 448, 462],⟨areaIndex (0,6,7),false,(224427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[532, 28, 576, 580, 23, 48],⟨areaIndex (1,2,7),true,(35559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[533, 29, 577, 581, 21, 46],⟨areaIndex (2,6,7),true,(146829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[534, 30, 578, 582, 12, 13],⟨areaIndex (4,5,7),false,(472789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 9, 560, 6, 51, 50, 2],⟨areaIndex (1,2,8),true,(298167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[19, 556, 6, 7, 46, 60, 555],⟨areaIndex (6,7,8),true,(128889/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(128889/1000000)⟩, ⟨areaIndex (1,2,8),true,(298167/1000000)⟩, ⟨areaIndex (4,5,7),false,(472789/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(146829/1000000)⟩, ⟨areaIndex (1,2,7),true,(35559/250000)⟩, ⟨areaIndex (0,6,7),false,(224427/500000)⟩,
   ⟨areaIndex (0,6,8),true,(66107/500000)⟩, ⟨areaIndex (4,8,9),true,(3531/25000)⟩, ⟨areaIndex (4,5,8),true,(122619/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(391133/1000000)⟩, ⟨areaIndex (5,7,9),true,(123791/1000000)⟩, ⟨areaIndex (5,7,8),true,(5033/40000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 54,[575, 11],⟨areaIndex (2,3,5),true,(29027/40000)⟩⟩, .regular ⟨.polynomial 55,[609, 7, 561],⟨areaIndex (0,5,8),true,(159107/500000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 600, 587],⟨areaIndex (1,2,3),true,(82059/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 597, 583],⟨areaIndex (1,2,4),true,(484167/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 596, 582],⟨areaIndex (1,2,5),true,(474877/1000000)⟩⟩, .regular ⟨.polynomial 77,[590, 8, 39],⟨areaIndex (2,3,6),true,(453671/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[586, 23, 570],⟨areaIndex (2,4,6),true,(9593/25000)⟩⟩, .regular ⟨.polynomial 59,[52, 581, 17],⟨areaIndex (2,5,9),true,(424371/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[577, 46, 19],⟨areaIndex (3,5,7),true,(348049/1000000)⟩⟩, .regular ⟨.polynomial 81,[17, 16, 566],⟨areaIndex (4,5,9),true,(356859/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[574, 572, 10],⟨areaIndex (4,6,7),true,(314889/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 592, 7, 596, 548],⟨areaIndex (1,2,7),true,(142459/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(142459/1000000)⟩, ⟨areaIndex (4,6,7),true,(314889/1000000)⟩, ⟨areaIndex (4,5,9),true,(356859/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(348049/1000000)⟩, ⟨areaIndex (2,5,9),true,(424371/1000000)⟩, ⟨areaIndex (2,4,6),true,(9593/25000)⟩,
   ⟨areaIndex (2,3,6),true,(453671/1000000)⟩, ⟨areaIndex (1,2,5),true,(474877/1000000)⟩, ⟨areaIndex (1,2,4),true,(484167/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(82059/250000)⟩, ⟨areaIndex (0,5,8),true,(159107/500000)⟩, ⟨areaIndex (2,3,5),true,(29027/40000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 8,[6, 593, 597, 5, 549],⟨areaIndex (2,6,7),true,(146841/1000000)⟩⟩, .regular ⟨.polynomial 15,[622, 569, 618, 22, 560],⟨areaIndex (4,7,9),true,(79083/500000)⟩⟩,
   .regular ⟨.polynomial 18,[570, 628, 619, 7, 43, 595, 549],⟨areaIndex (0,6,7),true,(266159/1000000)⟩⟩, .regular ⟨.polynomial 70,[6, 595, 26, 41, 584, 596, 30],⟨areaIndex (3,7,8),true,(16157/125000)⟩⟩,
   .regular ⟨.polynomial 21,[585, 40, 573, 42, 38, 596, 31],⟨areaIndex (3,8,9),true,(145209/1000000)⟩⟩, .regular ⟨.polynomial 24,[41, 609, 610, 595, 619, 59, 563],⟨areaIndex (5,6,9),true,(138403/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[638, 28, 616, 76, 472, 40, 557],⟨areaIndex (0,3,7),true,(132659/1000000)⟩⟩, .regular ⟨.polynomial 71,[631, 575, 41, 4, 50, 80, 567],⟨areaIndex (3,6,7),true,(106937/500000)⟩⟩,
   .regular ⟨.polynomial 31,[46, 576, 601, 34, 605, 29, 553],⟨areaIndex (3,4,7),true,(19993/125000)⟩⟩, .regular ⟨.polynomial 72,[17, 32, 617, 596, 16, 583, 36],⟨areaIndex (1,7,8),true,(108651/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 627, 589],⟨areaIndex (0,3,9),true,(318659/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 628, 579],⟨areaIndex (0,6,9),true,(452159/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(452159/1000000)⟩, ⟨areaIndex (0,3,9),true,(318659/1000000)⟩, ⟨areaIndex (1,7,8),true,(108651/500000)⟩,
   ⟨areaIndex (3,4,7),true,(19993/125000)⟩, ⟨areaIndex (3,6,7),true,(106937/500000)⟩, ⟨areaIndex (0,3,7),true,(132659/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(138403/1000000)⟩, ⟨areaIndex (3,8,9),true,(145209/1000000)⟩, ⟨areaIndex (3,7,8),true,(16157/125000)⟩,
   ⟨areaIndex (0,6,7),true,(266159/1000000)⟩, ⟨areaIndex (4,7,9),true,(79083/500000)⟩, ⟨areaIndex (2,6,7),true,(146841/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 73,[12, 622, 609],⟨areaIndex (1,2,3),true,(328459/1000000)⟩⟩, .regular ⟨.polynomial 37,[619, 3, 587],⟨areaIndex (1,4,7),true,(201651/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 615, 581],⟨areaIndex (1,8,9),true,(201651/500000)⟩⟩, .regular ⟨.polynomial 40,[612, 608, 6],⟨areaIndex (2,3,4),true,(43243/125000)⟩⟩,
   .regular ⟨.polynomial 74,[613, 15, 8],⟨areaIndex (2,3,6),true,(90743/200000)⟩⟩, .regular ⟨.polynomial 42,[610, 603, 15],⟨areaIndex (2,4,9),true,(172083/500000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 604, 586],⟨areaIndex (2,6,9),true,(332841/1000000)⟩⟩, .regular ⟨.polynomial 45,[600, 14, 588],⟨areaIndex (3,5,9),true,(331209/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[34, 553, 42],⟨areaIndex (4,5,9),false,(322967/500000)⟩⟩, .support 48 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [2, 495] ⟨areaIndex (2,6,8),true,(197739/1000000)⟩,
   .regular ⟨.polynomial 49,[33],⟨areaIndex (3,4,5),false,(10973/40000)⟩⟩, .regular ⟨.polynomial 50,[7],⟨areaIndex (2,4,5),false,(81757/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(81757/125000)⟩, ⟨areaIndex (3,4,5),false,(10973/40000)⟩, ⟨areaIndex (2,6,8),true,(197739/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(322967/500000)⟩, ⟨areaIndex (3,5,9),true,(331209/1000000)⟩, ⟨areaIndex (2,6,9),true,(332841/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(172083/500000)⟩, ⟨areaIndex (2,3,6),true,(90743/200000)⟩, ⟨areaIndex (2,3,4),true,(43243/125000)⟩,
   ⟨areaIndex (1,8,9),true,(201651/500000)⟩, ⟨areaIndex (1,4,7),true,(201651/500000)⟩, ⟨areaIndex (1,2,3),true,(328459/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[504, 97, 21, 644, 13, 4, 603],⟨areaIndex (3,6,9),true,(56737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[585, 19, 13, 645, 658, 32, 639],⟨areaIndex (1,2,6),true,(144679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[585, 594, 643, 23, 36, 598, 595],⟨areaIndex (5,7,8),true,(62913/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[584, 617, 631, 1, 632, 9, 29],⟨areaIndex (4,6,9),true,(391143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[52, 602, 18, 634, 633, 26],⟨areaIndex (4,8,9),true,(141241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[578, 20, 622, 626, 16, 37],⟨areaIndex (1,2,7),true,(71249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[579, 21, 623, 627, 13, 35],⟨areaIndex (2,6,7),true,(4589/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[580, 22, 624, 628, 7, 8],⟨areaIndex (4,5,7),false,(59097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[496, 5, 28, 613, 664, 662, 498],⟨areaIndex (0,1,8),true,(5709/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 6, 607, 53, 41, 40, 3],⟨areaIndex (1,2,8),true,(298813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[2, 7, 608, 54, 642, 58],⟨areaIndex (1,4,8),false,(111517/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[3, 8, 609, 55, 3],⟨areaIndex (4,5,8),false,(5079/20000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(5079/20000)⟩, ⟨areaIndex (1,4,8),false,(111517/500000)⟩, ⟨areaIndex (1,2,8),true,(298813/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(5709/50000)⟩, ⟨areaIndex (4,5,7),false,(59097/125000)⟩, ⟨areaIndex (2,6,7),true,(4589/31250)⟩,
   ⟨areaIndex (1,2,7),true,(71249/500000)⟩, ⟨areaIndex (4,8,9),true,(141241/1000000)⟩, ⟨areaIndex (4,6,9),true,(391143/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(62913/500000)⟩, ⟨areaIndex (1,2,6),true,(144679/500000)⟩, ⟨areaIndex (3,6,9),true,(56737/250000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[15, 605, 7, 56, 37, 109, 604],⟨areaIndex (6,7,8),true,(32223/250000)⟩⟩, .regular ⟨.polynomial 54,[624, 10],⟨areaIndex (2,3,5),true,(181419/250000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 644, 630],⟨areaIndex (1,2,4),true,(484813/1000000)⟩⟩, .regular ⟨.polynomial 2,[13, 643, 629],⟨areaIndex (1,2,5),true,(237679/500000)⟩⟩,
   .regular ⟨.polynomial 77,[637, 9, 32],⟨areaIndex (2,3,6),true,(226861/500000)⟩⟩, .regular ⟨.polynomial 58,[633, 19, 617],⟨areaIndex (2,4,6),true,(383739/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[62, 13, 611],⟨areaIndex (4,5,9),true,(17843/50000)⟩⟩, .regular ⟨.polynomial 64,[619, 617, 6],⟨areaIndex (4,6,7),true,(78723/250000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 637, 641, 639, 593],⟨areaIndex (2,5,7),true,(207581/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 638, 642, 3, 594],⟨areaIndex (2,6,7),true,(146853/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[667, 614, 663, 18, 605],⟨areaIndex (4,7,9),true,(158167/1000000)⟩⟩, .regular ⟨.polynomial 69,[7, 35, 51, 676, 661, 667, 598],⟨areaIndex (0,2,6),true,(138479/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(138479/500000)⟩, ⟨areaIndex (4,7,9),true,(158167/1000000)⟩, ⟨areaIndex (2,6,7),true,(146853/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(207581/1000000)⟩, ⟨areaIndex (4,6,7),true,(78723/250000)⟩, ⟨areaIndex (4,5,9),true,(17843/50000)⟩,
   ⟨areaIndex (2,4,6),true,(383739/1000000)⟩, ⟨areaIndex (2,3,6),true,(226861/500000)⟩, ⟨areaIndex (1,2,5),true,(237679/500000)⟩,
   ⟨areaIndex (1,2,4),true,(484813/1000000)⟩, ⟨areaIndex (2,3,5),true,(181419/250000)⟩, ⟨areaIndex (6,7,8),true,(32223/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 82,[617, 9, 633, 656, 52, 654, 602],⟨areaIndex (2,5,8),true,(45953/200000)⟩⟩, .regular ⟨.polynomial 78,[672, 650, 21, 515, 37, 35, 611],⟨areaIndex (1,6,7),true,(33631/125000)⟩⟩,
   .regular ⟨.polynomial 83,[673, 35, 22, 17, 38, 656, 612],⟨areaIndex (1,6,8),true,(7063/50000)⟩⟩, .regular ⟨.polynomial 18,[619, 677, 668, 9, 39, 644, 598],⟨areaIndex (0,6,7),true,(133083/500000)⟩⟩,
   .regular ⟨.polynomial 21,[633, 34, 621, 36, 32, 644, 28],⟨areaIndex (3,8,9),true,(145221/1000000)⟩⟩, .regular ⟨.polynomial 26,[685, 75, 663, 123, 519, 33, 604],⟨areaIndex (0,3,7),true,(132663/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[38, 622, 647, 29, 651, 26, 599],⟨areaIndex (3,4,7),true,(9997/62500)⟩⟩, .regular ⟨.polynomial 72,[16, 28, 663, 642, 15, 629, 31],⟨areaIndex (1,7,8),true,(108751/500000)⟩⟩,
   .regular ⟨.polynomial 84,[8, 676, 646],⟨areaIndex (0,2,5),true,(231479/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 674, 636],⟨areaIndex (0,3,9),true,(318663/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 675, 626],⟨areaIndex (0,6,9),true,(226083/500000)⟩⟩, .regular ⟨.polynomial 37,[665, 3, 633],⟨areaIndex (1,4,7),true,(201751/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(201751/500000)⟩, ⟨areaIndex (0,6,9),true,(226083/500000)⟩, ⟨areaIndex (0,3,9),true,(318663/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(231479/500000)⟩, ⟨areaIndex (1,7,8),true,(108751/500000)⟩, ⟨areaIndex (3,4,7),true,(9997/62500)⟩,
   ⟨areaIndex (0,3,7),true,(132663/1000000)⟩, ⟨areaIndex (3,8,9),true,(145221/1000000)⟩, ⟨areaIndex (0,6,7),true,(133083/500000)⟩,
   ⟨areaIndex (1,6,8),true,(7063/50000)⟩, ⟨areaIndex (1,6,7),true,(33631/125000)⟩, ⟨areaIndex (2,5,8),true,(45953/200000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 85,[0, 614, 13],⟨areaIndex (1,7,9),false,(58013/200000)⟩⟩, .regular ⟨.polynomial 86,[665, 10, 633],⟨areaIndex (1,5,8),true,(16363/50000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 663, 630],⟨areaIndex (1,6,9),true,(56881/125000)⟩⟩, .regular ⟨.polynomial 39,[7, 664, 630],⟨areaIndex (1,8,9),true,(201751/500000)⟩⟩,
   .regular ⟨.polynomial 40,[661, 657, 9],⟨areaIndex (2,3,4),true,(10811/31250)⟩⟩, .regular ⟨.polynomial 42,[658, 651, 18],⟨areaIndex (2,4,9),true,(344167/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 652, 88],⟨areaIndex (2,5,9),true,(106093/250000)⟩⟩, .regular ⟨.polynomial 44,[21, 653, 635],⟨areaIndex (2,6,9),true,(332853/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[649, 15, 637],⟨areaIndex (3,5,9),true,(331221/1000000)⟩⟩, .support 87 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 628] ⟨areaIndex (0,2,9),true,(31313/250000)⟩,
   .support 75 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [26, 94] ⟨areaIndex (1,4,6),true,(4443/31250)⟩, .regular ⟨.polynomial 49,[33],⟨areaIndex (3,4,5),false,(68581/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(68581/250000)⟩, ⟨areaIndex (1,4,6),true,(4443/31250)⟩, ⟨areaIndex (0,2,9),true,(31313/250000)⟩,
   ⟨areaIndex (3,5,9),true,(331221/1000000)⟩, ⟨areaIndex (2,6,9),true,(332853/1000000)⟩, ⟨areaIndex (2,5,9),true,(106093/250000)⟩,
   ⟨areaIndex (2,4,9),true,(344167/1000000)⟩, ⟨areaIndex (2,3,4),true,(10811/31250)⟩, ⟨areaIndex (1,8,9),true,(201751/500000)⟩,
   ⟨areaIndex (1,6,9),true,(56881/125000)⟩, ⟨areaIndex (1,5,8),true,(16363/50000)⟩, ⟨areaIndex (1,7,9),false,(58013/200000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 50,[7],⟨areaIndex (2,4,5),false,(20439/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[553, 146, 21, 693, 15, 4, 652],⟨areaIndex (3,6,9),true,(56739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[634, 68, 15, 694, 707, 34, 688],⟨areaIndex (1,2,6),true,(36201/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[634, 643, 692, 23, 706, 4, 629],⟨areaIndex (1,4,7),false,(280553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,2,5, false⟩,[635, 644, 693, 24, 19, 666, 622],⟨areaIndex (2,5,7),false,(107899/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[634, 667, 681, 2, 682, 11, 34],⟨areaIndex (4,6,9),true,(97787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[635, 668, 682, 3, 14, 663, 647],⟨areaIndex (6,8,9),true,(15291/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[3, 653, 23, 685, 633, 18],⟨areaIndex (1,8,9),false,(617471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[4, 654, 24, 686, 40, 7, 3],⟨areaIndex (2,5,8),false,(214993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,6,9, true⟩,[5, 655, 25, 687, 18, 621, 649],⟨areaIndex (6,8,9),false,(331601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[636, 53, 18, 688, 636],⟨areaIndex (4,8,9),false,(11101/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,4, true⟩,[561, 156, 33, 687, 638, 23],⟨areaIndex (1,4,6),false,(42391/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,4,6),false,(42391/100000)⟩, ⟨areaIndex (4,8,9),false,(11101/31250)⟩, ⟨areaIndex (6,8,9),false,(331601/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(214993/500000)⟩, ⟨areaIndex (1,8,9),false,(617471/1000000)⟩, ⟨areaIndex (6,8,9),true,(15291/100000)⟩,
   ⟨areaIndex (4,6,9),true,(97787/250000)⟩, ⟨areaIndex (2,5,7),false,(107899/250000)⟩, ⟨areaIndex (1,4,7),false,(280553/500000)⟩,
   ⟨areaIndex (1,2,6),true,(36201/125000)⟩, ⟨areaIndex (3,6,9),true,(56739/250000)⟩, ⟨areaIndex (2,4,5),false,(20439/31250)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,4,8, false⟩,[562, 157, 34, 688, 49, 48, 658],⟨areaIndex (4,6,8),false,(202817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[634, 30, 678, 682, 12, 13],⟨areaIndex (4,5,7),false,(472771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[0, 59, 660, 106, 641, 564],⟨areaIndex (1,5,8),false,(554633/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(554633/1000000)⟩, ⟨areaIndex (4,5,7),false,(472771/1000000)⟩, ⟨areaIndex (4,6,8),false,(202817/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(3243576607/31250000000)⟩,
   ⟨areaIndex (0,1,9),false,(11162465901/31250000000)⟩, ⟨areaIndex (0,2,4),true,(136566818361/250000000000)⟩, ⟨areaIndex (0,2,6),true,(138479/500000)⟩,
   ⟨areaIndex (0,2,6),false,(573523/1000000)⟩, ⟨areaIndex (0,2,9),true,(31313/250000)⟩, ⟨areaIndex (0,2,9),false,(15507173127/31250000000)⟩,
   ⟨areaIndex (0,4,5),true,(73711/250000)⟩, ⟨areaIndex (0,4,5),false,(148371268539/250000000000)⟩, ⟨areaIndex (0,4,9),false,(439678041903/500000000000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(32062235577/125000000000)⟩, ⟨areaIndex (0,5,9),true,(710893/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(879357/1000000)⟩, ⟨areaIndex (0,6,7),false,(224427/500000)⟩, ⟨areaIndex (0,6,9),true,(226083/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(484813/1000000)⟩, ⟨areaIndex (1,2,4),false,(192683/250000)⟩,
   ⟨areaIndex (1,2,5),true,(237679/500000)⟩, ⟨areaIndex (1,2,5),false,(192683/250000)⟩, ⟨areaIndex (1,2,6),true,(36201/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(2489804139/6250000000)⟩, ⟨areaIndex (1,4,6),true,(4443/31250)⟩,
   ⟨areaIndex (1,4,6),false,(42391/100000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),false,(85173318199/100000000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(16363/50000)⟩, ⟨areaIndex (1,5,8),false,(554633/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(710893/1000000)⟩, ⟨areaIndex (1,5,9),false,(949792712653/1000000000000)⟩, ⟨areaIndex (1,6,9),true,(56881/125000)⟩,
   ⟨areaIndex (1,6,9),false,(169227814801/250000000000)⟩, ⟨areaIndex (1,8,9),false,(617471/1000000)⟩, ⟨areaIndex (2,3,4),true,(10811/31250)⟩,
   ⟨areaIndex (2,3,4),false,(132587821/250000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(458097/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(20439/31250)⟩, ⟨areaIndex (2,4,6),true,(383739/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(344167/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(45953/200000)⟩, ⟨areaIndex (2,5,8),false,(214993/500000)⟩, ⟨areaIndex (2,5,9),true,(106093/250000)⟩,
   ⟨areaIndex (2,5,9),false,(723558701503/1000000000000)⟩, ⟨areaIndex (2,6,9),true,(332853/1000000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(9997/62500)⟩, ⟨areaIndex (3,4,7),false,(10761/31250)⟩, ⟨areaIndex (3,6,9),true,(56739/250000)⟩,
   ⟨areaIndex (4,5,6),true,(27211/250000)⟩, ⟨areaIndex (4,5,6),false,(74033864333/250000000000)⟩, ⟨areaIndex (4,5,9),true,(17843/50000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),false,(202817/1000000)⟩, ⟨areaIndex (4,6,9),true,(97787/250000)⟩,
   ⟨areaIndex (4,8,9),true,(141241/1000000)⟩, ⟨areaIndex (4,8,9),false,(11101/31250)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(15291/100000)⟩, ⟨areaIndex (6,8,9),false,(331601/1000000)⟩]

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
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhpStage2
