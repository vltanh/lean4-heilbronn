module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(689307/1000000)), ((106957/1000000),(201211/500000)), ((123107/250000),(204899/250000)), ((60691/100000),(907/1000)), ((21391/200000),(350971/500000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21803/50000),(204899/250000)), ((26099/200000),(574663/1000000)), ((49987/250000),(10366/15625)), ((318753/1000000),(85177/100000)), ((41501/50000),(1)), ((78301/200000),(28951/40000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(8639790757/10000000000)⟩, ⟨areaIndex (2,4,9),false,(31462708823/40000000000)⟩, ⟨areaIndex (2,3,5),false,(238551049/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(38818232107/40000000000)⟩, ⟨areaIndex (1,4,9),false,(17860888951/20000000000)⟩, ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(893043/1000000)⟩, ⟨areaIndex (1,2,9),false,(20631611689/40000000000)⟩, ⟨areaIndex (1,2,5),false,(712639/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(712639/1000000)⟩, ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,5,9),false,(173901/200000)⟩,
   ⟨areaIndex (0,3,5),false,(173901/200000)⟩, ⟨areaIndex (0,3,4),false,(32742001347/40000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(35632140999/50000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(60691/100000)⟩, ⟨areaIndex (1,3,4),true,(4073917/12500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(18254754281/50000000000)⟩, ⟨areaIndex (0,1,9),true,(13623030647/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (8639790757/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (31462708823/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (238551049/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38818232107/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (17860888951/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990052999/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,3,4) true (893043/1000000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.1
        have hb := (hbox 1).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (20631611689/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (712639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (712639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (646363573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (173901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (173901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (32742001347/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (35632140999/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60691/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (4073917/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (18254754281/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (13623030647/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (36290183831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 2 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 1 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 4 1 2 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 1 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,5,9) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (5,7,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((-1),[(2,8,9),(1,2,9)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(1,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .fan (1,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 42, 30],⟨areaIndex (1,2,7),false,(329791/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 34, 31],⟨areaIndex (5,7,9),false,(33899/50000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 34, 61, 49, 16],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 33, 38, 35, 4],⟨areaIndex (2,5,7),true,(57521/500000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 28, 36, 32, 6],⟨areaIndex (4,5,9),true,(94831/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 21, 37, 23, 3],⟨areaIndex (2,5,8),true,(55489/500000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 1, 38, 32, 7],⟨areaIndex (3,5,9),true,(93267/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 63, 41, 70, 50, 67, 20],⟨areaIndex (1,2,8),true,(46897/500000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 5, 50, 48, 52, 4, 8],⟨areaIndex (1,3,7),true,(101121/1000000)⟩⟩, .regular ⟨.polynomial 9,[57, 35, 39, 55, 51, 50, 16],⟨areaIndex (3,4,7),true,(125837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 52, 56, 40, 59, 33, 20],⟨areaIndex (4,7,9),true,(127179/1000000)⟩⟩, .regular ⟨.polynomial 11,[59, 2, 50],⟨areaIndex (1,2,3),true,(287121/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(287121/1000000)⟩, ⟨areaIndex (4,7,9),true,(127179/1000000)⟩, ⟨areaIndex (3,4,7),true,(125837/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(101121/1000000)⟩, ⟨areaIndex (1,2,8),true,(46897/500000)⟩, ⟨areaIndex (3,5,9),true,(93267/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55489/500000)⟩, ⟨areaIndex (4,5,9),true,(94831/1000000)⟩, ⟨areaIndex (2,5,7),true,(57521/500000)⟩,
   ⟨areaIndex (1,2,5),true,(130387/1000000)⟩, ⟨areaIndex (5,7,9),false,(33899/50000)⟩, ⟨areaIndex (1,2,7),false,(329791/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 55, 46],⟨areaIndex (1,2,4),true,(139897/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 48, 3],⟨areaIndex (2,3,4),true,(311837/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 8, 34],⟨areaIndex (2,4,5),true,(148489/500000)⟩⟩, .regular ⟨.polynomial 15,[50, 45, 4],⟨areaIndex (2,4,9),true,(313179/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 16, 46],⟨areaIndex (5,7,9),false,(327969/500000)⟩⟩, .regular ⟨.polynomial 17,[80],⟨areaIndex (0,3,4),false,(16371/20000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,9),false,(351511/500000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(686821/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[52],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [59, 31] ⟨areaIndex (1,3,8),true,(102719/1000000)⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [43, 5] ⟨areaIndex (4,5,9),true,(100107/1000000)⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (1,2,5),true,(287121/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(287121/1000000)⟩, ⟨areaIndex (4,5,9),true,(100107/1000000)⟩, ⟨areaIndex (1,3,8),true,(102719/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(686821/1000000)⟩, ⟨areaIndex (2,4,9),false,(351511/500000)⟩,
   ⟨areaIndex (0,3,4),false,(16371/20000)⟩, ⟨areaIndex (5,7,9),false,(327969/500000)⟩, ⟨areaIndex (2,4,9),true,(313179/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(148489/500000)⟩, ⟨areaIndex (2,3,4),true,(311837/1000000)⟩, ⟨areaIndex (1,2,4),true,(139897/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (2,3,4),false,(351511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[9, 54, 80, 83, 91, 15, 14],⟨areaIndex (1,2,8),true,(136277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[40, 53, 80, 84, 79, 51, 45],⟨areaIndex (7,8,9),true,(56447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[40, 45, 79, 81, 87, 57, 55],⟨areaIndex (3,4,8),true,(56447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,3, true⟩,[39, 64, 73, 2, 93, 90, 12],⟨areaIndex (0,3,8),false,(533583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[40, 65, 74, 3, 78, 35],⟨areaIndex (1,8,9),false,(623549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[41, 66, 75, 4, 42, 5],⟨areaIndex (2,3,8),false,(150971/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[40, 63, 75, 81, 79, 19, 59],⟨areaIndex (3,4,7),true,(174453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[41, 64, 76, 82, 12, 72, 56],⟨areaIndex (3,7,8),true,(128289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 5, 78, 13, 97, 92, 89],⟨areaIndex (0,5,8),true,(112369/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(112369/1000000)⟩, ⟨areaIndex (3,7,8),true,(128289/1000000)⟩, ⟨areaIndex (3,4,7),true,(174453/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(150971/250000)⟩, ⟨areaIndex (1,8,9),false,(623549/1000000)⟩, ⟨areaIndex (0,3,8),false,(533583/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(56447/500000)⟩, ⟨areaIndex (7,8,9),true,(56447/500000)⟩, ⟨areaIndex (1,2,8),true,(136277/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(351511/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 2, 71, 75, 76, 21],⟨areaIndex (2,5,7),true,(32773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 3, 72, 76, 12, 65],⟨areaIndex (3,5,7),false,(654731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 4, 73, 77, 18, 12],⟨areaIndex (4,5,7),false,(545587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 5, 74, 78, 39, 32, 16],⟨areaIndex (5,7,9),false,(304907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 65, 34, 78, 16, 85],⟨areaIndex (1,5,8),true,(1037/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 6, 72, 80, 17, 86, 0],⟨areaIndex (1,5,7),true,(220161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[42, 58, 71, 36, 28, 70, 68],⟨areaIndex (3,4,8),true,(23311/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 61, 8, 68, 31, 19, 91],⟨areaIndex (1,2,8),true,(158609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 62, 9, 69, 89, 2],⟨areaIndex (1,5,8),true,(117479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 63, 64, 65, 71, 38, 68],⟨areaIndex (3,8,9),true,(18609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 17, 62, 64, 9, 78],⟨areaIndex (2,5,8),true,(125831/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 97, 63],⟨areaIndex (0,5,9),true,(298369/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(298369/1000000)⟩, ⟨areaIndex (2,5,8),true,(125831/1000000)⟩, ⟨areaIndex (3,8,9),true,(18609/200000)⟩,
   ⟨areaIndex (1,5,8),true,(117479/1000000)⟩, ⟨areaIndex (1,2,8),true,(158609/1000000)⟩, ⟨areaIndex (3,4,8),true,(23311/200000)⟩,
   ⟨areaIndex (1,5,7),true,(220161/1000000)⟩, ⟨areaIndex (1,5,8),true,(1037/10000)⟩, ⟨areaIndex (5,7,9),false,(304907/500000)⟩,
   ⟨areaIndex (4,5,7),false,(545587/1000000)⟩, ⟨areaIndex (3,5,7),false,(654731/1000000)⟩, ⟨areaIndex (2,5,7),true,(32773/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[4, 91, 82],⟨areaIndex (1,2,4),true,(344609/1000000)⟩⟩, .regular ⟨.polynomial 27,[88, 84, 15],⟨areaIndex (2,3,4),true,(360453/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 81, 15],⟨areaIndex (2,3,8),true,(314289/1000000)⟩⟩, .regular ⟨.polynomial 29,[85, 4, 71],⟨areaIndex (2,4,5),true,(311831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[83, 82, 23],⟨areaIndex (2,8,9),true,(149447/500000)⟩⟩, .regular ⟨.polynomial 31,[71, 69, 24],⟨areaIndex (5,7,9),true,(149447/500000)⟩⟩,
   .regular ⟨.polynomial 32,[94, 89, 93, 2, 27],⟨areaIndex (2,5,7),true,(133057/1000000)⟩⟩, .regular ⟨.polynomial 33,[100, 78, 46, 48, 17],⟨areaIndex (1,3,9),true,(25153/250000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 82, 93, 84, 29],⟨areaIndex (3,5,9),true,(104109/1000000)⟩⟩, .regular ⟨.polynomial 35,[119, 89, 9, 33, 60],⟨areaIndex (0,2,5),true,(77391/500000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 1, 90, 86, 33],⟨areaIndex (4,5,9),true,(106953/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 75, 91, 77, 19],⟨areaIndex (2,5,8),true,(12613/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12613/100000)⟩, ⟨areaIndex (4,5,9),true,(106953/1000000)⟩, ⟨areaIndex (0,2,5),true,(77391/500000)⟩,
   ⟨areaIndex (3,5,9),true,(104109/1000000)⟩, ⟨areaIndex (1,3,9),true,(25153/250000)⟩, ⟨areaIndex (2,5,7),true,(133057/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(149447/500000)⟩, ⟨areaIndex (2,8,9),true,(149447/500000)⟩, ⟨areaIndex (2,4,5),true,(311831/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(314289/1000000)⟩, ⟨areaIndex (2,3,4),true,(360453/1000000)⟩, ⟨areaIndex (1,2,4),true,(344609/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[97, 1, 92, 86, 41],⟨areaIndex (3,5,9),true,(52977/500000)⟩⟩, .regular ⟨.polynomial 36,[117, 93, 15, 3, 116, 1, 36],⟨areaIndex (0,8,9),true,(99971/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[85, 38, 104, 102, 6, 7, 62],⟨areaIndex (1,3,7),true,(7569/62500)⟩⟩, .regular ⟨.polynomial 37,[2, 97, 95, 20, 100, 83, 38],⟨areaIndex (4,8,9),true,(109583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 2, 80],⟨areaIndex (0,5,9),true,(15267/50000)⟩⟩, .regular ⟨.polynomial 11,[113, 2, 104],⟨areaIndex (1,2,3),true,(9597/31250)⟩⟩,
   .regular ⟨.polynomial 14,[100, 6, 86],⟨areaIndex (2,4,5),true,(31213/100000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(68787/100000)⟩⟩,
   .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 78] ⟨areaIndex (1,3,8),true,(115711/1000000)⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [16, 76] ⟨areaIndex (1,8,9),true,(148193/1000000)⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [91, 30] ⟨areaIndex (4,5,9),true,(112687/1000000)⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(9597/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(9597/31250)⟩, ⟨areaIndex (4,5,9),true,(112687/1000000)⟩, ⟨areaIndex (1,8,9),true,(148193/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(115711/1000000)⟩, ⟨areaIndex (2,4,9),false,(68787/100000)⟩, ⟨areaIndex (2,4,5),true,(31213/100000)⟩,
   ⟨areaIndex (1,2,3),true,(9597/31250)⟩, ⟨areaIndex (0,5,9),true,(15267/50000)⟩, ⟨areaIndex (4,8,9),true,(109583/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(7569/62500)⟩, ⟨areaIndex (0,8,9),true,(99971/1000000)⟩, ⟨areaIndex (3,5,9),true,(52977/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[22],⟨areaIndex (2,4,5),false,(639547/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,3,4),false,(68787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[83, 108, 117, 30, 84, 0],⟨areaIndex (2,3,8),false,(296343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[84, 109, 118, 31, 19, 112, 101],⟨areaIndex (3,8,9),true,(93993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[83, 106, 118, 124, 122, 26, 102],⟨areaIndex (3,4,7),true,(91609/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[84, 107, 119, 125, 8, 26, 1],⟨areaIndex (3,7,8),true,(137629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[83, 103, 33, 9, 120, 101, 24],⟨areaIndex (7,8,9),true,(117063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[83, 15, 9, 122, 141, 133, 14],⟨areaIndex (0,5,8),true,(14389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 3, 115, 119, 120, 13],⟨areaIndex (2,5,7),true,(34007/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 4, 116, 120, 56, 109],⟨areaIndex (3,5,7),false,(324587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 5, 117, 121, 9, 56],⟨areaIndex (4,5,7),false,(101597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 6, 118, 122, 83, 22, 12],⟨areaIndex (5,7,9),false,(600799/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(600799/1000000)⟩, ⟨areaIndex (4,5,7),false,(101597/200000)⟩, ⟨areaIndex (3,5,7),false,(324587/500000)⟩,
   ⟨areaIndex (2,5,7),true,(34007/250000)⟩, ⟨areaIndex (0,5,8),true,(14389/125000)⟩, ⟨areaIndex (7,8,9),true,(117063/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(137629/1000000)⟩, ⟨areaIndex (3,4,7),true,(91609/500000)⟩, ⟨areaIndex (3,8,9),true,(93993/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(296343/500000)⟩, ⟨areaIndex (2,3,4),false,(68787/100000)⟩, ⟨areaIndex (2,4,5),false,(639547/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 6, 115, 123, 12, 129, 39],⟨areaIndex (1,5,7),true,(23831/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[85, 31, 115, 4, 35, 113, 111],⟨areaIndex (3,4,7),true,(7421/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[86, 102, 33, 26, 36, 114, 112],⟨areaIndex (3,4,8),true,(121789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 105, 9, 112, 132, 2],⟨areaIndex (1,5,8),true,(24217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 106, 107, 108, 39, 16, 136],⟨areaIndex (1,2,8),true,(8913/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 107, 108, 109, 115, 28, 112],⟨areaIndex (3,8,9),true,(95371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 106, 108, 9, 122],⟨areaIndex (2,5,8),true,(128483/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 29, 107],⟨areaIndex (0,5,9),true,(308083/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 135, 126],⟨areaIndex (1,2,4),true,(18213/50000)⟩⟩, .regular ⟨.polynomial 40,[24, 136, 6],⟨areaIndex (1,3,4),true,(661/2000)⟩⟩,
   .regular ⟨.polynomial 27,[133, 129, 8],⟨areaIndex (2,3,4),true,(14861/40000)⟩⟩, .regular ⟨.polynomial 28,[134, 126, 17],⟨areaIndex (2,3,8),true,(323629/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(323629/1000000)⟩, ⟨areaIndex (2,3,4),true,(14861/40000)⟩, ⟨areaIndex (1,3,4),true,(661/2000)⟩,
   ⟨areaIndex (1,2,4),true,(18213/50000)⟩, ⟨areaIndex (0,5,9),true,(308083/1000000)⟩, ⟨areaIndex (2,5,8),true,(128483/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(95371/1000000)⟩, ⟨areaIndex (1,2,8),true,(8913/50000)⟩, ⟨areaIndex (1,5,8),true,(24217/200000)⟩,
   ⟨areaIndex (3,4,8),true,(121789/1000000)⟩, ⟨areaIndex (3,4,7),true,(7421/40000)⟩, ⟨areaIndex (1,5,7),true,(23831/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[130, 5, 116],⟨areaIndex (2,4,5),true,(314483/1000000)⟩⟩, .regular ⟨.polynomial 30,[128, 127, 18],⟨areaIndex (2,8,9),true,(303063/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[116, 114, 19],⟨areaIndex (5,7,9),true,(303063/1000000)⟩⟩, .regular ⟨.polynomial 32,[139, 134, 138, 2, 25],⟨areaIndex (2,5,7),true,(68173/500000)⟩⟩,
   .regular ⟨.polynomial 33,[145, 123, 37, 39, 18],⟨areaIndex (1,3,9),true,(106711/1000000)⟩⟩, .regular ⟨.polynomial 34,[141, 127, 138, 129, 27],⟨areaIndex (3,5,9),true,(53201/500000)⟩⟩,
   .regular ⟨.polynomial 35,[164, 134, 10, 30, 105],⟨areaIndex (0,2,5),true,(41/250)⟩⟩, .regular ⟨.polynomial 41,[31, 1, 148, 135, 78],⟨areaIndex (1,5,9),true,(50041/100000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 120, 136, 122, 20],⟨areaIndex (2,5,8),true,(32133/250000)⟩⟩, .regular ⟨.polynomial 6,[142, 34, 137, 131, 37],⟨areaIndex (3,5,9),true,(13633/125000)⟩⟩,
   .regular ⟨.polynomial 36,[162, 138, 16, 3, 161, 1, 81],⟨areaIndex (0,8,9),true,(101583/1000000)⟩⟩, .regular ⟨.polynomial 8,[130, 35, 149, 147, 6, 7, 107],⟨areaIndex (1,3,7),true,(623/5000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(623/5000)⟩, ⟨areaIndex (0,8,9),true,(101583/1000000)⟩, ⟨areaIndex (3,5,9),true,(13633/125000)⟩,
   ⟨areaIndex (2,5,8),true,(32133/250000)⟩, ⟨areaIndex (1,5,9),true,(50041/100000)⟩, ⟨areaIndex (0,2,5),true,(41/250)⟩,
   ⟨areaIndex (3,5,9),true,(53201/500000)⟩, ⟨areaIndex (1,3,9),true,(106711/1000000)⟩, ⟨areaIndex (2,5,7),true,(68173/500000)⟩,
   ⟨areaIndex (5,7,9),true,(303063/1000000)⟩, ⟨areaIndex (2,8,9),true,(303063/1000000)⟩, ⟨areaIndex (2,4,5),true,(314483/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[2, 142, 140, 21, 145, 128, 83],⟨areaIndex (4,8,9),true,(56953/500000)⟩⟩, .regular ⟨.polynomial 38,[29, 2, 125],⟨areaIndex (0,5,9),true,(61939/200000)⟩⟩,
   .regular ⟨.polynomial 11,[158, 2, 149],⟨areaIndex (1,2,3),true,(1553/5000)⟩⟩, .regular ⟨.polynomial 14,[145, 6, 131],⟨areaIndex (2,4,5),true,(78633/250000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(171367/250000)⟩⟩, .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 123] ⟨areaIndex (1,3,8),true,(2383/20000)⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [135, 30] ⟨areaIndex (4,5,9),true,(23029/200000)⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(1553/5000)⟩⟩,
   .regular ⟨.polynomial 24,[21],⟨areaIndex (2,4,5),false,(25139/40000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,3,4),false,(171367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[130, 143, 38, 174, 179, 17, 14],⟨areaIndex (1,8,9),true,(151977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[128, 153, 162, 30, 129, 1],⟨areaIndex (2,3,8),false,(590911/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(590911/1000000)⟩, ⟨areaIndex (1,8,9),true,(151977/1000000)⟩, ⟨areaIndex (2,3,4),false,(171367/250000)⟩,
   ⟨areaIndex (2,4,5),false,(25139/40000)⟩, ⟨areaIndex (1,2,5),true,(1553/5000)⟩, ⟨areaIndex (4,5,9),true,(23029/200000)⟩,
   ⟨areaIndex (1,3,8),true,(2383/20000)⟩, ⟨areaIndex (2,4,9),false,(171367/250000)⟩, ⟨areaIndex (2,4,5),true,(78633/250000)⟩,
   ⟨areaIndex (1,2,3),true,(1553/5000)⟩, ⟨areaIndex (0,5,9),true,(61939/200000)⟩, ⟨areaIndex (4,8,9),true,(56953/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[127, 150, 162, 168, 26, 25, 146],⟨areaIndex (3,4,7),true,(93021/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[128, 151, 163, 169, 7, 25, 31],⟨areaIndex (3,7,8),true,(70407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[127, 147, 34, 8, 164, 145, 23],⟨areaIndex (7,8,9),true,(2957/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[127, 14, 4, 166, 185, 177, 13],⟨areaIndex (0,5,8),true,(57783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 3, 159, 163, 164, 12],⟨areaIndex (2,5,7),true,(136831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 4, 160, 164, 100, 153],⟨areaIndex (3,5,7),false,(648271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 5, 161, 165, 9, 100],⟨areaIndex (4,5,7),false,(499457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 6, 162, 166, 127, 21, 12],⟨areaIndex (5,7,9),false,(299561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 6, 159, 167, 12, 173, 40],⟨areaIndex (1,5,7),true,(242707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[129, 30, 159, 4, 34, 157, 155],⟨areaIndex (3,4,7),true,(190699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[130, 146, 32, 25, 35, 158, 156],⟨areaIndex (3,4,8),true,(6149/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 149, 9, 156, 176, 2],⟨areaIndex (1,5,8),true,(30471/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(30471/250000)⟩, ⟨areaIndex (3,4,8),true,(6149/50000)⟩, ⟨areaIndex (3,4,7),true,(190699/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(242707/1000000)⟩, ⟨areaIndex (5,7,9),false,(299561/500000)⟩, ⟨areaIndex (4,5,7),false,(499457/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(648271/1000000)⟩, ⟨areaIndex (2,5,7),true,(136831/1000000)⟩, ⟨areaIndex (0,5,8),true,(57783/500000)⟩,
   ⟨areaIndex (7,8,9),true,(2957/25000)⟩, ⟨areaIndex (3,7,8),true,(70407/500000)⟩, ⟨areaIndex (3,4,7),true,(93021/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 150, 151, 152, 39, 16, 180],⟨areaIndex (1,2,8),true,(92013/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 151, 152, 153, 159, 27, 156],⟨areaIndex (3,8,9),true,(95991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 150, 152, 9, 166],⟨areaIndex (2,5,8),true,(128967/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 28, 151],⟨areaIndex (0,5,9),true,(310149/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 179, 170],⟨areaIndex (1,2,4),true,(185013/500000)⟩⟩, .regular ⟨.polynomial 27,[176, 172, 7],⟨areaIndex (2,3,4),true,(376699/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[177, 169, 16],⟨areaIndex (2,3,8),true,(163407/500000)⟩⟩, .regular ⟨.polynomial 29,[173, 4, 159],⟨areaIndex (2,4,5),true,(314967/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[171, 170, 17],⟨areaIndex (2,8,9),true,(7607/25000)⟩⟩, .regular ⟨.polynomial 31,[159, 157, 18],⟨areaIndex (5,7,9),true,(7607/25000)⟩⟩,
   .regular ⟨.polynomial 32,[182, 177, 181, 2, 24],⟨areaIndex (2,5,7),true,(13689/100000)⟩⟩, .regular ⟨.polynomial 33,[188, 166, 35, 37, 17],⟨areaIndex (1,3,9),true,(27007/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(27007/250000)⟩, ⟨areaIndex (2,5,7),true,(13689/100000)⟩, ⟨areaIndex (5,7,9),true,(7607/25000)⟩,
   ⟨areaIndex (2,8,9),true,(7607/25000)⟩, ⟨areaIndex (2,4,5),true,(314967/1000000)⟩, ⟨areaIndex (2,3,8),true,(163407/500000)⟩,
   ⟨areaIndex (2,3,4),true,(376699/1000000)⟩, ⟨areaIndex (1,2,4),true,(185013/500000)⟩, ⟨areaIndex (0,5,9),true,(310149/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(128967/1000000)⟩, ⟨areaIndex (3,8,9),true,(95991/1000000)⟩, ⟨areaIndex (1,2,8),true,(92013/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[206, 176, 8, 28, 147],⟨areaIndex (0,2,5),true,(165771/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 39, 190, 177, 120],⟨areaIndex (1,5,9),true,(501731/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 162, 178, 164, 18],⟨areaIndex (2,5,8),true,(8061/62500)⟩⟩, .regular ⟨.polynomial 6,[184, 32, 179, 173, 34],⟨areaIndex (3,5,9),true,(109779/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[204, 180, 14, 3, 203, 1, 123],⟨areaIndex (0,8,9),true,(12741/125000)⟩⟩, .regular ⟨.polynomial 8,[172, 33, 191, 189, 5, 6, 149],⟨areaIndex (1,3,7),true,(31313/250000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 184, 182, 19, 187, 170, 125],⟨areaIndex (4,8,9),true,(114891/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 2, 167],⟨areaIndex (0,5,9),true,(155247/500000)⟩⟩,
   .regular ⟨.polynomial 11,[200, 2, 191],⟨areaIndex (1,2,3),true,(77813/250000)⟩⟩, .regular ⟨.polynomial 14,[187, 6, 173],⟨areaIndex (2,4,5),true,(9843/31250)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(21407/31250)⟩⟩, .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [16, 165] ⟨areaIndex (1,3,8),true,(60161/500000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(60161/500000)⟩, ⟨areaIndex (2,4,9),false,(21407/31250)⟩, ⟨areaIndex (2,4,5),true,(9843/31250)⟩,
   ⟨areaIndex (1,2,3),true,(77813/250000)⟩, ⟨areaIndex (0,5,9),true,(155247/500000)⟩, ⟨areaIndex (4,8,9),true,(114891/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(31313/250000)⟩, ⟨areaIndex (0,8,9),true,(12741/125000)⟩, ⟨areaIndex (3,5,9),true,(109779/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(8061/62500)⟩, ⟨areaIndex (1,5,9),true,(501731/1000000)⟩, ⟨areaIndex (0,2,5),true,(165771/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [177, 28] ⟨areaIndex (4,5,9),true,(115603/1000000)⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(77813/250000)⟩⟩,
   .regular ⟨.polynomial 24,[20],⟨areaIndex (2,4,5),false,(623301/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,3,4),false,(21407/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[172, 185, 36, 216, 221, 16, 14],⟨areaIndex (1,8,9),true,(153153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[170, 195, 204, 28, 171, 1],⟨areaIndex (2,3,8),false,(590583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[169, 192, 204, 210, 6, 23, 28],⟨areaIndex (3,7,8),true,(35499/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[168, 188, 31, 7, 205, 186, 21],⟨areaIndex (7,8,9),true,(118677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[168, 13, 3, 207, 226, 218, 12],⟨areaIndex (0,5,8),true,(115649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 35, 200, 204, 205, 11],⟨areaIndex (2,5,7),true,(6849/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 36, 201, 205, 141, 194],⟨areaIndex (3,5,7),false,(648103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 37, 202, 206, 8, 141],⟨areaIndex (4,5,7),false,(123901/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(123901/250000)⟩, ⟨areaIndex (3,5,7),false,(648103/1000000)⟩, ⟨areaIndex (2,5,7),true,(6849/50000)⟩,
   ⟨areaIndex (0,5,8),true,(115649/1000000)⟩, ⟨areaIndex (7,8,9),true,(118677/1000000)⟩, ⟨areaIndex (3,7,8),true,(35499/250000)⟩,
   ⟨areaIndex (2,3,8),false,(590583/1000000)⟩, ⟨areaIndex (1,8,9),true,(153153/1000000)⟩, ⟨areaIndex (2,3,4),false,(21407/31250)⟩,
   ⟨areaIndex (2,4,5),false,(623301/1000000)⟩, ⟨areaIndex (1,2,5),true,(77813/250000)⟩, ⟨areaIndex (4,5,9),true,(115603/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 38, 203, 207, 168, 20, 11],⟨areaIndex (5,7,9),false,(598791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 6, 200, 208, 11, 214, 37],⟨areaIndex (1,5,7),true,(15237/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[170, 28, 200, 4, 32, 198, 196],⟨areaIndex (3,4,7),true,(96457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[171, 187, 30, 24, 33, 199, 197],⟨areaIndex (3,4,8),true,(123537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 190, 9, 197, 217, 2],⟨areaIndex (1,5,8),true,(15259/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 191, 192, 193, 36, 15, 221],⟨areaIndex (1,2,8),true,(92969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 192, 193, 194, 200, 26, 197],⟨areaIndex (3,8,9),true,(24037/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 191, 193, 9, 207],⟨areaIndex (2,5,8),true,(129061/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 27, 192],⟨areaIndex (0,5,9),true,(310577/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 220, 211],⟨areaIndex (1,2,4),true,(185969/500000)⟩⟩,
   .regular ⟨.polynomial 27,[217, 213, 7],⟨areaIndex (2,3,4),true,(189457/500000)⟩⟩, .regular ⟨.polynomial 28,[218, 210, 16],⟨areaIndex (2,3,8),true,(81999/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(81999/250000)⟩, ⟨areaIndex (2,3,4),true,(189457/500000)⟩, ⟨areaIndex (1,2,4),true,(185969/500000)⟩,
   ⟨areaIndex (0,5,9),true,(310577/1000000)⟩, ⟨areaIndex (2,5,8),true,(129061/1000000)⟩, ⟨areaIndex (3,8,9),true,(24037/250000)⟩,
   ⟨areaIndex (1,2,8),true,(92969/500000)⟩, ⟨areaIndex (1,5,8),true,(15259/125000)⟩, ⟨areaIndex (3,4,8),true,(123537/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(96457/500000)⟩, ⟨areaIndex (1,5,7),true,(15237/62500)⟩, ⟨areaIndex (5,7,9),false,(598791/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[214, 4, 200],⟨areaIndex (2,4,5),true,(315061/1000000)⟩⟩, .regular ⟨.polynomial 30,[212, 211, 17],⟨areaIndex (2,8,9),true,(304677/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[200, 198, 18],⟨areaIndex (5,7,9),true,(304677/1000000)⟩⟩, .regular ⟨.polynomial 32,[223, 218, 222, 2, 23],⟨areaIndex (2,5,7),true,(136991/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[229, 207, 34, 36, 17],⟨areaIndex (1,3,9),true,(6769/62500)⟩⟩, .regular ⟨.polynomial 35,[247, 217, 8, 27, 188],⟨areaIndex (0,2,5),true,(166117/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[28, 38, 231, 218, 161],⟨areaIndex (1,5,9),true,(100411/200000)⟩⟩, .regular ⟨.polynomial 5,[3, 203, 219, 205, 18],⟨areaIndex (2,5,8),true,(129063/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[225, 31, 220, 214, 33],⟨areaIndex (3,5,9),true,(109913/1000000)⟩⟩, .regular ⟨.polynomial 36,[245, 221, 14, 3, 244, 1, 164],⟨areaIndex (0,8,9),true,(51001/500000)⟩⟩,
   .regular ⟨.polynomial 8,[213, 32, 232, 230, 5, 6, 190],⟨areaIndex (1,3,7),true,(125379/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 225, 223, 19, 228, 211, 166],⟨areaIndex (4,8,9),true,(115331/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(115331/1000000)⟩, ⟨areaIndex (1,3,7),true,(125379/1000000)⟩, ⟨areaIndex (0,8,9),true,(51001/500000)⟩,
   ⟨areaIndex (3,5,9),true,(109913/1000000)⟩, ⟨areaIndex (2,5,8),true,(129063/1000000)⟩, ⟨areaIndex (1,5,9),true,(100411/200000)⟩,
   ⟨areaIndex (0,2,5),true,(166117/1000000)⟩, ⟨areaIndex (1,3,9),true,(6769/62500)⟩, ⟨areaIndex (2,5,7),true,(136991/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(304677/1000000)⟩, ⟨areaIndex (2,8,9),true,(304677/1000000)⟩, ⟨areaIndex (2,4,5),true,(315061/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[27, 2, 208],⟨areaIndex (0,5,9),true,(310651/1000000)⟩⟩, .regular ⟨.polynomial 11,[241, 2, 232],⟨areaIndex (1,2,3),true,(311379/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[228, 6, 214],⟨areaIndex (2,4,5),true,(315063/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(684937/1000000)⟩⟩,
   .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [16, 206] ⟨areaIndex (1,3,8),true,(120757/1000000)⟩, .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [218, 28] ⟨areaIndex (4,5,9),true,(115693/1000000)⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(311379/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (2,4,5),false,(310543/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,3,4),false,(684937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[213, 226, 36, 257, 262, 16, 14],⟨areaIndex (1,8,9),true,(30681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[211, 236, 245, 28, 212, 1],⟨areaIndex (2,3,8),false,(590519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[210, 233, 245, 251, 6, 23, 28],⟨areaIndex (3,7,8),true,(35597/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(35597/250000)⟩, ⟨areaIndex (2,3,8),false,(590519/1000000)⟩, ⟨areaIndex (1,8,9),true,(30681/200000)⟩,
   ⟨areaIndex (2,3,4),false,(684937/1000000)⟩, ⟨areaIndex (2,4,5),false,(310543/500000)⟩, ⟨areaIndex (1,2,5),true,(311379/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(115693/1000000)⟩, ⟨areaIndex (1,3,8),true,(120757/1000000)⟩, ⟨areaIndex (2,4,9),false,(684937/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(315063/1000000)⟩, ⟨areaIndex (1,2,3),true,(311379/1000000)⟩, ⟨areaIndex (0,5,9),true,(310651/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[209, 229, 31, 7, 246, 227, 21],⟨areaIndex (7,8,9),true,(59409/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[209, 13, 3, 248, 267, 259, 12],⟨areaIndex (0,5,8),true,(23133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 35, 241, 245, 246, 11],⟨areaIndex (2,5,7),true,(137009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 36, 242, 246, 182, 235],⟨areaIndex (3,5,7),false,(64807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 37, 243, 247, 8, 182],⟨areaIndex (4,5,7),false,(246987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 38, 244, 248, 209, 20, 11],⟨areaIndex (5,7,9),false,(598727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 6, 241, 249, 11, 255, 37],⟨areaIndex (1,5,7),true,(122037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[211, 28, 241, 4, 32, 239, 237],⟨areaIndex (3,4,7),true,(7753/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[212, 228, 30, 24, 33, 240, 238],⟨areaIndex (3,4,8),true,(1934/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 231, 9, 238, 258, 2],⟨areaIndex (1,5,8),true,(61059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 232, 233, 234, 36, 15, 262],⟨areaIndex (1,2,8),true,(186629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 233, 234, 235, 241, 26, 238],⟨areaIndex (3,8,9),true,(12023/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12023/125000)⟩, ⟨areaIndex (1,2,8),true,(186629/1000000)⟩, ⟨areaIndex (1,5,8),true,(61059/500000)⟩,
   ⟨areaIndex (3,4,8),true,(1934/15625)⟩, ⟨areaIndex (3,4,7),true,(7753/40000)⟩, ⟨areaIndex (1,5,7),true,(122037/500000)⟩,
   ⟨areaIndex (5,7,9),false,(598727/1000000)⟩, ⟨areaIndex (4,5,7),false,(246987/500000)⟩, ⟨areaIndex (3,5,7),false,(64807/100000)⟩,
   ⟨areaIndex (2,5,7),true,(137009/1000000)⟩, ⟨areaIndex (0,5,8),true,(23133/200000)⟩, ⟨areaIndex (7,8,9),true,(59409/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 232, 234, 9, 248],⟨areaIndex (2,5,8),true,(3227/25000)⟩⟩, .regular ⟨.polynomial 25,[11, 27, 233],⟨areaIndex (0,5,9),true,(310667/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 261, 252],⟨areaIndex (1,2,4),true,(372629/1000000)⟩⟩, .regular ⟨.polynomial 27,[258, 254, 7],⟨areaIndex (2,3,4),true,(15193/40000)⟩⟩,
   .regular ⟨.polynomial 28,[259, 251, 16],⟨areaIndex (2,3,8),true,(82097/250000)⟩⟩, .regular ⟨.polynomial 29,[255, 4, 241],⟨areaIndex (2,4,5),true,(7877/25000)⟩⟩,
   .regular ⟨.polynomial 31,[240, 238, 17],⟨areaIndex (5,7,9),true,(152409/500000)⟩⟩, .regular ⟨.polynomial 32,[263, 258, 262, 1, 22],⟨areaIndex (2,5,7),true,(137011/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[269, 247, 33, 35, 16],⟨areaIndex (1,3,9),true,(108357/1000000)⟩⟩, .regular ⟨.polynomial 35,[287, 257, 7, 26, 228],⟨areaIndex (0,2,5),true,(166187/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[27, 37, 271, 258, 201],⟨areaIndex (1,5,9),true,(502117/1000000)⟩⟩, .regular ⟨.polynomial 6,[264, 29, 259, 253, 31],⟨areaIndex (3,5,9),true,(109939/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(109939/1000000)⟩, ⟨areaIndex (1,5,9),true,(502117/1000000)⟩, ⟨areaIndex (0,2,5),true,(166187/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(108357/1000000)⟩, ⟨areaIndex (2,5,7),true,(137011/1000000)⟩, ⟨areaIndex (5,7,9),true,(152409/500000)⟩,
   ⟨areaIndex (2,4,5),true,(7877/25000)⟩, ⟨areaIndex (2,3,8),true,(82097/250000)⟩, ⟨areaIndex (2,3,4),true,(15193/40000)⟩,
   ⟨areaIndex (1,2,4),true,(372629/1000000)⟩, ⟨areaIndex (0,5,9),true,(310667/1000000)⟩, ⟨areaIndex (2,5,8),true,(3227/25000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[284, 260, 12, 2, 283, 11, 203],⟨areaIndex (0,8,9),true,(51009/500000)⟩⟩, .regular ⟨.polynomial 8,[252, 30, 271, 269, 4, 5, 229],⟨areaIndex (1,3,7),true,(125403/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 264, 262, 17, 267, 250, 205],⟨areaIndex (4,8,9),true,(28879/250000)⟩⟩, .regular ⟨.polynomial 38,[25, 2, 247],⟨areaIndex (0,5,9),true,(310683/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[280, 2, 271],⟨areaIndex (1,2,3),true,(311403/1000000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,9),false,(17123/25000)⟩⟩,
   .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [13, 244] ⟨areaIndex (1,3,8),true,(60451/500000)⟩, .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [256, 25] ⟨areaIndex (4,5,9),true,(11571/100000)⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(311403/1000000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (2,4,5),false,(24807/40000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,3,4),false,(17123/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[251, 264, 33, 295, 300, 14, 12],⟨areaIndex (1,8,9),true,(153453/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(153453/1000000)⟩, ⟨areaIndex (2,3,4),false,(17123/25000)⟩, ⟨areaIndex (2,4,5),false,(24807/40000)⟩,
   ⟨areaIndex (1,2,5),true,(311403/1000000)⟩, ⟨areaIndex (4,5,9),true,(11571/100000)⟩, ⟨areaIndex (1,3,8),true,(60451/500000)⟩,
   ⟨areaIndex (2,4,9),false,(17123/25000)⟩, ⟨areaIndex (1,2,3),true,(311403/1000000)⟩, ⟨areaIndex (0,5,9),true,(310683/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(28879/250000)⟩, ⟨areaIndex (1,3,7),true,(125403/1000000)⟩, ⟨areaIndex (0,8,9),true,(51009/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[249, 274, 283, 25, 250, 1],⟨areaIndex (2,3,8),false,(295253/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[248, 271, 283, 289, 6, 20, 25],⟨areaIndex (3,7,8),true,(35627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[247, 267, 28, 7, 284, 265, 19],⟨areaIndex (7,8,9),true,(59433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[247, 12, 3, 286, 305, 297, 11],⟨areaIndex (0,5,8),true,(115669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 32, 279, 283, 284, 22],⟨areaIndex (2,5,7),true,(27403/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 33, 280, 284, 220, 273],⟨areaIndex (3,5,7),false,(10126/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 34, 281, 285, 8, 220],⟨areaIndex (4,5,7),false,(493307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 35, 282, 286, 247, 19, 11],⟨areaIndex (5,7,9),false,(299357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 6, 279, 287, 11, 293, 34],⟨areaIndex (1,5,7),true,(244149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[249, 26, 279, 4, 29, 277, 275],⟨areaIndex (3,4,7),true,(194193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 268, 8, 275, 295, 1],⟨areaIndex (1,5,8),true,(12213/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 269, 270, 271, 32, 14, 299],⟨areaIndex (1,2,8),true,(18689/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(18689/100000)⟩, ⟨areaIndex (1,5,8),true,(12213/100000)⟩, ⟨areaIndex (3,4,7),true,(194193/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(244149/1000000)⟩, ⟨areaIndex (5,7,9),false,(299357/500000)⟩, ⟨areaIndex (4,5,7),false,(493307/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(10126/15625)⟩, ⟨areaIndex (2,5,7),true,(27403/200000)⟩, ⟨areaIndex (0,5,8),true,(115669/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(59433/500000)⟩, ⟨areaIndex (3,7,8),true,(35627/250000)⟩, ⟨areaIndex (2,3,8),false,(295253/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 270, 271, 272, 278, 24, 275],⟨areaIndex (3,8,9),true,(96193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 10, 269, 271, 8, 285],⟨areaIndex (2,5,8),true,(129083/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 25, 270],⟨areaIndex (0,5,9),true,(310687/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 298, 289],⟨areaIndex (1,2,4),true,(37289/100000)⟩⟩,
   .regular ⟨.polynomial 27,[295, 291, 6],⟨areaIndex (2,3,4),true,(380193/1000000)⟩⟩, .regular ⟨.polynomial 28,[296, 288, 15],⟨areaIndex (2,3,8),true,(82127/250000)⟩⟩,
   .regular ⟨.polynomial 29,[292, 4, 278],⟨areaIndex (2,4,5),true,(315083/1000000)⟩⟩, .regular ⟨.polynomial 30,[290, 289, 16],⟨areaIndex (2,8,9),true,(152433/500000)⟩⟩,
   .regular ⟨.polynomial 31,[278, 276, 17],⟨areaIndex (5,7,9),true,(152433/500000)⟩⟩, .regular ⟨.polynomial 33,[306, 284, 31, 33, 15],⟨areaIndex (1,3,9),true,(108367/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[324, 294, 7, 25, 265],⟨areaIndex (0,2,5),true,(166201/1000000)⟩⟩, .regular ⟨.polynomial 6,[300, 27, 295, 289, 29],⟨areaIndex (3,5,9),true,(13743/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(13743/125000)⟩, ⟨areaIndex (0,2,5),true,(166201/1000000)⟩, ⟨areaIndex (1,3,9),true,(108367/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(152433/500000)⟩, ⟨areaIndex (2,8,9),true,(152433/500000)⟩, ⟨areaIndex (2,4,5),true,(315083/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(82127/250000)⟩, ⟨areaIndex (2,3,4),true,(380193/1000000)⟩, ⟨areaIndex (1,2,4),true,(37289/100000)⟩,
   ⟨areaIndex (0,5,9),true,(310687/1000000)⟩, ⟨areaIndex (2,5,8),true,(129083/1000000)⟩, ⟨areaIndex (3,8,9),true,(96193/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[320, 296, 11, 1, 319, 10, 239],⟨areaIndex (0,8,9),true,(51011/500000)⟩⟩, .regular ⟨.polynomial 8,[288, 28, 307, 305, 3, 20, 265],⟨areaIndex (1,3,7),true,(3919/31250)⟩⟩,
   .regular ⟨.polynomial 38,[22, 1, 282],⟨areaIndex (0,5,9),true,(310691/1000000)⟩⟩, .regular ⟨.polynomial 11,[315, 1, 306],⟨areaIndex (1,2,3),true,(19463/62500)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,9),false,(684917/1000000)⟩⟩, .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [11, 279] ⟨areaIndex (1,3,8),true,(60473/500000)⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [291, 22] ⟨areaIndex (4,5,9),true,(57857/500000)⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(19463/62500)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (2,4,5),false,(619807/1000000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,3,4),false,(684917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[283, 308, 317, 22, 284, 0],⟨areaIndex (2,3,8),false,(73813/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[282, 305, 317, 323, 5, 17, 22],⟨areaIndex (3,7,8),true,(142543/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(142543/1000000)⟩, ⟨areaIndex (2,3,8),false,(73813/125000)⟩, ⟨areaIndex (2,3,4),false,(684917/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(619807/1000000)⟩, ⟨areaIndex (1,2,5),true,(19463/62500)⟩, ⟨areaIndex (4,5,9),true,(57857/500000)⟩,
   ⟨areaIndex (1,3,8),true,(60473/500000)⟩, ⟨areaIndex (2,4,9),false,(684917/1000000)⟩, ⟨areaIndex (1,2,3),true,(19463/62500)⟩,
   ⟨areaIndex (0,5,9),true,(310691/1000000)⟩, ⟨areaIndex (1,3,7),true,(3919/31250)⟩, ⟨areaIndex (0,8,9),true,(51011/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[281, 301, 25, 6, 318, 299, 15],⟨areaIndex (7,8,9),true,(118881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 27, 312, 316, 317, 18],⟨areaIndex (2,5,7),true,(17127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 28, 313, 317, 253, 306],⟨areaIndex (3,5,7),false,(648063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 29, 314, 318, 6, 253],⟨areaIndex (4,5,7),false,(493039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[6, 30, 315, 319, 280, 16, 9],⟨areaIndex (5,7,9),false,(74839/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[6, 5, 312, 320, 9, 326, 30],⟨areaIndex (1,5,7),true,(244169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[282, 21, 312, 4, 25, 310, 308],⟨areaIndex (3,4,7),true,(194339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[283, 299, 23, 29, 26, 311, 309],⟨areaIndex (3,4,8),true,(123913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 302, 8, 309, 329, 2],⟨areaIndex (1,5,8),true,(122133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 303, 304, 305, 29, 13, 333],⟨areaIndex (1,2,8),true,(186991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 304, 305, 306, 312, 22, 309],⟨areaIndex (3,8,9),true,(24049/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 10, 303, 305, 9, 319],⟨areaIndex (2,5,8),true,(32271/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(32271/250000)⟩, ⟨areaIndex (3,8,9),true,(24049/250000)⟩, ⟨areaIndex (1,2,8),true,(186991/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(122133/1000000)⟩, ⟨areaIndex (3,4,8),true,(123913/1000000)⟩, ⟨areaIndex (3,4,7),true,(194339/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(244169/1000000)⟩, ⟨areaIndex (5,7,9),false,(74839/125000)⟩, ⟨areaIndex (4,5,7),false,(493039/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(648063/1000000)⟩, ⟨areaIndex (2,5,7),true,(17127/125000)⟩, ⟨areaIndex (7,8,9),true,(118881/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[2, 331, 322],⟨areaIndex (1,2,4),true,(372991/1000000)⟩⟩, .regular ⟨.polynomial 27,[328, 324, 6],⟨areaIndex (2,3,4),true,(380339/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[329, 321, 14],⟨areaIndex (2,3,8),true,(328543/1000000)⟩⟩, .regular ⟨.polynomial 29,[325, 3, 311],⟨areaIndex (2,4,5),true,(78771/250000)⟩⟩,
   .regular ⟨.polynomial 31,[310, 308, 15],⟨areaIndex (5,7,9),true,(304881/1000000)⟩⟩, .regular ⟨.polynomial 33,[338, 316, 27, 29, 14],⟨areaIndex (1,3,9),true,(108369/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[356, 326, 27, 22, 297],⟨areaIndex (0,2,5),true,(41551/250000)⟩⟩, .regular ⟨.polynomial 41,[23, 31, 340, 327, 270],⟨areaIndex (1,5,9),true,(502131/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[333, 25, 328, 322, 27],⟨areaIndex (3,5,9),true,(21989/200000)⟩⟩, .regular ⟨.polynomial 36,[353, 329, 10, 2, 352, 9, 272],⟨areaIndex (0,8,9),true,(102023/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[321, 26, 340, 338, 4, 20, 298],⟨areaIndex (1,3,7),true,(125409/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 333, 331, 15, 336, 319, 274],⟨areaIndex (4,8,9),true,(57811/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(57811/500000)⟩, ⟨areaIndex (1,3,7),true,(125409/1000000)⟩, ⟨areaIndex (0,8,9),true,(102023/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(21989/200000)⟩, ⟨areaIndex (1,5,9),true,(502131/1000000)⟩, ⟨areaIndex (0,2,5),true,(41551/250000)⟩,
   ⟨areaIndex (1,3,9),true,(108369/1000000)⟩, ⟨areaIndex (5,7,9),true,(304881/1000000)⟩, ⟨areaIndex (2,4,5),true,(78771/250000)⟩,
   ⟨areaIndex (2,3,8),true,(328543/1000000)⟩, ⟨areaIndex (2,3,4),true,(380339/1000000)⟩, ⟨areaIndex (1,2,4),true,(372991/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[56, 2, 316],⟨areaIndex (0,5,9),true,(77673/250000)⟩⟩, .regular ⟨.polynomial 11,[349, 2, 340],⟨areaIndex (1,2,3),true,(311409/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10],⟨areaIndex (2,4,9),false,(171229/250000)⟩⟩, .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [12, 313] ⟨areaIndex (1,3,8),true,(120959/1000000)⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(311409/1000000)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (2,4,5),false,(619661/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (2,3,4),false,(171229/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[319, 332, 63, 363, 368, 13, 11],⟨areaIndex (1,8,9),true,(19183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[317, 342, 351, 22, 318, 1],⟨areaIndex (2,3,8),false,(590503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[318, 343, 352, 23, 316, 6],⟨areaIndex (2,8,9),false,(573463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[317, 340, 352, 358, 6, 19, 23],⟨areaIndex (3,7,8),true,(71277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[316, 336, 26, 7, 353, 334, 18],⟨areaIndex (7,8,9),true,(59443/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(59443/500000)⟩, ⟨areaIndex (3,7,8),true,(71277/500000)⟩, ⟨areaIndex (2,8,9),false,(573463/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(590503/1000000)⟩, ⟨areaIndex (1,8,9),true,(19183/125000)⟩, ⟨areaIndex (2,3,4),false,(171229/250000)⟩,
   ⟨areaIndex (2,4,5),false,(619661/1000000)⟩, ⟨areaIndex (1,2,5),true,(311409/1000000)⟩, ⟨areaIndex (1,3,8),true,(120959/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(171229/250000)⟩, ⟨areaIndex (1,2,3),true,(311409/1000000)⟩, ⟨areaIndex (0,5,9),true,(77673/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[316, 12, 4, 355, 374, 366, 11],⟨areaIndex (0,5,8),true,(11567/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 30, 348, 352, 288, 341],⟨areaIndex (3,5,7),false,(324031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 31, 349, 353, 8, 288],⟨areaIndex (4,5,7),false,(123233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 32, 350, 354, 315, 18, 44],⟨areaIndex (5,7,9),false,(598711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 5, 347, 355, 11, 361, 31],⟨areaIndex (1,5,7),true,(9767/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,8, true⟩,[8, 6, 348, 356, 8],⟨areaIndex (3,7,8),false,(404503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[318, 25, 348, 40, 28, 346, 344],⟨areaIndex (3,4,7),true,(48599/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 337, 8, 344, 364, 2],⟨areaIndex (1,5,8),true,(61067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 338, 339, 340, 31, 15, 368],⟨areaIndex (1,2,8),true,(187031/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 364, 355],⟨areaIndex (1,2,4),true,(373031/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[361, 357, 3],⟨areaIndex (2,3,4),true,(95099/250000)⟩⟩, .regular ⟨.polynomial 28,[362, 354, 12],⟨areaIndex (2,3,8),true,(164277/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(164277/500000)⟩, ⟨areaIndex (2,3,4),true,(95099/250000)⟩, ⟨areaIndex (1,2,4),true,(373031/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(187031/1000000)⟩, ⟨areaIndex (1,5,8),true,(61067/500000)⟩, ⟨areaIndex (3,4,7),true,(48599/250000)⟩,
   ⟨areaIndex (3,7,8),false,(404503/1000000)⟩, ⟨areaIndex (1,5,7),true,(9767/40000)⟩, ⟨areaIndex (5,7,9),false,(598711/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(123233/250000)⟩, ⟨areaIndex (3,5,7),false,(324031/500000)⟩, ⟨areaIndex (0,5,8),true,(11567/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[342, 340, 12],⟨areaIndex (5,7,9),true,(152443/500000)⟩⟩, .support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [1, 335] ⟨areaIndex (1,3,8),true,(120963/1000000)⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [347, 10] ⟨areaIndex (4,5,9),true,(23143/200000)⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(154901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[335, 358, 370, 376, 2, 4, 41],⟨areaIndex (3,7,8),true,(142557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[22, 10, 364, 368, 1, 303],⟨areaIndex (4,5,7),false,(492891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[330, 5, 360, 52, 7, 358, 356],⟨areaIndex (3,4,7),true,(194417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 349, 350, 351, 9, 26, 379],⟨areaIndex (1,2,8),true,(187047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 350, 351, 352, 358, 35, 355],⟨areaIndex (3,8,9),true,(96197/1000000)⟩⟩, .regular ⟨.polynomial 27,[372, 368, 2],⟨areaIndex (2,3,4),true,(380417/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[373, 365, 5],⟨areaIndex (2,3,8),true,(328557/1000000)⟩⟩, .regular ⟨.polynomial 42,[360, 6, 353],⟨areaIndex (3,5,7),true,(328557/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(328557/1000000)⟩, ⟨areaIndex (2,3,8),true,(328557/1000000)⟩, ⟨areaIndex (2,3,4),true,(380417/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96197/1000000)⟩, ⟨areaIndex (1,2,8),true,(187047/1000000)⟩, ⟨areaIndex (3,4,7),true,(194417/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(492891/1000000)⟩, ⟨areaIndex (3,7,8),true,(142557/1000000)⟩, ⟨areaIndex (2,4,5),false,(154901/250000)⟩,
   ⟨areaIndex (4,5,9),true,(23143/200000)⟩, ⟨areaIndex (1,3,8),true,(120963/1000000)⟩, ⟨areaIndex (5,7,9),true,(152443/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.support 20 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [1, 346] ⟨areaIndex (1,3,8),true,(30241/250000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(619583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[347, 372, 381, 6, 33, 0],⟨areaIndex (2,5,8),false,(26077/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[346, 369, 381, 387, 2, 4, 6],⟨areaIndex (3,7,8),true,(71279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[33, 9, 375, 379, 2, 314],⟨areaIndex (4,5,7),false,(3943/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, false⟩,[316, 366, 53, 6, 356, 353],⟨areaIndex (0,5,8),false,(538447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[33, 2, 373, 381, 37, 387, 22],⟨areaIndex (1,5,7),true,(244177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[29, 361, 3, 368, 388, 0],⟨areaIndex (1,5,8),true,(24427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[3, 362, 363, 364, 17, 28],⟨areaIndex (5,8,9),false,(350937/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(350937/1000000)⟩, ⟨areaIndex (1,5,8),true,(24427/200000)⟩, ⟨areaIndex (1,5,7),true,(244177/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(538447/1000000)⟩, ⟨areaIndex (4,5,7),false,(3943/8000)⟩, ⟨areaIndex (3,7,8),true,(71279/500000)⟩,
   ⟨areaIndex (2,5,8),false,(26077/62500)⟩, ⟨areaIndex (2,4,5),false,(619583/1000000)⟩, ⟨areaIndex (1,3,8),true,(30241/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(18254754281/50000000000)⟩,
   ⟨areaIndex (0,2,5),false,(35632140999/50000000000)⟩, ⟨areaIndex (0,3,8),false,(533583/1000000)⟩, ⟨areaIndex (0,5,8),true,(11567/100000)⟩,
   ⟨areaIndex (0,5,8),false,(538447/1000000)⟩, ⟨areaIndex (0,5,9),false,(173901/200000)⟩, ⟨areaIndex (1,2,3),true,(311409/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(712639/1000000)⟩, ⟨areaIndex (1,2,7),false,(329791/1000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),false,(893043/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(24427/200000)⟩,
   ⟨areaIndex (1,5,9),true,(502131/1000000)⟩, ⟨areaIndex (1,5,9),false,(38818232107/40000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),false,(623549/1000000)⟩, ⟨areaIndex (2,3,4),true,(380417/1000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78771/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),false,(171229/250000)⟩, ⟨areaIndex (2,5,7),true,(17127/125000)⟩, ⟨areaIndex (2,5,8),true,(32271/250000)⟩,
   ⟨areaIndex (2,5,8),false,(26077/62500)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(573463/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(328557/1000000)⟩, ⟨areaIndex (3,5,7),false,(324031/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(404503/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),false,(350937/1000000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmppStage1
