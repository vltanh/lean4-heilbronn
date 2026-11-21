module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(699379/1000000)), ((106957/1000000),(201211/500000)), ((123107/250000),(204899/250000)), ((60691/100000),(907/1000)), ((21391/200000),(362107/500000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((108891/250000),(204899/250000)), ((26099/200000),(584281/1000000)), ((49987/250000),(69541/100000)), ((318753/1000000),(177681/200000)), ((101757/125000),(1)), ((78301/200000),(28951/40000))]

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
   ⟨areaIndex (1,3,4),false,(893043/1000000)⟩, ⟨areaIndex (1,2,9),false,(20631611689/40000000000)⟩, ⟨areaIndex (1,2,4),false,(712639/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,5,9),false,(173901/200000)⟩, ⟨areaIndex (0,3,5),false,(173901/200000)⟩,
   ⟨areaIndex (0,3,4),false,(32742001347/40000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(80714912591/100000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩,
   ⟨areaIndex (1,3,4),true,(19107041/62500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(18254754281/50000000000)⟩,
   ⟨areaIndex (0,1,9),true,(13414708429/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (80714912591/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (19107041/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (13414708429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 1 2 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 4 1 2 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 9 1 2 3 4

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,5,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (5,7,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 4 0 1 3 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 0 3 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 2 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,5,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,4,8)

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

def relation42 : Relation := .six 7 8 1 2 3 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,4,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 32, 29],⟨areaIndex (5,7,9),false,(33899/50000)⟩⟩, .regular ⟨.polynomial 1,[64, 32, 59, 47, 14],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 31, 36, 33, 3],⟨areaIndex (2,5,7),true,(57521/500000)⟩⟩, .regular ⟨.polynomial 3,[38, 26, 34, 30, 5],⟨areaIndex (4,5,9),true,(94831/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 19, 35, 21, 3],⟨areaIndex (2,5,8),true,(55489/500000)⟩⟩, .regular ⟨.polynomial 5,[41, 1, 36, 30, 6],⟨areaIndex (3,5,9),true,(93267/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 61, 39, 68, 48, 65, 18],⟨areaIndex (1,2,8),true,(46897/500000)⟩⟩, .regular ⟨.polynomial 7,[29, 5, 48, 46, 50, 4, 7],⟨areaIndex (1,3,7),true,(101121/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 33, 37, 53, 49, 48, 15],⟨areaIndex (3,4,7),true,(24439/200000)⟩⟩, .regular ⟨.polynomial 9,[49, 50, 54, 38, 57, 31, 18],⟨areaIndex (4,7,9),true,(7767/62500)⟩⟩,
   .regular ⟨.polynomial 10,[57, 2, 48],⟨areaIndex (1,2,3),true,(287121/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 53, 44],⟨areaIndex (1,2,4),true,(139897/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(139897/500000)⟩, ⟨areaIndex (1,2,3),true,(287121/1000000)⟩, ⟨areaIndex (4,7,9),true,(7767/62500)⟩,
   ⟨areaIndex (3,4,7),true,(24439/200000)⟩, ⟨areaIndex (1,3,7),true,(101121/1000000)⟩, ⟨areaIndex (1,2,8),true,(46897/500000)⟩,
   ⟨areaIndex (3,5,9),true,(93267/1000000)⟩, ⟨areaIndex (2,5,8),true,(55489/500000)⟩, ⟨areaIndex (4,5,9),true,(94831/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(57521/500000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩, ⟨areaIndex (5,7,9),false,(33899/50000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 46, 3],⟨areaIndex (2,3,4),true,(61639/200000)⟩⟩, .regular ⟨.polynomial 13,[46, 8, 32],⟨areaIndex (2,4,5),true,(148489/500000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 43, 4],⟨areaIndex (2,4,9),true,(4848/15625)⟩⟩, .regular ⟨.polynomial 15,[12, 15, 44],⟨areaIndex (5,7,9),false,(327969/500000)⟩⟩,
   .regular ⟨.polynomial 16,[78],⟨areaIndex (0,3,4),false,(16371/20000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,9),false,(351511/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(10777/15625)⟩⟩, .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [56, 28] ⟨areaIndex (1,3,8),true,(102719/1000000)⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [40, 4] ⟨areaIndex (4,5,9),true,(100107/1000000)⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (1,2,5),true,(287121/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(287121/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(100107/1000000)⟩, ⟨areaIndex (1,3,8),true,(102719/1000000)⟩, ⟨areaIndex (2,4,5),false,(10777/15625)⟩,
   ⟨areaIndex (2,4,9),false,(351511/500000)⟩, ⟨areaIndex (0,3,4),false,(16371/20000)⟩, ⟨areaIndex (5,7,9),false,(327969/500000)⟩,
   ⟨areaIndex (2,4,9),true,(4848/15625)⟩, ⟨areaIndex (2,4,5),true,(148489/500000)⟩, ⟨areaIndex (2,3,4),true,(61639/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[10],⟨areaIndex (2,3,4),false,(351511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[8, 51, 77, 80, 88, 14, 13],⟨areaIndex (1,2,8),true,(136277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[37, 50, 77, 81, 76, 48, 42],⟨areaIndex (7,8,9),true,(56447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[37, 42, 76, 78, 84, 54, 52],⟨areaIndex (3,4,8),true,(56447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[36, 61, 70, 2, 37, 3],⟨areaIndex (2,3,8),false,(150971/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[36, 58, 70, 76, 74, 16, 54],⟨areaIndex (3,4,7),true,(85077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[37, 59, 71, 77, 10, 67, 51],⟨areaIndex (3,7,8),true,(128289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[37, 3, 73, 11, 92, 87, 84],⟨areaIndex (0,5,8),true,(112369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 2, 66, 70, 71, 18],⟨areaIndex (2,5,7),true,(32773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 3, 67, 71, 10, 60],⟨areaIndex (3,5,7),false,(654731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 4, 68, 72, 15, 10],⟨areaIndex (4,5,7),false,(21909/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 5, 69, 73, 35, 29, 14],⟨areaIndex (5,7,9),false,(304907/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(304907/500000)⟩, ⟨areaIndex (4,5,7),false,(21909/40000)⟩, ⟨areaIndex (3,5,7),false,(654731/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(32773/250000)⟩, ⟨areaIndex (0,5,8),true,(112369/1000000)⟩, ⟨areaIndex (3,7,8),true,(128289/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(85077/500000)⟩, ⟨areaIndex (2,3,8),false,(150971/250000)⟩, ⟨areaIndex (3,4,8),true,(56447/500000)⟩,
   ⟨areaIndex (7,8,9),true,(56447/500000)⟩, ⟨areaIndex (1,2,8),true,(136277/1000000)⟩, ⟨areaIndex (2,3,4),false,(351511/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 60, 31, 73, 99, 98, 97],⟨areaIndex (0,1,8),true,(51911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 61, 32, 74, 15, 81],⟨areaIndex (1,5,8),true,(1037/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 7, 68, 76, 101, 100, 1],⟨areaIndex (0,1,7),true,(1692/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 8, 69, 77, 17, 83, 1],⟨areaIndex (1,5,7),true,(220161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[40, 55, 68, 35, 27, 67, 65],⟨areaIndex (3,4,8),true,(116163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[7, 58, 10, 65, 103, 102, 2],⟨areaIndex (0,1,8),true,(21547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 59, 11, 66, 31, 20, 89],⟨areaIndex (1,2,8),true,(158609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 60, 12, 67, 87, 3],⟨areaIndex (1,5,8),true,(117479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[9, 61, 62, 63, 69, 38, 66],⟨areaIndex (3,8,9),true,(18609/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 18, 60, 62, 12, 76],⟨areaIndex (2,5,8),true,(125831/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 95, 61],⟨areaIndex (0,5,9),true,(298369/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 89, 80],⟨areaIndex (1,2,4),true,(344609/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(344609/1000000)⟩, ⟨areaIndex (0,5,9),true,(298369/1000000)⟩, ⟨areaIndex (2,5,8),true,(125831/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(18609/200000)⟩, ⟨areaIndex (1,5,8),true,(117479/1000000)⟩, ⟨areaIndex (1,2,8),true,(158609/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(21547/200000)⟩, ⟨areaIndex (3,4,8),true,(116163/1000000)⟩, ⟨areaIndex (1,5,7),true,(220161/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1692/15625)⟩, ⟨areaIndex (1,5,8),true,(1037/10000)⟩, ⟨areaIndex (0,1,8),true,(51911/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[86, 82, 18],⟨areaIndex (2,3,4),true,(178077/500000)⟩⟩, .regular ⟨.polynomial 26,[87, 79, 18],⟨areaIndex (2,3,8),true,(314289/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 4, 69],⟨areaIndex (2,4,5),true,(311831/1000000)⟩⟩, .regular ⟨.polynomial 28,[81, 80, 24],⟨areaIndex (2,8,9),true,(149447/500000)⟩⟩,
   .regular ⟨.polynomial 29,[69, 67, 25],⟨areaIndex (5,7,9),true,(149447/500000)⟩⟩, .regular ⟨.polynomial 30,[92, 87, 91, 2, 28],⟨areaIndex (2,5,7),true,(133057/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[98, 76, 46, 48, 20],⟨areaIndex (1,3,9),true,(25153/250000)⟩⟩, .regular ⟨.polynomial 32,[94, 80, 91, 82, 30],⟨areaIndex (3,5,9),true,(104109/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[117, 87, 9, 34, 59],⟨areaIndex (0,2,5),true,(77391/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 1, 88, 84, 34],⟨areaIndex (4,5,9),true,(106953/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 73, 89, 75, 22],⟨areaIndex (2,5,8),true,(12613/100000)⟩⟩, .regular ⟨.polynomial 5,[95, 1, 90, 84, 41],⟨areaIndex (3,5,9),true,(52977/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(52977/500000)⟩, ⟨areaIndex (2,5,8),true,(12613/100000)⟩, ⟨areaIndex (4,5,9),true,(106953/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(77391/500000)⟩, ⟨areaIndex (3,5,9),true,(104109/1000000)⟩, ⟨areaIndex (1,3,9),true,(25153/250000)⟩,
   ⟨areaIndex (2,5,7),true,(133057/1000000)⟩, ⟨areaIndex (5,7,9),true,(149447/500000)⟩, ⟨areaIndex (2,8,9),true,(149447/500000)⟩,
   ⟨areaIndex (2,4,5),true,(311831/1000000)⟩, ⟨areaIndex (2,3,8),true,(314289/1000000)⟩, ⟨areaIndex (2,3,4),true,(178077/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[122, 93, 115, 12, 18, 11, 74],⟨areaIndex (1,3,8),true,(2163/20000)⟩⟩, .regular ⟨.polynomial 35,[116, 92, 16, 4, 115, 2, 38],⟨areaIndex (0,8,9),true,(99971/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[84, 40, 103, 101, 7, 8, 62],⟨areaIndex (1,3,7),true,(7569/62500)⟩⟩, .regular ⟨.polynomial 36,[3, 96, 94, 22, 99, 82, 40],⟨areaIndex (4,8,9),true,(109283/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 2, 79],⟨areaIndex (0,5,9),true,(15267/50000)⟩⟩, .regular ⟨.polynomial 10,[112, 2, 103],⟨areaIndex (1,2,3),true,(9597/31250)⟩⟩,
   .regular ⟨.polynomial 38,[5, 108, 25],⟨areaIndex (1,3,4),true,(317313/1000000)⟩⟩, .regular ⟨.polynomial 13,[100, 8, 86],⟨areaIndex (2,4,5),true,(31213/100000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (2,4,9),false,(68787/100000)⟩⟩, .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [19, 78] ⟨areaIndex (1,3,8),true,(115711/1000000)⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [18, 77] ⟨areaIndex (1,8,9),true,(148193/1000000)⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [91, 35] ⟨areaIndex (4,5,9),true,(112687/1000000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(112687/1000000)⟩, ⟨areaIndex (1,8,9),true,(148193/1000000)⟩, ⟨areaIndex (1,3,8),true,(115711/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(68787/100000)⟩, ⟨areaIndex (2,4,5),true,(31213/100000)⟩, ⟨areaIndex (1,3,4),true,(317313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(9597/31250)⟩, ⟨areaIndex (0,5,9),true,(15267/50000)⟩, ⟨areaIndex (4,8,9),true,(109283/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(7569/62500)⟩, ⟨areaIndex (0,8,9),true,(99971/1000000)⟩, ⟨areaIndex (1,3,8),true,(2163/20000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(9597/31250)⟩⟩, .regular ⟨.polynomial 22,[24],⟨areaIndex (2,4,5),false,(321923/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,3,4),false,(68787/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[83, 108, 117, 32, 84, 0],⟨areaIndex (2,3,8),false,(296343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[84, 109, 118, 33, 21, 112, 101],⟨areaIndex (3,8,9),true,(93993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[84, 106, 118, 124, 10, 28, 102],⟨areaIndex (3,4,7),true,(180893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[85, 107, 119, 125, 8, 28, 1],⟨areaIndex (3,7,8),true,(137629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[84, 103, 35, 9, 120, 101, 26],⟨areaIndex (7,8,9),true,(117063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[84, 16, 9, 122, 141, 133, 15],⟨areaIndex (0,5,8),true,(14389/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 3, 115, 119, 120, 13],⟨areaIndex (2,5,7),true,(34007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 4, 116, 120, 59, 109],⟨areaIndex (3,5,7),false,(324587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 5, 117, 121, 9, 59],⟨areaIndex (4,5,7),false,(255561/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(255561/500000)⟩, ⟨areaIndex (3,5,7),false,(324587/500000)⟩, ⟨areaIndex (2,5,7),true,(34007/250000)⟩,
   ⟨areaIndex (0,5,8),true,(14389/125000)⟩, ⟨areaIndex (7,8,9),true,(117063/1000000)⟩, ⟨areaIndex (3,7,8),true,(137629/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(180893/1000000)⟩, ⟨areaIndex (3,8,9),true,(93993/1000000)⟩, ⟨areaIndex (2,3,8),false,(296343/500000)⟩,
   ⟨areaIndex (2,3,4),false,(68787/100000)⟩, ⟨areaIndex (2,4,5),false,(321923/500000)⟩, ⟨areaIndex (1,2,5),true,(9597/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 6, 118, 122, 84, 24, 12],⟨areaIndex (5,7,9),false,(600799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 6, 115, 123, 12, 129, 41],⟨areaIndex (1,5,7),true,(23831/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[86, 33, 115, 4, 37, 113, 111],⟨areaIndex (3,4,7),true,(92019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[87, 102, 35, 28, 38, 114, 112],⟨areaIndex (3,4,8),true,(60663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 105, 9, 112, 132, 2],⟨areaIndex (1,5,8),true,(24217/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 106, 107, 108, 41, 16, 136],⟨areaIndex (1,2,8),true,(177737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 107, 108, 109, 115, 30, 112],⟨areaIndex (3,8,9),true,(95357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 106, 108, 9, 122],⟨areaIndex (2,5,8),true,(128483/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 30, 107],⟨areaIndex (0,5,9),true,(308083/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 135, 126],⟨areaIndex (1,2,4),true,(363737/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 136, 6],⟨areaIndex (1,3,4),true,(330037/1000000)⟩⟩, .regular ⟨.polynomial 25,[133, 129, 8],⟨areaIndex (2,3,4),true,(185019/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(185019/500000)⟩, ⟨areaIndex (1,3,4),true,(330037/1000000)⟩, ⟨areaIndex (1,2,4),true,(363737/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(308083/1000000)⟩, ⟨areaIndex (2,5,8),true,(128483/1000000)⟩, ⟨areaIndex (3,8,9),true,(95357/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(177737/1000000)⟩, ⟨areaIndex (1,5,8),true,(24217/200000)⟩, ⟨areaIndex (3,4,8),true,(60663/500000)⟩,
   ⟨areaIndex (3,4,7),true,(92019/500000)⟩, ⟨areaIndex (1,5,7),true,(23831/100000)⟩, ⟨areaIndex (5,7,9),false,(600799/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[134, 126, 17],⟨areaIndex (2,3,8),true,(323629/1000000)⟩⟩, .regular ⟨.polynomial 27,[130, 5, 116],⟨areaIndex (2,4,5),true,(314483/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[128, 127, 18],⟨areaIndex (2,8,9),true,(303063/1000000)⟩⟩, .regular ⟨.polynomial 29,[116, 114, 19],⟨areaIndex (5,7,9),true,(303063/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[139, 134, 138, 2, 25],⟨areaIndex (2,5,7),true,(68173/500000)⟩⟩, .regular ⟨.polynomial 31,[145, 123, 38, 41, 18],⟨areaIndex (1,3,9),true,(106711/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[141, 127, 138, 129, 27],⟨areaIndex (3,5,9),true,(53201/500000)⟩⟩, .regular ⟨.polynomial 33,[164, 134, 10, 30, 106],⟨areaIndex (0,2,5),true,(41/250)⟩⟩,
   .regular ⟨.polynomial 41,[31, 1, 148, 135, 81],⟨areaIndex (1,5,9),true,(50041/100000)⟩⟩, .regular ⟨.polynomial 4,[4, 120, 136, 122, 20],⟨areaIndex (2,5,8),true,(32133/250000)⟩⟩,
   .regular ⟨.polynomial 5,[142, 34, 137, 131, 37],⟨areaIndex (3,5,9),true,(13633/125000)⟩⟩, .regular ⟨.polynomial 35,[162, 138, 16, 3, 161, 1, 84],⟨areaIndex (0,8,9),true,(101581/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(101581/1000000)⟩, ⟨areaIndex (3,5,9),true,(13633/125000)⟩, ⟨areaIndex (2,5,8),true,(32133/250000)⟩,
   ⟨areaIndex (1,5,9),true,(50041/100000)⟩, ⟨areaIndex (0,2,5),true,(41/250)⟩, ⟨areaIndex (3,5,9),true,(53201/500000)⟩,
   ⟨areaIndex (1,3,9),true,(106711/1000000)⟩, ⟨areaIndex (2,5,7),true,(68173/500000)⟩, ⟨areaIndex (5,7,9),true,(303063/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(303063/1000000)⟩, ⟨areaIndex (2,4,5),true,(314483/1000000)⟩, ⟨areaIndex (2,3,8),true,(323629/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[130, 35, 149, 147, 6, 7, 108],⟨areaIndex (1,3,7),true,(623/5000)⟩⟩, .regular ⟨.polynomial 36,[2, 142, 140, 21, 145, 128, 86],⟨areaIndex (4,8,9),true,(7097/62500)⟩⟩,
   .regular ⟨.polynomial 37,[29, 2, 125],⟨areaIndex (0,5,9),true,(309693/1000000)⟩⟩, .regular ⟨.polynomial 10,[158, 2, 149],⟨areaIndex (1,2,3),true,(1553/5000)⟩⟩,
   .regular ⟨.polynomial 13,[145, 6, 131],⟨areaIndex (2,4,5),true,(78633/250000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,4,9),false,(171367/250000)⟩⟩,
   .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 123] ⟨areaIndex (1,3,8),true,(2383/20000)⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [135, 30] ⟨areaIndex (4,5,9),true,(23029/200000)⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(1553/5000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,4,5),false,(314981/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,4),false,(171367/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[130, 143, 38, 174, 179, 17, 14],⟨areaIndex (1,8,9),true,(75877/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(75877/500000)⟩, ⟨areaIndex (2,3,4),false,(171367/250000)⟩, ⟨areaIndex (2,4,5),false,(314981/500000)⟩,
   ⟨areaIndex (1,2,5),true,(1553/5000)⟩, ⟨areaIndex (4,5,9),true,(23029/200000)⟩, ⟨areaIndex (1,3,8),true,(2383/20000)⟩,
   ⟨areaIndex (2,4,9),false,(171367/250000)⟩, ⟨areaIndex (2,4,5),true,(78633/250000)⟩, ⟨areaIndex (1,2,3),true,(1553/5000)⟩,
   ⟨areaIndex (0,5,9),true,(309693/1000000)⟩, ⟨areaIndex (4,8,9),true,(7097/62500)⟩, ⟨areaIndex (1,3,7),true,(623/5000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[128, 153, 162, 30, 129, 1],⟨areaIndex (2,3,8),false,(590911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[128, 150, 162, 168, 26, 25, 146],⟨areaIndex (3,4,7),true,(18569/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[129, 151, 163, 169, 7, 25, 31],⟨areaIndex (3,7,8),true,(28161/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[128, 147, 34, 8, 164, 145, 23],⟨areaIndex (7,8,9),true,(2957/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[128, 14, 4, 166, 185, 177, 13],⟨areaIndex (0,5,8),true,(57783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 3, 159, 163, 164, 12],⟨areaIndex (2,5,7),true,(136831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 4, 160, 164, 103, 153],⟨areaIndex (3,5,7),false,(648271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 5, 161, 165, 9, 103],⟨areaIndex (4,5,7),false,(25027/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 6, 162, 166, 128, 21, 12],⟨areaIndex (5,7,9),false,(299561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 6, 159, 167, 12, 173, 40],⟨areaIndex (1,5,7),true,(15169/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[130, 30, 159, 4, 34, 157, 155],⟨areaIndex (3,4,7),true,(95089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[131, 146, 32, 25, 35, 158, 156],⟨areaIndex (3,4,8),true,(6141/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(6141/50000)⟩, ⟨areaIndex (3,4,7),true,(95089/500000)⟩, ⟨areaIndex (1,5,7),true,(15169/62500)⟩,
   ⟨areaIndex (5,7,9),false,(299561/500000)⟩, ⟨areaIndex (4,5,7),false,(25027/50000)⟩, ⟨areaIndex (3,5,7),false,(648271/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(136831/1000000)⟩, ⟨areaIndex (0,5,8),true,(57783/500000)⟩, ⟨areaIndex (7,8,9),true,(2957/25000)⟩,
   ⟨areaIndex (3,7,8),true,(28161/200000)⟩, ⟨areaIndex (3,4,7),true,(18569/100000)⟩, ⟨areaIndex (2,3,8),false,(590911/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 149, 9, 156, 176, 2],⟨areaIndex (1,5,8),true,(30471/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 150, 151, 152, 39, 16, 180],⟨areaIndex (1,2,8),true,(45933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 151, 152, 153, 159, 27, 156],⟨areaIndex (3,8,9),true,(5999/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 150, 152, 9, 166],⟨areaIndex (2,5,8),true,(128967/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 28, 151],⟨areaIndex (0,5,9),true,(310147/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 179, 170],⟨areaIndex (1,2,4),true,(92433/250000)⟩⟩,
   .regular ⟨.polynomial 25,[176, 172, 7],⟨areaIndex (2,3,4),true,(188089/500000)⟩⟩, .regular ⟨.polynomial 26,[177, 169, 16],⟨areaIndex (2,3,8),true,(65361/200000)⟩⟩,
   .regular ⟨.polynomial 27,[173, 4, 159],⟨areaIndex (2,4,5),true,(314967/1000000)⟩⟩, .regular ⟨.polynomial 28,[171, 170, 17],⟨areaIndex (2,8,9),true,(7607/25000)⟩⟩,
   .regular ⟨.polynomial 29,[159, 157, 18],⟨areaIndex (5,7,9),true,(7607/25000)⟩⟩, .regular ⟨.polynomial 30,[182, 177, 181, 2, 24],⟨areaIndex (2,5,7),true,(13689/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(13689/100000)⟩, ⟨areaIndex (5,7,9),true,(7607/25000)⟩, ⟨areaIndex (2,8,9),true,(7607/25000)⟩,
   ⟨areaIndex (2,4,5),true,(314967/1000000)⟩, ⟨areaIndex (2,3,8),true,(65361/200000)⟩, ⟨areaIndex (2,3,4),true,(188089/500000)⟩,
   ⟨areaIndex (1,2,4),true,(92433/250000)⟩, ⟨areaIndex (0,5,9),true,(310147/1000000)⟩, ⟨areaIndex (2,5,8),true,(128967/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(5999/62500)⟩, ⟨areaIndex (1,2,8),true,(45933/250000)⟩, ⟨areaIndex (1,5,8),true,(30471/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[188, 166, 35, 37, 17],⟨areaIndex (1,3,9),true,(27007/250000)⟩⟩, .regular ⟨.polynomial 33,[206, 176, 8, 28, 148],⟨areaIndex (0,2,5),true,(165771/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 39, 190, 177, 123],⟨areaIndex (1,5,9),true,(501731/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 162, 178, 164, 18],⟨areaIndex (2,5,8),true,(8061/62500)⟩⟩,
   .regular ⟨.polynomial 5,[184, 32, 179, 173, 34],⟨areaIndex (3,5,9),true,(109779/1000000)⟩⟩, .regular ⟨.polynomial 35,[204, 180, 14, 3, 203, 1, 126],⟨areaIndex (0,8,9),true,(101927/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[172, 33, 191, 189, 5, 6, 150],⟨areaIndex (1,3,7),true,(31313/250000)⟩⟩, .regular ⟨.polynomial 36,[2, 184, 182, 19, 187, 170, 128],⟨areaIndex (4,8,9),true,(114769/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 2, 167],⟨areaIndex (0,5,9),true,(310493/1000000)⟩⟩, .regular ⟨.polynomial 10,[200, 2, 191],⟨areaIndex (1,2,3),true,(77813/250000)⟩⟩,
   .regular ⟨.polynomial 13,[187, 6, 173],⟨areaIndex (2,4,5),true,(9843/31250)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,4,9),false,(21407/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(21407/31250)⟩, ⟨areaIndex (2,4,5),true,(9843/31250)⟩, ⟨areaIndex (1,2,3),true,(77813/250000)⟩,
   ⟨areaIndex (0,5,9),true,(310493/1000000)⟩, ⟨areaIndex (4,8,9),true,(114769/1000000)⟩, ⟨areaIndex (1,3,7),true,(31313/250000)⟩,
   ⟨areaIndex (0,8,9),true,(101927/1000000)⟩, ⟨areaIndex (3,5,9),true,(109779/1000000)⟩, ⟨areaIndex (2,5,8),true,(8061/62500)⟩,
   ⟨areaIndex (1,5,9),true,(501731/1000000)⟩, ⟨areaIndex (0,2,5),true,(165771/1000000)⟩, ⟨areaIndex (1,3,9),true,(27007/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [16, 165] ⟨areaIndex (1,3,8),true,(120319/1000000)⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [177, 28] ⟨areaIndex (4,5,9),true,(115603/1000000)⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(77813/250000)⟩⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (2,4,5),false,(311911/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,4),false,(21407/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[172, 185, 36, 216, 221, 16, 14],⟨areaIndex (1,8,9),true,(152931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[170, 195, 204, 28, 171, 1],⟨areaIndex (2,3,8),false,(590583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[170, 192, 204, 210, 6, 23, 28],⟨areaIndex (3,7,8),true,(14199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[169, 188, 31, 7, 205, 186, 21],⟨areaIndex (7,8,9),true,(29669/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[169, 13, 3, 207, 226, 218, 12],⟨areaIndex (0,5,8),true,(115649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 35, 200, 204, 205, 11],⟨areaIndex (2,5,7),true,(6849/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 36, 201, 205, 144, 194],⟨areaIndex (3,5,7),false,(648103/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(648103/1000000)⟩, ⟨areaIndex (2,5,7),true,(6849/50000)⟩, ⟨areaIndex (0,5,8),true,(115649/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(29669/250000)⟩, ⟨areaIndex (3,7,8),true,(14199/100000)⟩, ⟨areaIndex (2,3,8),false,(590583/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(152931/1000000)⟩, ⟨areaIndex (2,3,4),false,(21407/31250)⟩, ⟨areaIndex (2,4,5),false,(311911/500000)⟩,
   ⟨areaIndex (1,2,5),true,(77813/250000)⟩, ⟨areaIndex (4,5,9),true,(115603/1000000)⟩, ⟨areaIndex (1,3,8),true,(120319/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 37, 202, 206, 8, 144],⟨areaIndex (4,5,7),false,(495983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 38, 203, 207, 169, 20, 11],⟨areaIndex (5,7,9),false,(598791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 6, 200, 208, 11, 214, 37],⟨areaIndex (1,5,7),true,(24379/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[171, 28, 200, 4, 32, 198, 196],⟨areaIndex (3,4,7),true,(19273/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[172, 187, 30, 24, 33, 199, 197],⟨areaIndex (3,4,8),true,(123481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 190, 9, 197, 217, 2],⟨areaIndex (1,5,8),true,(122071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 191, 192, 193, 36, 15, 221],⟨areaIndex (1,2,8),true,(46453/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 192, 193, 194, 200, 26, 197],⟨areaIndex (3,8,9),true,(48073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 191, 193, 9, 207],⟨areaIndex (2,5,8),true,(129061/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 27, 192],⟨areaIndex (0,5,9),true,(19411/62500)⟩⟩,
   .regular ⟨.polynomial 24,[3, 220, 211],⟨areaIndex (1,2,4),true,(92953/250000)⟩⟩, .regular ⟨.polynomial 25,[217, 213, 7],⟨areaIndex (2,3,4),true,(37873/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(37873/100000)⟩, ⟨areaIndex (1,2,4),true,(92953/250000)⟩, ⟨areaIndex (0,5,9),true,(19411/62500)⟩,
   ⟨areaIndex (2,5,8),true,(129061/1000000)⟩, ⟨areaIndex (3,8,9),true,(48073/500000)⟩, ⟨areaIndex (1,2,8),true,(46453/250000)⟩,
   ⟨areaIndex (1,5,8),true,(122071/1000000)⟩, ⟨areaIndex (3,4,8),true,(123481/1000000)⟩, ⟨areaIndex (3,4,7),true,(19273/100000)⟩,
   ⟨areaIndex (1,5,7),true,(24379/100000)⟩, ⟨areaIndex (5,7,9),false,(598791/1000000)⟩, ⟨areaIndex (4,5,7),false,(495983/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[218, 210, 16],⟨areaIndex (2,3,8),true,(32799/100000)⟩⟩, .regular ⟨.polynomial 27,[214, 4, 200],⟨areaIndex (2,4,5),true,(315061/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[212, 211, 17],⟨areaIndex (2,8,9),true,(76169/250000)⟩⟩, .regular ⟨.polynomial 29,[200, 198, 18],⟨areaIndex (5,7,9),true,(76169/250000)⟩⟩,
   .regular ⟨.polynomial 30,[223, 218, 222, 2, 23],⟨areaIndex (2,5,7),true,(136991/1000000)⟩⟩, .regular ⟨.polynomial 31,[229, 207, 34, 36, 17],⟨areaIndex (1,3,9),true,(6769/62500)⟩⟩,
   .regular ⟨.polynomial 33,[247, 217, 8, 27, 189],⟨areaIndex (0,2,5),true,(166117/1000000)⟩⟩, .regular ⟨.polynomial 41,[28, 38, 231, 218, 164],⟨areaIndex (1,5,9),true,(100411/200000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 203, 219, 205, 18],⟨areaIndex (2,5,8),true,(129063/1000000)⟩⟩, .regular ⟨.polynomial 5,[225, 31, 220, 214, 33],⟨areaIndex (3,5,9),true,(109913/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[245, 221, 14, 3, 244, 1, 167],⟨areaIndex (0,8,9),true,(51001/500000)⟩⟩, .regular ⟨.polynomial 7,[213, 32, 232, 230, 5, 6, 191],⟨areaIndex (1,3,7),true,(125379/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(125379/1000000)⟩, ⟨areaIndex (0,8,9),true,(51001/500000)⟩, ⟨areaIndex (3,5,9),true,(109913/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(129063/1000000)⟩, ⟨areaIndex (1,5,9),true,(100411/200000)⟩, ⟨areaIndex (0,2,5),true,(166117/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(6769/62500)⟩, ⟨areaIndex (2,5,7),true,(136991/1000000)⟩, ⟨areaIndex (5,7,9),true,(76169/250000)⟩,
   ⟨areaIndex (2,8,9),true,(76169/250000)⟩, ⟨areaIndex (2,4,5),true,(315061/1000000)⟩, ⟨areaIndex (2,3,8),true,(32799/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[2, 225, 223, 19, 228, 211, 169],⟨areaIndex (4,8,9),true,(14411/125000)⟩⟩, .regular ⟨.polynomial 37,[27, 2, 208],⟨areaIndex (0,5,9),true,(310651/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[241, 2, 232],⟨areaIndex (1,2,3),true,(311379/1000000)⟩⟩, .regular ⟨.polynomial 13,[228, 6, 214],⟨areaIndex (2,4,5),true,(315063/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (2,4,9),false,(684937/1000000)⟩⟩, .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [16, 206] ⟨areaIndex (1,3,8),true,(24151/200000)⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [218, 28] ⟨areaIndex (4,5,9),true,(115693/1000000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(311379/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20],⟨areaIndex (2,4,5),false,(62127/100000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,4),false,(684937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[213, 226, 36, 257, 262, 16, 14],⟨areaIndex (1,8,9),true,(76591/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[211, 236, 245, 28, 212, 1],⟨areaIndex (2,3,8),false,(590519/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(590519/1000000)⟩, ⟨areaIndex (1,8,9),true,(76591/500000)⟩, ⟨areaIndex (2,3,4),false,(684937/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(62127/100000)⟩, ⟨areaIndex (1,2,5),true,(311379/1000000)⟩, ⟨areaIndex (4,5,9),true,(115693/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(24151/200000)⟩, ⟨areaIndex (2,4,9),false,(684937/1000000)⟩, ⟨areaIndex (2,4,5),true,(315063/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(311379/1000000)⟩, ⟨areaIndex (0,5,9),true,(310651/1000000)⟩, ⟨areaIndex (4,8,9),true,(14411/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[211, 233, 245, 251, 6, 23, 28],⟨areaIndex (3,7,8),true,(28477/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[210, 229, 31, 7, 246, 227, 21],⟨areaIndex (7,8,9),true,(118817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[210, 13, 3, 248, 267, 259, 12],⟨areaIndex (0,5,8),true,(23133/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 35, 241, 245, 246, 11],⟨areaIndex (2,5,7),true,(137009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 36, 242, 246, 185, 235],⟨areaIndex (3,5,7),false,(64807/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 37, 243, 247, 8, 185],⟨areaIndex (4,5,7),false,(123527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 38, 244, 248, 210, 20, 11],⟨areaIndex (5,7,9),false,(598727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 6, 241, 249, 11, 255, 37],⟨areaIndex (1,5,7),true,(244073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[212, 28, 241, 4, 32, 239, 237],⟨areaIndex (3,4,7),true,(1211/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[213, 228, 30, 24, 33, 240, 238],⟨areaIndex (3,4,8),true,(30939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 231, 9, 238, 258, 2],⟨areaIndex (1,5,8),true,(61059/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 232, 233, 234, 36, 15, 262],⟨areaIndex (1,2,8),true,(9329/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9329/50000)⟩, ⟨areaIndex (1,5,8),true,(61059/500000)⟩, ⟨areaIndex (3,4,8),true,(30939/250000)⟩,
   ⟨areaIndex (3,4,7),true,(1211/6250)⟩, ⟨areaIndex (1,5,7),true,(244073/1000000)⟩, ⟨areaIndex (5,7,9),false,(598727/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(123527/250000)⟩, ⟨areaIndex (3,5,7),false,(64807/100000)⟩, ⟨areaIndex (2,5,7),true,(137009/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23133/200000)⟩, ⟨areaIndex (7,8,9),true,(118817/1000000)⟩, ⟨areaIndex (3,7,8),true,(28477/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 233, 234, 235, 241, 26, 238],⟨areaIndex (3,8,9),true,(96183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 11, 232, 234, 9, 248],⟨areaIndex (2,5,8),true,(3227/25000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 27, 233],⟨areaIndex (0,5,9),true,(310667/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 261, 252],⟨areaIndex (1,2,4),true,(18629/50000)⟩⟩,
   .regular ⟨.polynomial 25,[258, 254, 7],⟨areaIndex (2,3,4),true,(4747/12500)⟩⟩, .regular ⟨.polynomial 26,[259, 251, 16],⟨areaIndex (2,3,8),true,(65677/200000)⟩⟩,
   .regular ⟨.polynomial 27,[255, 4, 241],⟨areaIndex (2,4,5),true,(7877/25000)⟩⟩, .regular ⟨.polynomial 29,[240, 238, 17],⟨areaIndex (5,7,9),true,(304817/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[263, 258, 262, 1, 22],⟨areaIndex (2,5,7),true,(137011/1000000)⟩⟩, .regular ⟨.polynomial 31,[269, 247, 33, 35, 16],⟨areaIndex (1,3,9),true,(108357/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 257, 7, 26, 229],⟨areaIndex (0,2,5),true,(166187/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 37, 271, 258, 204],⟨areaIndex (1,5,9),true,(502117/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(502117/1000000)⟩, ⟨areaIndex (0,2,5),true,(166187/1000000)⟩, ⟨areaIndex (1,3,9),true,(108357/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(137011/1000000)⟩, ⟨areaIndex (5,7,9),true,(304817/1000000)⟩, ⟨areaIndex (2,4,5),true,(7877/25000)⟩,
   ⟨areaIndex (2,3,8),true,(65677/200000)⟩, ⟨areaIndex (2,3,4),true,(4747/12500)⟩, ⟨areaIndex (1,2,4),true,(18629/50000)⟩,
   ⟨areaIndex (0,5,9),true,(310667/1000000)⟩, ⟨areaIndex (2,5,8),true,(3227/25000)⟩, ⟨areaIndex (3,8,9),true,(96183/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 5,[264, 29, 259, 253, 31],⟨areaIndex (3,5,9),true,(109939/1000000)⟩⟩, .regular ⟨.polynomial 35,[284, 260, 12, 2, 283, 11, 206],⟨areaIndex (0,8,9),true,(51009/500000)⟩⟩,
   .regular ⟨.polynomial 7,[252, 30, 271, 269, 4, 5, 230],⟨areaIndex (1,3,7),true,(125403/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 264, 262, 17, 267, 250, 208],⟨areaIndex (4,8,9),true,(115501/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 2, 247],⟨areaIndex (0,5,9),true,(310683/1000000)⟩⟩, .regular ⟨.polynomial 10,[280, 2, 271],⟨areaIndex (1,2,3),true,(311403/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11],⟨areaIndex (2,4,9),false,(17123/25000)⟩⟩, .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [13, 244] ⟨areaIndex (1,3,8),true,(120901/1000000)⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [256, 25] ⟨areaIndex (4,5,9),true,(11571/100000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(311403/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (2,4,5),false,(7753/12500)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (2,3,4),false,(17123/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(17123/25000)⟩, ⟨areaIndex (2,4,5),false,(7753/12500)⟩, ⟨areaIndex (1,2,5),true,(311403/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(11571/100000)⟩, ⟨areaIndex (1,3,8),true,(120901/1000000)⟩, ⟨areaIndex (2,4,9),false,(17123/25000)⟩,
   ⟨areaIndex (1,2,3),true,(311403/1000000)⟩, ⟨areaIndex (0,5,9),true,(310683/1000000)⟩, ⟨areaIndex (4,8,9),true,(115501/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(125403/1000000)⟩, ⟨areaIndex (0,8,9),true,(51009/500000)⟩, ⟨areaIndex (3,5,9),true,(109939/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[251, 264, 33, 295, 300, 14, 12],⟨areaIndex (1,8,9),true,(15323/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[249, 274, 283, 25, 250, 1],⟨areaIndex (2,3,8),false,(295253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[249, 271, 283, 289, 6, 20, 25],⟨areaIndex (3,7,8),true,(142507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[248, 267, 28, 7, 284, 265, 19],⟨areaIndex (7,8,9),true,(59433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[248, 12, 3, 286, 305, 297, 11],⟨areaIndex (0,5,8),true,(115669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 32, 279, 283, 284, 22],⟨areaIndex (2,5,7),true,(27403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 33, 280, 284, 223, 273],⟨areaIndex (3,5,7),false,(10126/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 34, 281, 285, 8, 223],⟨areaIndex (4,5,7),false,(98671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 35, 282, 286, 248, 19, 11],⟨areaIndex (5,7,9),false,(299357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 6, 279, 287, 11, 293, 34],⟨areaIndex (1,5,7),true,(244149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[250, 26, 279, 4, 29, 277, 275],⟨areaIndex (3,4,7),true,(19417/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 268, 8, 275, 295, 1],⟨areaIndex (1,5,8),true,(12213/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(12213/100000)⟩, ⟨areaIndex (3,4,7),true,(19417/100000)⟩, ⟨areaIndex (1,5,7),true,(244149/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(299357/500000)⟩, ⟨areaIndex (4,5,7),false,(98671/200000)⟩, ⟨areaIndex (3,5,7),false,(10126/15625)⟩,
   ⟨areaIndex (2,5,7),true,(27403/200000)⟩, ⟨areaIndex (0,5,8),true,(115669/1000000)⟩, ⟨areaIndex (7,8,9),true,(59433/500000)⟩,
   ⟨areaIndex (3,7,8),true,(142507/1000000)⟩, ⟨areaIndex (2,3,8),false,(295253/500000)⟩, ⟨areaIndex (1,8,9),true,(15323/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 269, 270, 271, 32, 14, 299],⟨areaIndex (1,2,8),true,(23359/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 270, 271, 272, 278, 24, 275],⟨areaIndex (3,8,9),true,(96193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 10, 269, 271, 8, 285],⟨areaIndex (2,5,8),true,(129083/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 25, 270],⟨areaIndex (0,5,9),true,(310687/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 298, 289],⟨areaIndex (1,2,4),true,(46609/125000)⟩⟩, .regular ⟨.polynomial 25,[295, 291, 6],⟨areaIndex (2,3,4),true,(38017/100000)⟩⟩,
   .regular ⟨.polynomial 26,[296, 288, 15],⟨areaIndex (2,3,8),true,(328507/1000000)⟩⟩, .regular ⟨.polynomial 27,[292, 4, 278],⟨areaIndex (2,4,5),true,(315083/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[277, 275, 16],⟨areaIndex (5,7,9),true,(152433/500000)⟩⟩, .regular ⟨.polynomial 31,[305, 283, 30, 32, 14],⟨areaIndex (1,3,9),true,(108367/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[323, 293, 6, 24, 265],⟨areaIndex (0,2,5),true,(166201/1000000)⟩⟩, .regular ⟨.polynomial 5,[299, 26, 294, 288, 28],⟨areaIndex (3,5,9),true,(13743/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(13743/125000)⟩, ⟨areaIndex (0,2,5),true,(166201/1000000)⟩, ⟨areaIndex (1,3,9),true,(108367/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(152433/500000)⟩, ⟨areaIndex (2,4,5),true,(315083/1000000)⟩, ⟨areaIndex (2,3,8),true,(328507/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38017/100000)⟩, ⟨areaIndex (1,2,4),true,(46609/125000)⟩, ⟨areaIndex (0,5,9),true,(310687/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(129083/1000000)⟩, ⟨areaIndex (3,8,9),true,(96193/1000000)⟩, ⟨areaIndex (1,2,8),true,(23359/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[319, 295, 10, 1, 318, 9, 241],⟨areaIndex (0,8,9),true,(51011/500000)⟩⟩, .regular ⟨.polynomial 7,[287, 27, 306, 304, 3, 19, 265],⟨areaIndex (1,3,7),true,(3919/31250)⟩⟩,
   .regular ⟨.polynomial 37,[21, 1, 281],⟨areaIndex (0,5,9),true,(310691/1000000)⟩⟩, .regular ⟨.polynomial 10,[314, 1, 305],⟨areaIndex (1,2,3),true,(19463/62500)⟩⟩,
   .regular ⟨.polynomial 17,[8],⟨areaIndex (2,4,9),false,(684917/1000000)⟩⟩, .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [10, 278] ⟨areaIndex (1,3,8),true,(24189/200000)⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [290, 21] ⟨areaIndex (4,5,9),true,(57857/500000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(19463/62500)⟩⟩,
   .regular ⟨.polynomial 22,[14],⟨areaIndex (2,4,5),false,(61983/100000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (2,3,4),false,(684917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[282, 307, 316, 21, 283, 0],⟨areaIndex (2,3,8),false,(73813/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[282, 304, 316, 322, 5, 16, 21],⟨areaIndex (3,7,8),true,(142543/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(142543/1000000)⟩, ⟨areaIndex (2,3,8),false,(73813/125000)⟩, ⟨areaIndex (2,3,4),false,(684917/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(61983/100000)⟩, ⟨areaIndex (1,2,5),true,(19463/62500)⟩, ⟨areaIndex (4,5,9),true,(57857/500000)⟩,
   ⟨areaIndex (1,3,8),true,(24189/200000)⟩, ⟨areaIndex (2,4,9),false,(684917/1000000)⟩, ⟨areaIndex (1,2,3),true,(19463/62500)⟩,
   ⟨areaIndex (0,5,9),true,(310691/1000000)⟩, ⟨areaIndex (1,3,7),true,(3919/31250)⟩, ⟨areaIndex (0,8,9),true,(51011/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[281, 300, 24, 6, 317, 298, 15],⟨areaIndex (7,8,9),true,(118881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 26, 311, 315, 316, 17],⟨areaIndex (2,5,7),true,(17127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 27, 312, 316, 255, 305],⟨areaIndex (3,5,7),false,(648063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 28, 313, 317, 6, 255],⟨areaIndex (4,5,7),false,(98611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[6, 29, 314, 318, 280, 16, 9],⟨areaIndex (5,7,9),false,(74839/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[6, 5, 311, 319, 9, 325, 29],⟨areaIndex (1,5,7),true,(244169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[282, 21, 311, 4, 24, 309, 307],⟨areaIndex (3,4,7),true,(194331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 300, 7, 307, 327, 1],⟨areaIndex (1,5,8),true,(122133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 301, 302, 303, 27, 12, 331],⟨areaIndex (1,2,8),true,(37397/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 302, 303, 304, 310, 21, 307],⟨areaIndex (3,8,9),true,(19239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 9, 301, 303, 8, 317],⟨areaIndex (2,5,8),true,(32271/250000)⟩⟩, .regular ⟨.polynomial 25,[325, 321, 4],⟨areaIndex (2,3,4),true,(380331/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(380331/1000000)⟩, ⟨areaIndex (2,5,8),true,(32271/250000)⟩, ⟨areaIndex (3,8,9),true,(19239/200000)⟩,
   ⟨areaIndex (1,2,8),true,(37397/200000)⟩, ⟨areaIndex (1,5,8),true,(122133/1000000)⟩, ⟨areaIndex (3,4,7),true,(194331/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(244169/1000000)⟩, ⟨areaIndex (5,7,9),false,(74839/125000)⟩, ⟨areaIndex (4,5,7),false,(98611/200000)⟩,
   ⟨areaIndex (3,5,7),false,(648063/1000000)⟩, ⟨areaIndex (2,5,7),true,(17127/125000)⟩, ⟨areaIndex (7,8,9),true,(118881/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[326, 318, 12],⟨areaIndex (2,3,8),true,(328543/1000000)⟩⟩, .regular ⟨.polynomial 27,[322, 2, 308],⟨areaIndex (2,4,5),true,(78771/250000)⟩⟩,
   .regular ⟨.polynomial 28,[320, 319, 13],⟨areaIndex (2,8,9),true,(304881/1000000)⟩⟩, .regular ⟨.polynomial 29,[308, 306, 14],⟨areaIndex (5,7,9),true,(304881/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[336, 314, 26, 28, 13],⟨areaIndex (1,3,9),true,(108369/1000000)⟩⟩, .regular ⟨.polynomial 33,[354, 324, 26, 21, 296],⟨areaIndex (0,2,5),true,(41551/250000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 30, 338, 325, 271],⟨areaIndex (1,5,9),true,(502131/1000000)⟩⟩, .regular ⟨.polynomial 5,[331, 24, 326, 320, 26],⟨areaIndex (3,5,9),true,(21989/200000)⟩⟩,
   .regular ⟨.polynomial 7,[318, 24, 337, 335, 3, 18, 296],⟨areaIndex (1,3,7),true,(125409/1000000)⟩⟩, .regular ⟨.polynomial 10,[344, 0, 335],⟨areaIndex (1,2,3),true,(311409/1000000)⟩⟩,
   .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [9, 307] ⟨areaIndex (1,3,8),true,(120959/1000000)⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,5),true,(311409/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(311409/1000000)⟩, ⟨areaIndex (1,3,8),true,(120959/1000000)⟩, ⟨areaIndex (1,2,3),true,(311409/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(125409/1000000)⟩, ⟨areaIndex (3,5,9),true,(21989/200000)⟩, ⟨areaIndex (1,5,9),true,(502131/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(41551/250000)⟩, ⟨areaIndex (1,3,9),true,(108369/1000000)⟩, ⟨areaIndex (5,7,9),true,(304881/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(304881/1000000)⟩, ⟨areaIndex (2,4,5),true,(78771/250000)⟩, ⟨areaIndex (2,3,8),true,(328543/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[12],⟨areaIndex (2,4,5),false,(619669/1000000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,4),false,(171229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[310, 335, 344, 17, 311, 0],⟨areaIndex (2,3,8),false,(590503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[310, 332, 344, 350, 4, 14, 17],⟨areaIndex (3,7,8),true,(142553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[309, 328, 20, 5, 345, 326, 12],⟨areaIndex (7,8,9),true,(59443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 22, 339, 343, 282, 332],⟨areaIndex (3,5,7),false,(324031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 23, 340, 344, 5, 282],⟨areaIndex (4,5,7),false,(246469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[4, 3, 337, 345, 7, 351, 23],⟨areaIndex (1,5,7),true,(122087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[308, 16, 337, 30, 20, 335, 333],⟨areaIndex (3,4,7),true,(194393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[309, 324, 18, 22, 21, 336, 334],⟨areaIndex (3,4,8),true,(15491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 327, 6, 334, 354, 2],⟨areaIndex (1,5,8),true,(61067/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 328, 329, 330, 336, 15, 333],⟨areaIndex (3,8,9),true,(24049/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(24049/250000)⟩, ⟨areaIndex (1,5,8),true,(61067/500000)⟩, ⟨areaIndex (3,4,8),true,(15491/125000)⟩,
   ⟨areaIndex (3,4,7),true,(194393/1000000)⟩, ⟨areaIndex (1,5,7),true,(122087/500000)⟩, ⟨areaIndex (4,5,7),false,(246469/500000)⟩,
   ⟨areaIndex (3,5,7),false,(324031/500000)⟩, ⟨areaIndex (7,8,9),true,(59443/500000)⟩, ⟨areaIndex (3,7,8),true,(142553/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(590503/1000000)⟩, ⟨areaIndex (2,3,4),false,(171229/250000)⟩, ⟨areaIndex (2,4,5),false,(619669/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[350, 346, 3],⟨areaIndex (2,3,4),true,(380393/1000000)⟩⟩, .regular ⟨.polynomial 26,[351, 343, 9],⟨areaIndex (2,3,8),true,(328553/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[331, 329, 9],⟨areaIndex (5,7,9),true,(152443/500000)⟩⟩, .regular ⟨.polynomial 31,[359, 337, 18, 19, 9],⟨areaIndex (1,3,9),true,(10837/100000)⟩⟩,
   .regular ⟨.polynomial 35,[371, 347, 4, 22, 370, 29, 293],⟨areaIndex (0,8,9),true,(102023/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 350, 348, 7, 353, 336, 294],⟨areaIndex (4,8,9),true,(115633/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[73, 1, 333],⟨areaIndex (0,5,9),true,(77673/250000)⟩⟩, .support 18 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [5, 328] ⟨areaIndex (1,3,8),true,(60481/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[331, 344, 75, 375, 380, 4, 25],⟨areaIndex (1,8,9),true,(76621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[328, 350, 362, 368, 1, 7, 9],⟨areaIndex (3,7,8),true,(35639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[327, 346, 11, 2, 363, 344, 7],⟨areaIndex (7,8,9),true,(118887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[327, 5, 2, 365, 384, 376, 4],⟨areaIndex (0,5,8),true,(11567/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(11567/100000)⟩, ⟨areaIndex (7,8,9),true,(118887/1000000)⟩, ⟨areaIndex (3,7,8),true,(35639/250000)⟩,
   ⟨areaIndex (1,8,9),true,(76621/500000)⟩, ⟨areaIndex (1,3,8),true,(60481/500000)⟩, ⟨areaIndex (0,5,9),true,(77673/250000)⟩,
   ⟨areaIndex (4,8,9),true,(115633/1000000)⟩, ⟨areaIndex (0,8,9),true,(102023/1000000)⟩, ⟨areaIndex (1,3,9),true,(10837/100000)⟩,
   ⟨areaIndex (5,7,9),true,(152443/500000)⟩, ⟨areaIndex (2,3,8),true,(328553/1000000)⟩, ⟨areaIndex (2,3,4),true,(380393/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[324, 9, 353, 46, 11, 351, 349],⟨areaIndex (3,4,7),true,(12151/62500)⟩⟩, .regular ⟨.polynomial 23,[1, 8, 340],⟨areaIndex (0,5,9),true,(310693/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[364, 360, 1],⟨areaIndex (2,3,4),true,(5944/15625)⟩⟩, .regular ⟨.polynomial 26,[365, 357, 5],⟨areaIndex (2,3,8),true,(82139/250000)⟩⟩,
   .regular ⟨.polynomial 29,[345, 343, 5],⟨areaIndex (5,7,9),true,(304887/1000000)⟩⟩, .regular ⟨.polynomial 42,[31, 346, 373, 359, 29, 7, 306],⟨areaIndex (1,7,8),true,(28621/200000)⟩⟩,
   .regular ⟨.polynomial 43,[372, 0, 348],⟨areaIndex (1,4,7),true,(65821/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(65821/200000)⟩, ⟨areaIndex (1,7,8),true,(28621/200000)⟩, ⟨areaIndex (5,7,9),true,(304887/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(82139/250000)⟩, ⟨areaIndex (2,3,4),true,(5944/15625)⟩, ⟨areaIndex (0,5,9),true,(310693/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12151/62500)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(310693/1000000)⟩, ⟨areaIndex (1,3,7),true,(125409/1000000)⟩, ⟨areaIndex (1,4,7),true,(65821/200000)⟩,
   ⟨areaIndex (2,3,4),true,(5944/15625)⟩, ⟨areaIndex (2,3,8),true,(82139/250000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (5,7,9),true,(304887/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmppStage0
