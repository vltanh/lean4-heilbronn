module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(721/1000)), ((106957/1000000),(201211/500000)), ((246217/500000),(204899/250000)), ((60691/100000),(907/1000)), ((300243/1000000),(183823/250000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9477/20000),(204899/250000)), ((26099/200000),(290277/500000)), ((21391/200000),(24321/40000)), ((274449/1000000),(448527/500000)), ((814051/1000000),(1)), ((78301/200000),(361889/500000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(27573778663/50000000000)⟩, ⟨areaIndex (3,5,9),false,(532788257/1000000000)⟩, ⟨areaIndex (2,5,9),false,(215994723913/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(4802694121/6250000000)⟩, ⟨areaIndex (2,3,5),false,(477101819/500000000)⟩, ⟨areaIndex (2,3,4),false,(681883237/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(183823/250000)⟩, ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩, ⟨areaIndex (1,2,9),false,(257896215071/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(712639/1000000)⟩, ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,3,4),false,(145292946231/200000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(10107434369/12500000000)⟩, ⟨areaIndex (0,2,3),false,(109180607/125000000)⟩,
   ⟨areaIndex (0,1,4),false,(64242127/100000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(15766546599/50000000000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(300243/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(814743963/2000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩,
   ⟨areaIndex (1,3,4),true,(29566491/100000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(353864289/1000000000)⟩, ⟨areaIndex (0,2,3),true,(36509794411/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (27573778663/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (532788257/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (215994723913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (4802694121/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477101819/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (681883237/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (183823/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (257896215071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (145292946231/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (10107434369/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (109180607/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (64242127/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (15766546599/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (300243/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (814743963/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60691/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (29566491/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (353864289/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36509794411/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (36290183831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 5 2 3 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 3 1 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 4 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 4 1 2 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 0 1 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 1 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 1 2 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 1 2 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 9 1 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((121699/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((121699/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms37 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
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
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,8,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 7 0 1 3 4

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 3 5 1 2 4 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 3 5 2 4 8 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 9 0 2 4 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 5 9 2 3 4 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,2,4,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,2,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (4,5,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (1,2,3) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,4,5) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (4,5,9) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 5 0 1 4 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,3,4) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,3,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,3,5) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 35, 51, 45, 14],⟨areaIndex (1,2,5),true,(259/2500)⟩⟩, .regular ⟨.polynomial 1,[58, 30, 53, 44, 13],⟨areaIndex (1,2,4),true,(179647/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 33, 54, 36, 7],⟨areaIndex (0,2,7),true,(98057/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 34, 37, 35, 8],⟨areaIndex (2,5,7),true,(135601/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 25, 45, 37, 8],⟨areaIndex (1,3,9),true,(17591/125000)⟩⟩, .regular ⟨.polynomial 5,[59, 40, 54, 4, 12],⟨areaIndex (0,2,5),true,(18877/200000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 27, 55, 44, 13],⟨areaIndex (0,5,9),true,(70503/500000)⟩⟩, .regular ⟨.polynomial 7,[48, 23, 45, 29, 8],⟨areaIndex (1,5,8),true,(88523/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 24, 36, 30, 9],⟨areaIndex (2,5,8),true,(88091/500000)⟩⟩, .regular ⟨.polynomial 9,[34, 8, 40, 50, 43, 49, 14],⟨areaIndex (1,5,7),true,(33739/250000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 47, 31, 54, 43, 0, 12],⟨areaIndex (1,3,7),true,(59631/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 44, 48, 46, 49, 45, 21],⟨areaIndex (5,7,9),true,(35577/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(35577/200000)⟩, ⟨areaIndex (1,3,7),true,(59631/500000)⟩, ⟨areaIndex (1,5,7),true,(33739/250000)⟩,
   ⟨areaIndex (2,5,8),true,(88091/500000)⟩, ⟨areaIndex (1,5,8),true,(88523/500000)⟩, ⟨areaIndex (0,5,9),true,(70503/500000)⟩,
   ⟨areaIndex (0,2,5),true,(18877/200000)⟩, ⟨areaIndex (1,3,9),true,(17591/125000)⟩, ⟨areaIndex (2,5,7),true,(135601/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(98057/1000000)⟩, ⟨areaIndex (1,2,4),true,(179647/1000000)⟩, ⟨areaIndex (1,2,5),true,(259/2500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 45, 0, 48, 29, 46, 16],⟨areaIndex (4,7,9),true,(26599/250000)⟩⟩, .regular ⟨.polynomial 13,[35, 42, 29, 49, 34, 43, 16],⟨areaIndex (3,8,9),true,(50649/500000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 37, 41, 56, 51, 50, 22],⟨areaIndex (3,4,7),true,(120383/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 33, 50, 54, 14, 39, 22],⟨areaIndex (2,4,8),true,(101129/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 32, 55, 9, 63, 54, 16],⟨areaIndex (0,1,8),true,(139527/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 33, 41, 55, 56, 38, 17],⟨areaIndex (1,3,8),true,(165609/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 5, 70, 55, 73, 45, 27],⟨areaIndex (0,7,9),true,(48237/500000)⟩⟩, .regular ⟨.polynomial 19,[55, 56, 61, 46, 17, 39, 29],⟨areaIndex (4,7,9),true,(108531/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 57, 61, 47, 19, 40, 30],⟨areaIndex (5,7,9),true,(202083/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 68, 60],⟨areaIndex (0,1,4),true,(325527/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 3, 49],⟨areaIndex (0,2,9),true,(287531/1000000)⟩⟩, .regular ⟨.polynomial 23,[67, 12, 57],⟨areaIndex (1,2,3),true,(152631/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(152631/500000)⟩, ⟨areaIndex (0,2,9),true,(287531/1000000)⟩, ⟨areaIndex (0,1,4),true,(325527/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(202083/1000000)⟩, ⟨areaIndex (4,7,9),true,(108531/1000000)⟩, ⟨areaIndex (0,7,9),true,(48237/500000)⟩,
   ⟨areaIndex (1,3,8),true,(165609/1000000)⟩, ⟨areaIndex (0,1,8),true,(139527/1000000)⟩, ⟨areaIndex (2,4,8),true,(101129/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120383/1000000)⟩, ⟨areaIndex (3,8,9),true,(50649/500000)⟩, ⟨areaIndex (4,7,9),true,(26599/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[63, 16, 42],⟨areaIndex (1,4,5),true,(181523/500000)⟩⟩, .regular ⟨.polynomial 25,[59, 56, 10],⟨areaIndex (2,3,4),true,(306383/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 17, 44],⟨areaIndex (2,4,5),true,(370311/1000000)⟩⟩, .regular ⟨.polynomial 27,[58, 54, 7],⟨areaIndex (2,4,9),true,(294531/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 55, 7],⟨areaIndex (2,5,9),true,(107671/250000)⟩⟩, .regular ⟨.polynomial 29,[51, 15, 45],⟨areaIndex (3,5,9),true,(143649/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (1,3,4),false,(674473/1000000)⟩⟩, .regular ⟨.polynomial 31,[48],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 32,[55],⟨areaIndex (4,5,9),false,(103099/200000)⟩⟩, .regular ⟨.polynomial 33,[59],⟨areaIndex (3,5,9),false,(103099/200000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (1,2,5),true,(152631/500000)⟩⟩, .regular ⟨.polynomial 35,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152631/500000)⟩, ⟨areaIndex (3,5,9),false,(103099/200000)⟩,
   ⟨areaIndex (4,5,9),false,(103099/200000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (1,3,4),false,(674473/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(143649/500000)⟩, ⟨areaIndex (2,5,9),true,(107671/250000)⟩, ⟨areaIndex (2,4,9),true,(294531/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(370311/1000000)⟩, ⟨areaIndex (2,3,4),true,(306383/1000000)⟩, ⟨areaIndex (1,4,5),true,(181523/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[71],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (2,4,5),false,(693617/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11],⟨areaIndex (2,3,4),false,(629689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[54, 78, 86, 22, 96, 52],⟨areaIndex (0,2,8),false,(28051/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[55, 79, 87, 23, 34, 5, 2],⟨areaIndex (2,5,8),false,(21747/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[51, 75, 30, 85, 80, 25, 65],⟨areaIndex (4,7,8),true,(94499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[50, 69, 79, 86, 84, 16, 65],⟨areaIndex (3,4,7),true,(33603/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[51, 70, 80, 87, 84, 78, 13],⟨areaIndex (3,5,7),true,(26141/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[52, 71, 81, 88, 36, 35, 60],⟨areaIndex (5,7,8),true,(7697/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[52, 67, 37, 27, 82, 65, 24],⟨areaIndex (7,8,9),true,(55623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[52, 64, 38, 85, 90, 77, 42],⟨areaIndex (2,7,8),true,(24597/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[53, 65, 39, 86, 36, 4, 3],⟨areaIndex (3,7,8),true,(168817/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(168817/1000000)⟩, ⟨areaIndex (2,7,8),true,(24597/250000)⟩, ⟨areaIndex (7,8,9),true,(55623/500000)⟩,
   ⟨areaIndex (5,7,8),true,(7697/62500)⟩, ⟨areaIndex (3,5,7),true,(26141/62500)⟩, ⟨areaIndex (3,4,7),true,(33603/200000)⟩,
   ⟨areaIndex (4,7,8),true,(94499/1000000)⟩, ⟨areaIndex (2,5,8),false,(21747/50000)⟩, ⟨areaIndex (0,2,8),false,(28051/50000)⟩,
   ⟨areaIndex (2,3,4),false,(629689/1000000)⟩, ⟨areaIndex (2,4,5),false,(693617/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[54, 66, 40, 87, 43, 71, 18],⟨areaIndex (3,8,9),true,(123611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 6, 80, 83, 106, 105, 27],⟨areaIndex (0,1,7),true,(28081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 7, 81, 84, 15, 91, 25],⟨areaIndex (1,5,7),true,(358347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 8, 82, 85, 86, 24],⟨areaIndex (2,5,7),true,(15719/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 9, 83, 86, 14, 15],⟨areaIndex (4,5,7),false,(66741/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[14, 10, 84, 87, 21, 23, 70],⟨areaIndex (5,7,9),false,(424391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[22, 33, 81, 2, 19, 97],⟨areaIndex (1,2,7),true,(100201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[23, 34, 82, 3, 27, 72],⟨areaIndex (4,7,9),true,(118539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[22, 72, 7, 78, 109, 50, 33],⟨areaIndex (0,2,8),true,(178069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[23, 73, 8, 79, 33, 22, 100],⟨areaIndex (1,2,8),true,(58007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[24, 74, 9, 80, 22, 91],⟨areaIndex (2,3,8),false,(7037/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[25, 75, 10, 81, 94, 30],⟨areaIndex (2,5,8),true,(202903/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(202903/1000000)⟩, ⟨areaIndex (2,3,8),false,(7037/12500)⟩, ⟨areaIndex (1,2,8),true,(58007/200000)⟩,
   ⟨areaIndex (0,2,8),true,(178069/1000000)⟩, ⟨areaIndex (4,7,9),true,(118539/1000000)⟩, ⟨areaIndex (1,2,7),true,(100201/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(424391/1000000)⟩, ⟨areaIndex (4,5,7),false,(66741/125000)⟩, ⟨areaIndex (2,5,7),true,(15719/100000)⟩,
   ⟨areaIndex (1,5,7),true,(358347/1000000)⟩, ⟨areaIndex (0,1,7),true,(28081/200000)⟩, ⟨areaIndex (3,8,9),true,(123611/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[7, 15, 18, 78, 38, 114, 10],⟨areaIndex (0,1,8),true,(15489/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 16, 19, 79, 84, 31, 81],⟨areaIndex (3,8,9),true,(31847/250000)⟩⟩,
   .support 37 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [40, 73] ⟨areaIndex (0,1,3),true,(19767/100000)⟩, .regular ⟨.polynomial 38,[16, 18],⟨areaIndex (2,3,5),true,(72839/100000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 111, 103],⟨areaIndex (0,1,4),true,(34089/100000)⟩⟩, .regular ⟨.polynomial 40,[8, 112, 49],⟨areaIndex (0,2,4),true,(186099/500000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 103, 93],⟨areaIndex (1,2,9),true,(286201/1000000)⟩⟩, .regular ⟨.polynomial 42,[101, 98, 24],⟨areaIndex (2,3,4),true,(70803/200000)⟩⟩,
   .regular ⟨.polynomial 43,[102, 21, 20],⟨areaIndex (2,3,8),true,(72041/200000)⟩⟩, .regular ⟨.polynomial 44,[53, 9, 87],⟨areaIndex (2,4,5),true,(49629/125000)⟩⟩,
   .regular ⟨.polynomial 45,[101, 97, 14],⟨areaIndex (2,4,9),true,(304539/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 98, 50],⟨areaIndex (2,5,9),true,(452273/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(452273/1000000)⟩, ⟨areaIndex (2,4,9),true,(304539/1000000)⟩, ⟨areaIndex (2,4,5),true,(49629/125000)⟩,
   ⟨areaIndex (2,3,8),true,(72041/200000)⟩, ⟨areaIndex (2,3,4),true,(70803/200000)⟩, ⟨areaIndex (1,2,9),true,(286201/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(186099/500000)⟩, ⟨areaIndex (0,1,4),true,(34089/100000)⟩, ⟨areaIndex (2,3,5),true,(72839/100000)⟩,
   ⟨areaIndex (0,1,3),true,(19767/100000)⟩, ⟨areaIndex (3,8,9),true,(31847/250000)⟩, ⟨areaIndex (0,1,8),true,(15489/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[25, 99, 26],⟨areaIndex (2,8,9),true,(151317/500000)⟩⟩, .regular ⟨.polynomial 48,[95, 11, 89],⟨areaIndex (3,5,9),true,(78347/250000)⟩⟩,
   .regular ⟨.polynomial 49,[92, 32, 29],⟨areaIndex (4,5,7),true,(310651/1000000)⟩⟩, .regular ⟨.polynomial 50,[40, 108, 8, 11, 43],⟨areaIndex (1,2,3),true,(328509/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[41, 5, 9, 6, 44],⟨areaIndex (1,2,4),true,(286539/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 108, 111, 7, 38],⟨areaIndex (2,5,7),true,(33243/200000)⟩⟩,
   .regular ⟨.polynomial 5,[132, 14, 127, 43, 85],⟨areaIndex (0,2,5),true,(38611/250000)⟩⟩, .regular ⟨.polynomial 52,[0, 5, 128, 7, 43],⟨areaIndex (0,5,9),true,(96243/500000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 6, 121, 8, 44],⟨areaIndex (1,5,9),true,(102027/250000)⟩⟩, .regular ⟨.polynomial 7,[122, 97, 0, 103, 47],⟨areaIndex (1,5,8),true,(91559/500000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 98, 10, 104, 48],⟨areaIndex (2,5,8),true,(106501/500000)⟩⟩, .regular ⟨.polynomial 54,[32, 110, 120, 5, 29],⟨areaIndex (1,2,7),true,(114951/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114951/1000000)⟩, ⟨areaIndex (2,5,8),true,(106501/500000)⟩, ⟨areaIndex (1,5,8),true,(91559/500000)⟩,
   ⟨areaIndex (1,5,9),true,(102027/250000)⟩, ⟨areaIndex (0,5,9),true,(96243/500000)⟩, ⟨areaIndex (0,2,5),true,(38611/250000)⟩,
   ⟨areaIndex (2,5,7),true,(33243/200000)⟩, ⟨areaIndex (1,2,4),true,(286539/1000000)⟩, ⟨areaIndex (1,2,3),true,(328509/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(310651/1000000)⟩, ⟨areaIndex (3,5,9),true,(78347/250000)⟩, ⟨areaIndex (2,8,9),true,(151317/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[15, 100, 11, 106, 43],⟨areaIndex (3,8,9),true,(141729/1000000)⟩⟩, .regular ⟨.polynomial 10,[21, 122, 11, 1, 118, 34, 53],⟨areaIndex (1,3,7),true,(190139/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 119, 123, 22, 5, 120, 96],⟨areaIndex (5,7,9),true,(215081/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 120, 0, 19, 104, 121, 51],⟨areaIndex (4,7,9),true,(144409/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 119, 138, 4, 23, 122, 57],⟨areaIndex (0,2,7),true,(121809/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 111, 128, 25, 31, 115, 96],⟨areaIndex (2,4,8),true,(6129/50000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 16, 17, 116, 19, 112, 54],⟨areaIndex (4,8,9),true,(104611/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 109, 27, 130, 56, 115, 98],⟨areaIndex (2,4,8),true,(127953/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[27, 108, 131, 12, 139, 11, 59],⟨areaIndex (0,1,8),true,(42463/250000)⟩⟩, .regular ⟨.polynomial 59,[27, 109, 1, 13, 140, 21, 60],⟨areaIndex (0,2,8),true,(196519/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[26, 7, 125, 20, 128, 111, 62],⟨areaIndex (3,4,7),true,(2844/15625)⟩⟩, .regular ⟨.polynomial 18,[152, 7, 29, 132, 30, 122, 104],⟨areaIndex (0,7,9),true,(3497/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(3497/31250)⟩, ⟨areaIndex (3,4,7),true,(2844/15625)⟩, ⟨areaIndex (0,2,8),true,(196519/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(42463/250000)⟩, ⟨areaIndex (2,4,8),true,(127953/1000000)⟩, ⟨areaIndex (4,8,9),true,(104611/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(6129/50000)⟩, ⟨areaIndex (0,2,7),true,(121809/1000000)⟩, ⟨areaIndex (4,7,9),true,(144409/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(215081/1000000)⟩, ⟨areaIndex (1,3,7),true,(190139/1000000)⟩, ⟨areaIndex (3,8,9),true,(141729/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[32, 133, 137, 123, 61, 116, 106],⟨areaIndex (5,7,9),true,(236047/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 144, 136],⟨areaIndex (0,1,4),true,(88963/250000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 145, 6],⟨areaIndex (0,2,4),true,(6523/15625)⟩⟩, .regular ⟨.polynomial 22,[10, 3, 126],⟨areaIndex (0,2,9),true,(326713/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 14, 134],⟨areaIndex (1,2,3),true,(39809/100000)⟩⟩, .regular ⟨.polynomial 62,[17, 138, 128],⟨areaIndex (1,2,9),true,(300951/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[141, 20, 120],⟨areaIndex (1,4,5),true,(184559/500000)⟩⟩, .regular ⟨.polynomial 25,[137, 134, 8],⟨areaIndex (2,3,4),true,(23001/62500)⟩⟩,
   .regular ⟨.polynomial 26,[12, 21, 122],⟨areaIndex (2,4,5),true,(86791/200000)⟩⟩, .regular ⟨.polynomial 27,[136, 132, 17],⟨areaIndex (2,4,9),true,(330409/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 133, 9],⟨areaIndex (2,5,9),true,(247631/500000)⟩⟩, .regular ⟨.polynomial 29,[129, 22, 123],⟨areaIndex (3,5,9),true,(327729/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(327729/1000000)⟩, ⟨areaIndex (2,5,9),true,(247631/500000)⟩, ⟨areaIndex (2,4,9),true,(330409/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(86791/200000)⟩, ⟨areaIndex (2,3,4),true,(23001/62500)⟩, ⟨areaIndex (1,4,5),true,(184559/500000)⟩,
   ⟨areaIndex (1,2,9),true,(300951/1000000)⟩, ⟨areaIndex (1,2,3),true,(39809/100000)⟩, ⟨areaIndex (0,2,9),true,(326713/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(6523/15625)⟩, ⟨areaIndex (0,1,4),true,(88963/250000)⟩, ⟨areaIndex (5,7,9),true,(236047/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 63,[126, 17, 124],⟨areaIndex (4,5,9),true,(290611/1000000)⟩⟩, .regular ⟨.polynomial 31,[0],⟨areaIndex (2,5,9),false,(709389/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(252369/500000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (1,2,5),true,(39809/100000)⟩⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(39499/62500)⟩⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (2,3,4),false,(113209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[129, 153, 161, 21, 35, 2, 1],⟨areaIndex (2,5,8),false,(369019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[123, 142, 152, 31, 156, 51, 7],⟨areaIndex (3,5,7),true,(450307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[124, 143, 153, 32, 13, 11, 7],⟨areaIndex (4,5,7),true,(330611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[125, 144, 154, 33, 35, 34, 133],⟨areaIndex (5,7,8),true,(26177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[124, 136, 36, 157, 17, 14, 54],⟨areaIndex (2,3,8),true,(2087/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[125, 137, 37, 158, 35, 150, 41],⟨areaIndex (2,7,8),true,(26259/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(26259/250000)⟩, ⟨areaIndex (2,3,8),true,(2087/5000)⟩, ⟨areaIndex (5,7,8),true,(26177/200000)⟩,
   ⟨areaIndex (4,5,7),true,(330611/1000000)⟩, ⟨areaIndex (3,5,7),true,(450307/1000000)⟩, ⟨areaIndex (2,5,8),false,(369019/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(113209/200000)⟩, ⟨areaIndex (2,4,5),false,(39499/62500)⟩, ⟨areaIndex (1,2,5),true,(39809/100000)⟩,
   ⟨areaIndex (4,5,9),false,(252369/500000)⟩, ⟨areaIndex (2,5,9),false,(709389/1000000)⟩, ⟨areaIndex (4,5,9),true,(290611/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[126, 138, 38, 159, 18, 14, 13],⟨areaIndex (2,8,9),true,(332863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[127, 139, 39, 160, 35, 26, 5],⟨areaIndex (3,7,8),true,(13561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 27, 153, 156, 10, 163, 19],⟨areaIndex (1,5,7),true,(208751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 28, 154, 157, 59, 18],⟨areaIndex (2,5,7),true,(19097/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 29, 155, 158, 88, 150],⟨areaIndex (3,5,7),false,(148421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 30, 156, 159, 15, 17, 16],⟨areaIndex (5,7,9),false,(74939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[90, 10, 2, 160, 22, 152],⟨areaIndex (3,4,7),true,(24031/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[91, 149, 44, 8, 160, 19],⟨areaIndex (3,8,9),true,(40089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 146, 45, 36, 185, 30, 182],⟨areaIndex (0,1,8),true,(18159/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[16, 147, 46, 37, 23, 20],⟨areaIndex (4,8,9),true,(107459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[20, 33, 157, 6, 18, 28],⟨areaIndex (1,2,7),true,(66603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[21, 34, 158, 7, 25, 22],⟨areaIndex (4,7,9),true,(148041/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(148041/1000000)⟩, ⟨areaIndex (1,2,7),true,(66603/500000)⟩, ⟨areaIndex (4,8,9),true,(107459/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(18159/100000)⟩, ⟨areaIndex (3,8,9),true,(40089/250000)⟩, ⟨areaIndex (3,4,7),true,(24031/125000)⟩,
   ⟨areaIndex (5,7,9),false,(74939/200000)⟩, ⟨areaIndex (3,5,7),false,(148421/250000)⟩, ⟨areaIndex (2,5,7),true,(19097/100000)⟩,
   ⟨areaIndex (1,5,7),true,(208751/500000)⟩, ⟨areaIndex (3,7,8),true,(13561/62500)⟩, ⟨areaIndex (2,8,9),true,(332863/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 14, 10, 154, 173, 9],⟨areaIndex (1,5,8),true,(99601/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[99, 149, 5, 155, 32, 21, 31],⟨areaIndex (1,2,8),true,(87173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[100, 150, 6, 156, 70, 27],⟨areaIndex (2,5,8),true,(220757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 151, 5, 153, 36, 56, 35],⟨areaIndex (0,2,8),true,(234649/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 18],⟨areaIndex (2,3,5),true,(742771/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 184, 176],⟨areaIndex (0,1,4),true,(36759/100000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 185, 46],⟨areaIndex (0,2,4),true,(227801/500000)⟩⟩, .regular ⟨.polynomial 64,[8, 53, 173],⟨areaIndex (1,2,3),true,(83269/200000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 177, 167],⟨areaIndex (1,2,9),true,(159603/500000)⟩⟩, .regular ⟨.polynomial 65,[180, 8, 159],⟨areaIndex (1,4,5),true,(192601/500000)⟩⟩,
   .regular ⟨.polynomial 42,[176, 173, 15],⟨areaIndex (2,3,4),true,(47281/125000)⟩⟩, .regular ⟨.polynomial 44,[51, 8, 161],⟨areaIndex (2,4,5),true,(44171/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(44171/100000)⟩, ⟨areaIndex (2,3,4),true,(47281/125000)⟩, ⟨areaIndex (1,4,5),true,(192601/500000)⟩,
   ⟨areaIndex (1,2,9),true,(159603/500000)⟩, ⟨areaIndex (1,2,3),true,(83269/200000)⟩, ⟨areaIndex (0,2,4),true,(227801/500000)⟩,
   ⟨areaIndex (0,1,4),true,(36759/100000)⟩, ⟨areaIndex (2,3,5),true,(742771/1000000)⟩, ⟨areaIndex (0,2,8),true,(234649/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(220757/1000000)⟩, ⟨areaIndex (1,2,8),true,(87173/250000)⟩, ⟨areaIndex (1,5,8),true,(99601/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[175, 171, 12],⟨areaIndex (2,4,9),true,(334041/1000000)⟩⟩, .regular ⟨.polynomial 46,[21, 172, 48],⟨areaIndex (2,5,9),true,(520017/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[168, 18, 162],⟨areaIndex (3,5,9),true,(86589/250000)⟩⟩, .regular ⟨.polynomial 66,[165, 17, 163],⟨areaIndex (4,5,9),true,(293459/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[36, 3, 7, 4, 38],⟨areaIndex (1,2,4),true,(96553/250000)⟩⟩, .regular ⟨.polynomial 3,[12, 180, 183, 5, 35],⟨areaIndex (2,5,7),true,(194607/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[204, 13, 199, 38, 157],⟨areaIndex (0,2,5),true,(90977/500000)⟩⟩, .regular ⟨.polynomial 52,[0, 4, 200, 5, 115],⟨areaIndex (0,5,9),true,(229443/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[40, 4, 10, 6, 39],⟨areaIndex (1,5,9),true,(31363/62500)⟩⟩, .regular ⟨.polynomial 7,[194, 169, 0, 175, 119],⟨areaIndex (1,5,8),true,(100011/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 170, 8, 176, 120],⟨areaIndex (2,5,8),true,(113909/500000)⟩⟩, .regular ⟨.polynomial 54,[32, 182, 192, 5, 29],⟨areaIndex (1,2,7),true,(75963/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(75963/500000)⟩, ⟨areaIndex (2,5,8),true,(113909/500000)⟩, ⟨areaIndex (1,5,8),true,(100011/500000)⟩,
   ⟨areaIndex (1,5,9),true,(31363/62500)⟩, ⟨areaIndex (0,5,9),true,(229443/1000000)⟩, ⟨areaIndex (0,2,5),true,(90977/500000)⟩,
   ⟨areaIndex (2,5,7),true,(194607/1000000)⟩, ⟨areaIndex (1,2,4),true,(96553/250000)⟩, ⟨areaIndex (4,5,9),true,(293459/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(86589/250000)⟩, ⟨areaIndex (2,5,9),true,(520017/1000000)⟩, ⟨areaIndex (2,4,9),true,(334041/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[37, 172, 35, 178, 41],⟨areaIndex (3,8,9),true,(4727/25000)⟩⟩, .regular ⟨.polynomial 10,[20, 194, 10, 1, 190, 34, 47],⟨areaIndex (1,3,7),true,(226287/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 191, 195, 21, 5, 192, 168],⟨areaIndex (5,7,9),true,(239143/1000000)⟩⟩, .regular ⟨.polynomial 12,[42, 192, 0, 16, 11, 193, 123],⟨areaIndex (4,7,9),true,(163719/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 5, 199, 9, 207, 48, 47],⟨areaIndex (0,1,8),true,(43573/200000)⟩⟩, .regular ⟨.polynomial 57,[12, 183, 200, 24, 27, 187, 168],⟨areaIndex (2,4,8),true,(34701/250000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 15, 41, 188, 17, 184, 126],⟨areaIndex (4,8,9),true,(60693/500000)⟩⟩, .regular ⟨.polynomial 15,[23, 181, 26, 202, 51, 187, 170],⟨areaIndex (2,4,8),true,(5851/40000)⟩⟩,
   .regular ⟨.polynomial 59,[25, 180, 0, 12, 211, 18, 53],⟨areaIndex (0,2,8),true,(49251/200000)⟩⟩, .regular ⟨.polynomial 60,[22, 6, 196, 18, 199, 17, 55],⟨areaIndex (3,4,7),true,(21139/100000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 203, 207, 193, 54, 186, 176],⟨areaIndex (5,7,9),true,(15717/62500)⟩⟩, .regular ⟨.polynomial 21,[6, 214, 206],⟨areaIndex (0,1,4),true,(80773/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(80773/200000)⟩, ⟨areaIndex (5,7,9),true,(15717/62500)⟩, ⟨areaIndex (3,4,7),true,(21139/100000)⟩,
   ⟨areaIndex (0,2,8),true,(49251/200000)⟩, ⟨areaIndex (2,4,8),true,(5851/40000)⟩, ⟨areaIndex (4,8,9),true,(60693/500000)⟩,
   ⟨areaIndex (2,4,8),true,(34701/250000)⟩, ⟨areaIndex (0,1,8),true,(43573/200000)⟩, ⟨areaIndex (4,7,9),true,(163719/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(239143/1000000)⟩, ⟨areaIndex (1,3,7),true,(226287/1000000)⟩, ⟨areaIndex (3,8,9),true,(4727/25000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[12, 10, 202],⟨areaIndex (1,2,3),true,(471213/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 206, 196],⟨areaIndex (1,2,9),true,(168963/500000)⟩⟩,
   .regular ⟨.polynomial 24,[209, 16, 188],⟨areaIndex (1,4,5),true,(193011/500000)⟩⟩, .regular ⟨.polynomial 25,[205, 202, 5],⟨areaIndex (2,3,4),true,(39739/100000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 17, 190],⟨areaIndex (2,4,5),true,(467093/1000000)⟩⟩, .regular ⟨.polynomial 27,[204, 200, 13],⟨areaIndex (2,4,9),true,(349719/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 201, 7],⟨areaIndex (2,5,9),true,(539079/1000000)⟩⟩, .regular ⟨.polynomial 29,[197, 18, 191],⟨areaIndex (3,5,9),true,(9377/25000)⟩⟩,
   .regular ⟨.polynomial 63,[194, 13, 192],⟨areaIndex (4,5,9),true,(153693/500000)⟩⟩, .regular ⟨.polynomial 31,[0],⟨areaIndex (2,5,9),false,(346307/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (3,4,5),false,(46683/200000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (1,2,5),true,(471213/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(471213/1000000)⟩, ⟨areaIndex (3,4,5),false,(46683/200000)⟩, ⟨areaIndex (2,5,9),false,(346307/500000)⟩,
   ⟨areaIndex (4,5,9),true,(153693/500000)⟩, ⟨areaIndex (3,5,9),true,(9377/25000)⟩, ⟨areaIndex (2,5,9),true,(539079/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(349719/1000000)⟩, ⟨areaIndex (2,4,5),true,(467093/1000000)⟩, ⟨areaIndex (2,3,4),true,(39739/100000)⟩,
   ⟨areaIndex (1,4,5),true,(193011/500000)⟩, ⟨areaIndex (1,2,9),true,(168963/500000)⟩, ⟨areaIndex (1,2,3),true,(471213/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(60261/100000)⟩⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (2,3,4),false,(532907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[195, 18, 229, 17, 232, 10],⟨areaIndex (3,4,8),true,(6011/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[193, 217, 25, 27, 222, 19, 0],⟨areaIndex (4,7,8),true,(112397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[192, 211, 221, 28, 225, 47, 8],⟨areaIndex (3,5,7),true,(60397/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[193, 212, 222, 29, 31, 30, 201],⟨areaIndex (5,7,8),true,(34151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[192, 204, 32, 225, 17, 14, 49],⟨areaIndex (2,3,8),true,(450411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[193, 205, 33, 226, 31, 218, 37],⟨areaIndex (2,7,8),true,(14163/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[194, 206, 34, 227, 30, 22, 3],⟨areaIndex (3,7,8),true,(247649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 23, 220, 223, 9, 230, 18],⟨areaIndex (1,5,7),true,(458363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 24, 221, 224, 53, 17],⟨areaIndex (2,5,7),true,(105569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 25, 222, 225, 155, 217],⟨areaIndex (3,5,7),false,(574201/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(574201/1000000)⟩, ⟨areaIndex (2,5,7),true,(105569/500000)⟩, ⟨areaIndex (1,5,7),true,(458363/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(247649/1000000)⟩, ⟨areaIndex (2,7,8),true,(14163/125000)⟩, ⟨areaIndex (2,3,8),true,(450411/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(34151/250000)⟩, ⟨areaIndex (3,5,7),true,(60397/125000)⟩, ⟨areaIndex (4,7,8),true,(112397/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6011/62500)⟩, ⟨areaIndex (2,3,4),false,(532907/1000000)⟩, ⟨areaIndex (2,4,5),false,(60261/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 26, 223, 226, 11, 13],⟨areaIndex (4,5,7),false,(54127/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 27, 224, 227, 15, 17, 16],⟨areaIndex (5,7,9),false,(82943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[158, 9, 3, 228, 22, 220],⟨areaIndex (3,4,7),true,(13827/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[159, 217, 40, 8, 228, 19],⟨areaIndex (3,8,9),true,(97899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[137, 7, 8, 230, 45, 245, 242],⟨areaIndex (0,5,7),true,(84783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[16, 215, 42, 33, 23, 20],⟨areaIndex (4,8,9),true,(25717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[20, 31, 225, 7, 18, 28],⟨areaIndex (1,2,7),true,(33257/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[21, 32, 226, 8, 25, 22],⟨areaIndex (4,7,9),true,(21031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[8, 14, 11, 222, 249, 3],⟨areaIndex (0,5,8),true,(46919/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[167, 217, 5, 223, 32, 21, 31],⟨areaIndex (1,2,8),true,(412597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[168, 218, 6, 224, 30, 21, 28],⟨areaIndex (2,4,8),false,(250393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[169, 219, 7, 225, 66, 28],⟨areaIndex (2,5,8),true,(231257/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(231257/1000000)⟩, ⟨areaIndex (2,4,8),false,(250393/1000000)⟩, ⟨areaIndex (1,2,8),true,(412597/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46919/500000)⟩, ⟨areaIndex (4,7,9),true,(21031/125000)⟩, ⟨areaIndex (1,2,7),true,(33257/200000)⟩,
   ⟨areaIndex (4,8,9),true,(25717/200000)⟩, ⟨areaIndex (0,5,7),true,(84783/500000)⟩, ⟨areaIndex (3,8,9),true,(97899/500000)⟩,
   ⟨areaIndex (3,4,7),true,(13827/62500)⟩, ⟨areaIndex (5,7,9),false,(82943/250000)⟩, ⟨areaIndex (4,5,7),false,(54127/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[11, 18, 20, 222, 33, 14],⟨areaIndex (1,5,8),true,(110111/500000)⟩⟩, .regular ⟨.polynomial 69,[253, 252, 22],⟨areaIndex (0,3,4),true,(4409/15625)⟩⟩,
   .regular ⟨.polynomial 70,[254, 5, 228],⟨areaIndex (0,3,5),true,(139919/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 244, 234],⟨areaIndex (1,2,9),true,(70457/200000)⟩⟩,
   .regular ⟨.polynomial 65,[247, 3, 226],⟨areaIndex (1,4,5),true,(203111/500000)⟩⟩, .regular ⟨.polynomial 42,[243, 240, 14],⟨areaIndex (2,3,4),true,(6363/15625)⟩⟩,
   .regular ⟨.polynomial 71,[244, 19, 25],⟨areaIndex (2,3,5),true,(393657/500000)⟩⟩, .regular ⟨.polynomial 43,[245, 23, 22],⟨areaIndex (2,3,8),true,(453953/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 8, 230],⟨areaIndex (2,4,5),true,(117633/250000)⟩⟩, .regular ⟨.polynomial 45,[244, 240, 13],⟨areaIndex (2,4,9),true,(44281/125000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 241, 47],⟨areaIndex (2,5,9),true,(55561/100000)⟩⟩, .regular ⟨.polynomial 48,[237, 19, 231],⟨areaIndex (3,5,9),true,(190899/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(190899/500000)⟩, ⟨areaIndex (2,5,9),true,(55561/100000)⟩, ⟨areaIndex (2,4,9),true,(44281/125000)⟩,
   ⟨areaIndex (2,4,5),true,(117633/250000)⟩, ⟨areaIndex (2,3,8),true,(453953/1000000)⟩, ⟨areaIndex (2,3,5),true,(393657/500000)⟩,
   ⟨areaIndex (2,3,4),true,(6363/15625)⟩, ⟨areaIndex (1,4,5),true,(203111/500000)⟩, ⟨areaIndex (1,2,9),true,(70457/200000)⟩,
   ⟨areaIndex (0,3,5),true,(139919/500000)⟩, ⟨areaIndex (0,3,4),true,(4409/15625)⟩, ⟨areaIndex (1,5,8),true,(110111/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 66,[234, 18, 232],⟨areaIndex (4,5,9),true,(62917/200000)⟩⟩, .regular ⟨.polynomial 50,[227, 39, 37, 250, 6],⟨areaIndex (1,2,9),false,(512957/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 4, 10, 5, 40],⟨areaIndex (1,2,4),true,(30021/62500)⟩⟩, .regular ⟨.polynomial 3,[8, 250, 253, 6, 37],⟨areaIndex (2,5,7),true,(27439/125000)⟩⟩,
   .regular ⟨.polynomial 72,[52, 10, 14, 1, 233],⟨areaIndex (1,3,4),true,(371021/1000000)⟩⟩, .regular ⟨.polynomial 5,[275, 10, 14, 41, 228],⟨areaIndex (0,2,5),true,(207143/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[42, 5, 13, 7, 41],⟨areaIndex (1,5,9),true,(620529/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 239, 8, 245, 189],⟨areaIndex (2,5,8),true,(9691/40000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 251, 261, 4, 30],⟨areaIndex (1,2,7),true,(190017/1000000)⟩⟩, .regular ⟨.polynomial 73,[273, 61, 272, 13, 185],⟨areaIndex (3,4,8),true,(99499/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 244, 265, 2, 23],⟨areaIndex (1,5,8),true,(24323/100000)⟩⟩, .regular ⟨.polynomial 10,[16, 264, 11, 2, 260, 37, 49],⟨areaIndex (1,3,7),true,(272007/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(272007/1000000)⟩, ⟨areaIndex (1,5,8),true,(24323/100000)⟩, ⟨areaIndex (3,4,8),true,(99499/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(190017/1000000)⟩, ⟨areaIndex (2,5,8),true,(9691/40000)⟩, ⟨areaIndex (1,5,9),true,(620529/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(207143/1000000)⟩, ⟨areaIndex (1,3,4),true,(371021/1000000)⟩, ⟨areaIndex (2,5,7),true,(27439/125000)⟩,
   ⟨areaIndex (1,2,4),true,(30021/62500)⟩, ⟨areaIndex (1,2,9),false,(512957/1000000)⟩, ⟨areaIndex (4,5,9),true,(62917/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[38, 261, 265, 17, 5, 262, 238],⟨areaIndex (5,7,9),true,(268513/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 262, 266, 18, 6, 263, 35],⟨areaIndex (1,2,3),true,(523121/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[62, 6, 269, 8, 277, 50, 49],⟨areaIndex (0,1,8),true,(13353/50000)⟩⟩, .regular ⟨.polynomial 15,[1, 249, 20, 270, 51, 5, 238],⟨areaIndex (2,4,8),true,(170451/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[22, 3, 263, 16, 266, 15, 54],⟨areaIndex (3,4,7),true,(125691/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 5, 267],⟨areaIndex (1,2,3),true,(34689/62500)⟩⟩,
   .regular ⟨.polynomial 25,[268, 265, 1],⟨areaIndex (2,3,4),true,(218691/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 11, 253],⟨areaIndex (2,4,5),true,(252863/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15],⟨areaIndex (0,1,4),false,(628979/1000000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (1,2,5),true,(34689/62500)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (2,4,5),false,(281309/500000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(247137/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(247137/500000)⟩, ⟨areaIndex (2,4,5),false,(281309/500000)⟩, ⟨areaIndex (1,2,5),true,(34689/62500)⟩,
   ⟨areaIndex (0,1,4),false,(628979/1000000)⟩, ⟨areaIndex (2,4,5),true,(252863/500000)⟩, ⟨areaIndex (2,3,4),true,(218691/500000)⟩,
   ⟨areaIndex (1,2,3),true,(34689/62500)⟩, ⟨areaIndex (3,4,7),true,(125691/500000)⟩, ⟨areaIndex (2,4,8),true,(170451/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(13353/50000)⟩, ⟨areaIndex (1,2,3),true,(523121/1000000)⟩, ⟨areaIndex (5,7,9),true,(268513/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[3, 279, 287, 9, 18, 2, 1],⟨areaIndex (2,5,8),false,(5671/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[23, 268, 278, 16, 14, 17, 257],⟨areaIndex (5,7,8),true,(1473/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[2, 9, 273, 276, 1, 264, 260],⟨areaIndex (5,7,8),false,(141851/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(141851/1000000)⟩, ⟨areaIndex (5,7,8),true,(1473/10000)⟩, ⟨areaIndex (2,5,8),false,(5671/20000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (5,7,8)) (low := (1473/10000))
    (high := (141851/1000000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppppmStage0
