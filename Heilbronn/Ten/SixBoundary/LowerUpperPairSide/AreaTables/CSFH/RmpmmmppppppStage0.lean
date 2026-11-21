module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppppStage0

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
   Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(215994723913/250000000000)⟩, ⟨areaIndex (2,4,9),false,(323334808799/500000000000)⟩, ⟨areaIndex (2,4,5),false,(4802694121/6250000000)⟩,
   ⟨areaIndex (2,3,5),false,(477101819/500000000)⟩, ⟨areaIndex (2,3,4),false,(681883237/1000000000)⟩, ⟨areaIndex (1,5,9),false,(485228061773/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(183823/250000)⟩, ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩, ⟨areaIndex (1,2,9),false,(257896215071/500000000000)⟩,
   ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,5,9),false,(173901/200000)⟩, ⟨areaIndex (0,3,4),false,(145292946231/200000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(10107434369/12500000000)⟩, ⟨areaIndex (0,1,4),false,(64242127/100000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(300243/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩,
   ⟨areaIndex (1,3,4),true,(29566491/100000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(36509794411/100000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (215994723913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (323334808799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (485228061773/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (64242127/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36509794411/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 5 1 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 1 3 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 4 1 2 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 8 1 2 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (5,7,9) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 8 1 2 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 3 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 2 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 7 0 1 4 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,1,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,5,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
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
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .fan (0,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 7 0 1 3 4

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 8 0 1 2 3

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hbox hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 29, 27],⟨areaIndex (5,7,9),false,(677979/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 29, 53, 44, 13],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 29, 32, 30, 3],⟨areaIndex (2,5,7),true,(28597/200000)⟩⟩, .regular ⟨.polynomial 3,[37, 27, 35, 29, 7],⟨areaIndex (3,5,9),true,(13417/125000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 32, 50, 2, 9],⟨areaIndex (0,2,5),true,(12999/125000)⟩⟩, .regular ⟨.polynomial 5,[36, 1, 33, 31, 8],⟨areaIndex (4,5,9),true,(101413/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 21, 34, 23, 5],⟨areaIndex (2,5,8),true,(114811/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 1, 35, 31, 8],⟨areaIndex (3,5,9),true,(114391/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 1, 33, 6, 46, 42, 10],⟨areaIndex (1,3,8),true,(143947/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 7, 45, 43, 49, 6, 9],⟨areaIndex (1,3,7),true,(104129/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 34, 37, 52, 46, 45, 18],⟨areaIndex (3,4,7),true,(120383/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 29, 39, 49, 54, 30, 16],⟨areaIndex (2,4,8),true,(52869/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(52869/500000)⟩, ⟨areaIndex (3,4,7),true,(120383/1000000)⟩, ⟨areaIndex (1,3,7),true,(104129/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(143947/1000000)⟩, ⟨areaIndex (3,5,9),true,(114391/1000000)⟩, ⟨areaIndex (2,5,8),true,(114811/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(101413/1000000)⟩, ⟨areaIndex (0,2,5),true,(12999/125000)⟩, ⟨areaIndex (3,5,9),true,(13417/125000)⟩,
   ⟨areaIndex (2,5,7),true,(28597/200000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩, ⟨areaIndex (5,7,9),false,(677979/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 28, 38, 39, 43, 34, 15],⟨areaIndex (4,7,9),true,(119903/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 3, 46],⟨areaIndex (1,2,3),true,(290129/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 44, 3],⟨areaIndex (2,3,4),true,(306383/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 8, 34],⟨areaIndex (2,4,5),true,(313549/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 43, 3],⟨areaIndex (2,4,9),true,(305903/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 17, 44],⟨areaIndex (5,7,9),false,(313997/500000)⟩⟩,
   .regular ⟨.polynomial 18,[46],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [39, 1] ⟨areaIndex (4,5,9),true,(6733/62500)⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (1,2,5),true,(290129/1000000)⟩⟩, .regular ⟨.polynomial 21,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (2,4,5),false,(693617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[37, 61, 71, 77, 76, 9, 8],⟨areaIndex (2,3,8),true,(151667/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(151667/500000)⟩, ⟨areaIndex (2,4,5),false,(693617/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(290129/1000000)⟩, ⟨areaIndex (4,5,9),true,(6733/62500)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (5,7,9),false,(313997/500000)⟩, ⟨areaIndex (2,4,9),true,(305903/1000000)⟩, ⟨areaIndex (2,4,5),true,(313549/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(306383/1000000)⟩, ⟨areaIndex (1,2,3),true,(290129/1000000)⟩, ⟨areaIndex (4,7,9),true,(119903/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[34, 39, 69, 71, 75, 50, 48],⟨areaIndex (3,4,8),true,(56447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[34, 58, 15, 69, 63, 13, 0],⟨areaIndex (4,7,8),true,(48957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,5, true⟩,[34, 53, 62, 70, 81, 21, 72],⟨areaIndex (0,5,7),true,(64259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[35, 54, 63, 71, 69, 12, 51],⟨areaIndex (3,4,7),true,(33603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[36, 55, 64, 72, 19, 4, 49],⟨areaIndex (3,7,8),true,(14011/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[36, 52, 66, 20, 65, 51, 45],⟨areaIndex (7,8,9),true,(120043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[36, 49, 67, 68, 16, 15, 64],⟨areaIndex (2,3,8),true,(171633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 50, 68, 69, 75, 61, 28],⟨areaIndex (2,7,8),true,(49661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[38, 51, 69, 70, 75, 15, 60],⟨areaIndex (2,8,9),true,(83723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[37, 5, 63, 66, 91, 90, 89],⟨areaIndex (0,1,7),true,(130431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[38, 6, 64, 67, 13, 75, 73],⟨areaIndex (1,5,7),true,(5101/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[39, 7, 65, 68, 13, 61],⟨areaIndex (3,5,7),false,(646911/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(646911/1000000)⟩, ⟨areaIndex (1,5,7),true,(5101/15625)⟩, ⟨areaIndex (0,1,7),true,(130431/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(83723/250000)⟩, ⟨areaIndex (2,7,8),true,(49661/500000)⟩, ⟨areaIndex (2,3,8),true,(171633/500000)⟩,
   ⟨areaIndex (7,8,9),true,(120043/1000000)⟩, ⟨areaIndex (3,7,8),true,(14011/100000)⟩, ⟨areaIndex (3,4,7),true,(33603/200000)⟩,
   ⟨areaIndex (0,5,7),true,(64259/500000)⟩, ⟨areaIndex (4,7,8),true,(48957/500000)⟩, ⟨areaIndex (3,4,8),true,(56447/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[40, 8, 66, 69, 36, 28, 16],⟨areaIndex (5,7,9),false,(299007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[38, 24, 64, 67, 21, 65],⟨areaIndex (2,5,7),true,(144899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[39, 25, 65, 68, 15, 19],⟨areaIndex (4,5,7),false,(538121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[39, 54, 6, 32, 24, 65, 63],⟨areaIndex (3,4,8),true,(1812/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 57, 11, 63, 81, 5],⟨areaIndex (1,5,8),true,(134181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 58, 15, 60, 97, 96, 7],⟨areaIndex (0,1,8),true,(65807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 59, 16, 61, 66, 34, 64],⟨areaIndex (3,8,9),true,(24223/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 13, 58, 60, 5, 71],⟨areaIndex (2,5,8),true,(130461/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 61],⟨areaIndex (2,3,5),true,(174793/250000)⟩⟩, .regular ⟨.polynomial 24,[13, 62],⟨areaIndex (2,5,9),true,(174793/250000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 94, 84],⟨areaIndex (0,1,4),true,(158807/500000)⟩⟩, .regular ⟨.polynomial 26,[85, 6, 66],⟨areaIndex (1,4,5),true,(320181/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(320181/1000000)⟩, ⟨areaIndex (0,1,4),true,(158807/500000)⟩, ⟨areaIndex (2,5,9),true,(174793/250000)⟩,
   ⟨areaIndex (2,3,5),true,(174793/250000)⟩, ⟨areaIndex (2,5,8),true,(130461/1000000)⟩, ⟨areaIndex (3,8,9),true,(24223/250000)⟩,
   ⟨areaIndex (0,1,8),true,(65807/500000)⟩, ⟨areaIndex (1,5,8),true,(134181/1000000)⟩, ⟨areaIndex (3,4,8),true,(1812/15625)⟩,
   ⟨areaIndex (4,5,7),false,(538121/1000000)⟩, ⟨areaIndex (2,5,7),true,(144899/1000000)⟩, ⟨areaIndex (5,7,9),false,(299007/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[81, 78, 20],⟨areaIndex (2,3,4),true,(70803/200000)⟩⟩, .regular ⟨.polynomial 28,[37, 5, 68],⟨areaIndex (2,4,5),true,(329199/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[69, 24, 67],⟨areaIndex (4,5,7),true,(141957/500000)⟩⟩, .regular ⟨.polynomial 30,[68, 66, 21],⟨areaIndex (5,7,9),true,(306043/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 79, 82, 6, 53],⟨areaIndex (2,5,7),true,(147893/1000000)⟩⟩, .regular ⟨.polynomial 31,[94, 75, 43, 45, 17],⟨areaIndex (1,3,9),true,(52831/500000)⟩⟩,
   .regular ⟨.polynomial 4,[109, 8, 100, 33, 59],⟨areaIndex (0,2,5),true,(37603/250000)⟩⟩, .regular ⟨.polynomial 5,[5, 47, 9, 81, 33],⟨areaIndex (4,5,9),true,(14151/125000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 71, 10, 73, 19],⟨areaIndex (2,5,8),true,(131731/1000000)⟩⟩, .regular ⟨.polynomial 7,[89, 1, 11, 81, 58],⟨areaIndex (3,5,9),true,(116831/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[37, 103, 12, 16, 101, 105, 63],⟨areaIndex (0,2,8),true,(74681/500000)⟩⟩, .regular ⟨.polynomial 33,[109, 13, 16, 4, 108, 2, 37],⟨areaIndex (0,8,9),true,(20253/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(20253/200000)⟩, ⟨areaIndex (0,2,8),true,(74681/500000)⟩, ⟨areaIndex (3,5,9),true,(116831/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(131731/1000000)⟩, ⟨areaIndex (4,5,9),true,(14151/125000)⟩, ⟨areaIndex (0,2,5),true,(37603/250000)⟩,
   ⟨areaIndex (1,3,9),true,(52831/500000)⟩, ⟨areaIndex (2,5,7),true,(147893/1000000)⟩, ⟨areaIndex (5,7,9),true,(306043/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(141957/500000)⟩, ⟨areaIndex (2,4,5),true,(329199/1000000)⟩, ⟨areaIndex (2,3,4),true,(70803/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[102, 3, 20, 39, 98, 15, 37],⟨areaIndex (1,3,8),true,(49601/250000)⟩⟩, .regular ⟨.polynomial 9,[83, 40, 97, 16, 7, 8, 61],⟨areaIndex (1,3,7),true,(3893/31250)⟩⟩,
   .regular ⟨.polynomial 34,[48, 81, 17, 100, 41, 22, 69],⟨areaIndex (2,4,8),true,(126913/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 0, 17, 23, 95, 82, 41],⟨areaIndex (4,8,9),true,(57639/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 81, 102, 37, 112, 29, 25],⟨areaIndex (0,1,8),true,(66761/500000)⟩⟩, .regular ⟨.polynomial 12,[16, 13, 91, 92, 15, 87, 43],⟨areaIndex (4,7,9),true,(162743/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 114, 104],⟨areaIndex (0,1,4),true,(159761/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 115, 4],⟨areaIndex (0,2,4),true,(14771/40000)⟩⟩,
   .regular ⟨.polynomial 39,[115, 8, 83],⟨areaIndex (0,5,9),true,(57453/200000)⟩⟩, .regular ⟨.polynomial 13,[113, 7, 102],⟨areaIndex (1,2,3),true,(19411/62500)⟩⟩,
   .regular ⟨.polynomial 15,[7, 13, 89],⟨areaIndex (2,4,5),true,(87911/250000)⟩⟩, .regular ⟨.polynomial 16,[101, 98, 5],⟨areaIndex (2,4,9),true,(348743/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(348743/1000000)⟩, ⟨areaIndex (2,4,5),true,(87911/250000)⟩, ⟨areaIndex (1,2,3),true,(19411/62500)⟩,
   ⟨areaIndex (0,5,9),true,(57453/200000)⟩, ⟨areaIndex (0,2,4),true,(14771/40000)⟩, ⟨areaIndex (0,1,4),true,(159761/500000)⟩,
   ⟨areaIndex (4,7,9),true,(162743/1000000)⟩, ⟨areaIndex (0,1,8),true,(66761/500000)⟩, ⟨areaIndex (4,8,9),true,(57639/500000)⟩,
   ⟨areaIndex (2,4,8),true,(126913/1000000)⟩, ⟨areaIndex (1,3,7),true,(3893/31250)⟩, ⟨areaIndex (1,3,8),true,(49601/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[5],⟨areaIndex (1,3,4),false,(340239/500000)⟩⟩, .regular ⟨.polynomial 18,[27],⟨areaIndex (4,5,9),false,(75207/250000)⟩⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [23, 37] ⟨areaIndex (4,5,9),true,(58973/500000)⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(19411/62500)⟩⟩,
   .regular ⟨.polynomial 22,[27],⟨areaIndex (2,4,5),false,(129197/200000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (2,3,4),false,(162089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,5, true⟩,[86, 105, 114, 122, 133, 23, 9],⟨areaIndex (0,5,7),true,(69189/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[87, 106, 115, 123, 121, 30, 103],⟨areaIndex (3,4,7),true,(176603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[88, 107, 116, 124, 19, 49, 37],⟨areaIndex (3,7,8),true,(159617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[89, 108, 117, 125, 119, 18, 17],⟨areaIndex (4,7,8),true,(103131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[89, 105, 41, 21, 118, 104, 30],⟨areaIndex (7,8,9),true,(135693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[89, 102, 42, 121, 13, 34, 38],⟨areaIndex (2,3,8),true,(91913/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(91913/250000)⟩, ⟨areaIndex (7,8,9),true,(135693/1000000)⟩, ⟨areaIndex (4,7,8),true,(103131/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(159617/1000000)⟩, ⟨areaIndex (3,4,7),true,(176603/1000000)⟩, ⟨areaIndex (0,5,7),true,(69189/500000)⟩,
   ⟨areaIndex (2,3,4),false,(162089/250000)⟩, ⟨areaIndex (2,4,5),false,(129197/200000)⟩, ⟨areaIndex (1,2,5),true,(19411/62500)⟩,
   ⟨areaIndex (4,5,9),true,(58973/500000)⟩, ⟨areaIndex (4,5,9),false,(75207/250000)⟩, ⟨areaIndex (1,3,4),false,(340239/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[90, 103, 43, 122, 128, 114, 31],⟨areaIndex (2,7,8),true,(49971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[91, 104, 44, 123, 128, 13, 39],⟨areaIndex (2,8,9),true,(34487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 6, 116, 119, 144, 143, 19],⟨areaIndex (0,1,7),true,(138179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 7, 117, 120, 140, 19],⟨areaIndex (0,2,7),true,(52669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 8, 118, 121, 12, 129, 40],⟨areaIndex (1,5,7),true,(354459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 9, 119, 122, 67, 115],⟨areaIndex (3,5,7),false,(633461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 10, 120, 123, 90, 32, 15],⟨areaIndex (5,7,9),false,(116489/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[92, 25, 118, 121, 20, 45],⟨areaIndex (2,5,7),true,(151121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[93, 26, 119, 122, 15, 18],⟨areaIndex (4,5,7),false,(251723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[93, 41, 120, 1, 44, 119, 117],⟨areaIndex (3,4,7),true,(92729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[94, 109, 8, 37, 45, 120, 118],⟨areaIndex (3,4,8),true,(15137/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[95, 110, 9, 38, 50, 37],⟨areaIndex (3,5,8),true,(93073/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(93073/1000000)⟩, ⟨areaIndex (3,4,8),true,(15137/125000)⟩, ⟨areaIndex (3,4,7),true,(92729/500000)⟩,
   ⟨areaIndex (4,5,7),false,(251723/500000)⟩, ⟨areaIndex (2,5,7),true,(151121/1000000)⟩, ⟨areaIndex (5,7,9),false,(116489/200000)⟩,
   ⟨areaIndex (3,5,7),false,(633461/1000000)⟩, ⟨areaIndex (1,5,7),true,(354459/1000000)⟩, ⟨areaIndex (0,2,7),true,(52669/500000)⟩,
   ⟨areaIndex (0,1,7),true,(138179/1000000)⟩, ⟨areaIndex (2,8,9),true,(34487/100000)⟩, ⟨areaIndex (2,7,8),true,(49971/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 113, 15, 0, 137, 7],⟨areaIndex (1,5,8),true,(141181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 114, 15, 116, 30, 152, 10],⟨areaIndex (0,1,8),true,(14319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 115, 16, 117, 30, 43, 10],⟨areaIndex (0,2,8),true,(163327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 116, 17, 118, 123, 41, 121],⟨areaIndex (3,8,9),true,(97881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[9, 17, 115, 117, 23, 130, 28],⟨areaIndex (2,4,8),false,(369161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[10, 18, 116, 118, 9, 55],⟨areaIndex (2,5,8),true,(135767/1000000)⟩⟩,
   .support 41 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [35, 113] ⟨areaIndex (0,1,3),true,(194023/1000000)⟩, .regular ⟨.polynomial 23,[18, 120],⟨areaIndex (2,3,5),true,(43737/62500)⟩⟩,
   .regular ⟨.polynomial 24,[19, 121],⟨areaIndex (2,5,9),true,(43737/62500)⟩⟩, .regular ⟨.polynomial 25,[7, 153, 143],⟨areaIndex (0,1,4),true,(32919/100000)⟩⟩,
   .regular ⟨.polynomial 42,[156, 154, 11],⟨areaIndex (0,3,4),true,(38387/125000)⟩⟩, .regular ⟨.polynomial 26,[145, 10, 126],⟨areaIndex (1,4,5),true,(327181/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(327181/1000000)⟩, ⟨areaIndex (0,3,4),true,(38387/125000)⟩, ⟨areaIndex (0,1,4),true,(32919/100000)⟩,
   ⟨areaIndex (2,5,9),true,(43737/62500)⟩, ⟨areaIndex (2,3,5),true,(43737/62500)⟩, ⟨areaIndex (0,1,3),true,(194023/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(135767/1000000)⟩, ⟨areaIndex (2,4,8),false,(369161/1000000)⟩, ⟨areaIndex (3,8,9),true,(97881/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(163327/1000000)⟩, ⟨areaIndex (0,1,8),true,(14319/100000)⟩, ⟨areaIndex (1,5,8),true,(141181/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[141, 138, 14],⟨areaIndex (2,3,4),true,(185729/500000)⟩⟩, .regular ⟨.polynomial 28,[46, 7, 128],⟨areaIndex (2,4,5),true,(2223/6250)⟩⟩,
   .regular ⟨.polynomial 29,[129, 28, 127],⟨areaIndex (4,5,7),true,(289131/1000000)⟩⟩, .regular ⟨.polynomial 30,[128, 126, 28],⟨areaIndex (5,7,9),true,(321693/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 139, 142, 7, 113],⟨areaIndex (2,5,7),true,(151791/1000000)⟩⟩, .regular ⟨.polynomial 43,[166, 137, 6, 145, 35],⟨areaIndex (0,3,9),true,(96419/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[155, 136, 52, 56, 24],⟨areaIndex (1,3,9),true,(112077/1000000)⟩⟩, .regular ⟨.polynomial 4,[170, 10, 46, 39, 120],⟨areaIndex (0,2,5),true,(31799/200000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 131, 14, 58, 116],⟨areaIndex (3,5,8),true,(18737/200000)⟩⟩, .regular ⟨.polynomial 6,[4, 132, 12, 134, 26],⟨areaIndex (2,5,8),true,(135973/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[150, 43, 13, 142, 119],⟨areaIndex (3,5,9),true,(117601/1000000)⟩⟩, .regular ⟨.polynomial 33,[169, 14, 19, 3, 5, 1, 97],⟨areaIndex (0,8,9),true,(51683/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(51683/500000)⟩, ⟨areaIndex (3,5,9),true,(117601/1000000)⟩, ⟨areaIndex (2,5,8),true,(135973/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(18737/200000)⟩, ⟨areaIndex (0,2,5),true,(31799/200000)⟩, ⟨areaIndex (1,3,9),true,(112077/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(96419/1000000)⟩, ⟨areaIndex (2,5,7),true,(151791/1000000)⟩, ⟨areaIndex (5,7,9),true,(321693/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(289131/1000000)⟩, ⟨areaIndex (2,4,5),true,(2223/6250)⟩, ⟨areaIndex (2,3,4),true,(185729/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[162, 2, 25, 44, 158, 16, 43],⟨areaIndex (1,3,8),true,(221201/1000000)⟩⟩, .regular ⟨.polynomial 9,[143, 45, 157, 17, 6, 8, 121],⟨areaIndex (1,3,7),true,(2007/15625)⟩⟩,
   .regular ⟨.polynomial 45,[19, 152, 15, 166, 16, 155, 49],⟨areaIndex (0,2,7),true,(113477/1000000)⟩⟩, .regular ⟨.polynomial 46,[181, 28, 53, 171, 176, 161, 22],⟨areaIndex (0,1,3),true,(50181/250000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 143, 20, 162, 48, 29, 131],⟨areaIndex (2,4,8),true,(26579/200000)⟩⟩, .regular ⟨.polynomial 35,[6, 0, 20, 30, 157, 144, 103],⟨areaIndex (4,8,9),true,(60099/500000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 143, 164, 47, 174, 37, 33],⟨areaIndex (0,1,8),true,(3037/20000)⟩⟩, .regular ⟨.polynomial 12,[18, 15, 153, 154, 17, 149, 105],⟨areaIndex (4,7,9),true,(177753/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 176, 166],⟨areaIndex (0,1,4),true,(6757/20000)⟩⟩, .regular ⟨.polynomial 38,[30, 177, 4],⟨areaIndex (0,2,4),true,(194611/500000)⟩⟩,
   .regular ⟨.polynomial 39,[177, 10, 145],⟨areaIndex (0,5,9),true,(144683/500000)⟩⟩, .regular ⟨.polynomial 13,[175, 9, 164],⟨areaIndex (1,2,3),true,(19653/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(19653/62500)⟩, ⟨areaIndex (0,5,9),true,(144683/500000)⟩, ⟨areaIndex (0,2,4),true,(194611/500000)⟩,
   ⟨areaIndex (0,1,4),true,(6757/20000)⟩, ⟨areaIndex (4,7,9),true,(177753/1000000)⟩, ⟨areaIndex (0,1,8),true,(3037/20000)⟩,
   ⟨areaIndex (4,8,9),true,(60099/500000)⟩, ⟨areaIndex (2,4,8),true,(26579/200000)⟩, ⟨areaIndex (0,1,3),true,(50181/250000)⟩,
   ⟨areaIndex (0,2,7),true,(113477/1000000)⟩, ⟨areaIndex (1,3,7),true,(2007/15625)⟩, ⟨areaIndex (1,3,8),true,(221201/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[7, 14, 151],⟨areaIndex (2,4,5),true,(90467/250000)⟩⟩, .regular ⟨.polynomial 16,[163, 160, 5],⟨areaIndex (2,4,9),true,(363753/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (1,3,4),false,(13243/20000)⟩⟩, .regular ⟨.polynomial 47,[2],⟨areaIndex (2,4,9),false,(159533/250000)⟩⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [25, 45] ⟨areaIndex (4,5,9),true,(62257/500000)⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(19653/62500)⟩⟩,
   .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(18763/62500)⟩⟩, .regular ⟨.polynomial 22,[30],⟨areaIndex (2,4,5),false,(314271/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(159533/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[154, 16, 189, 42, 153, 5],⟨areaIndex (2,8,9),false,(37681/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[150, 169, 178, 186, 18, 195, 28],⟨areaIndex (0,3,7),true,(163669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[151, 170, 179, 187, 22, 59, 43],⟨areaIndex (3,7,8),true,(168757/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(168757/1000000)⟩, ⟨areaIndex (0,3,7),true,(163669/1000000)⟩, ⟨areaIndex (2,8,9),false,(37681/62500)⟩,
   ⟨areaIndex (2,3,4),false,(159533/250000)⟩, ⟨areaIndex (2,4,5),false,(314271/500000)⟩, ⟨areaIndex (3,4,5),false,(18763/62500)⟩,
   ⟨areaIndex (1,2,5),true,(19653/62500)⟩, ⟨areaIndex (4,5,9),true,(62257/500000)⟩, ⟨areaIndex (2,4,9),false,(159533/250000)⟩,
   ⟨areaIndex (1,3,4),false,(13243/20000)⟩, ⟨areaIndex (2,4,9),true,(363753/1000000)⟩, ⟨areaIndex (2,4,5),true,(90467/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[152, 171, 180, 188, 182, 19, 18],⟨areaIndex (4,7,8),true,(105097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[152, 28, 48, 24, 181, 167, 33],⟨areaIndex (7,8,9),true,(28819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[152, 165, 49, 184, 14, 37, 42],⟨areaIndex (2,3,8),true,(93533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[153, 166, 50, 185, 191, 177, 34],⟨areaIndex (2,7,8),true,(20087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[154, 167, 51, 186, 191, 14, 43],⟨areaIndex (2,8,9),true,(69699/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[155, 168, 52, 187, 34, 173, 30],⟨areaIndex (3,8,9),true,(24631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 56, 180, 183, 12, 191, 42],⟨areaIndex (1,5,7),true,(179463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 57, 181, 184, 47, 18],⟨areaIndex (2,5,7),true,(38681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 58, 182, 185, 130, 178],⟨areaIndex (3,5,7),false,(314539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 59, 183, 186, 13, 14],⟨areaIndex (4,5,7),false,(489089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 60, 184, 187, 154, 35, 17],⟨areaIndex (5,7,9),false,(115373/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[155, 43, 182, 3, 46, 181, 179],⟨areaIndex (3,4,7),true,(4917/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4917/25000)⟩, ⟨areaIndex (5,7,9),false,(115373/200000)⟩, ⟨areaIndex (4,5,7),false,(489089/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(314539/500000)⟩, ⟨areaIndex (2,5,7),true,(38681/250000)⟩, ⟨areaIndex (1,5,7),true,(179463/500000)⟩,
   ⟨areaIndex (3,8,9),true,(24631/250000)⟩, ⟨areaIndex (2,8,9),true,(69699/200000)⟩, ⟨areaIndex (2,7,8),true,(20087/200000)⟩,
   ⟨areaIndex (2,3,8),true,(93533/250000)⟩, ⟨areaIndex (7,8,9),true,(28819/200000)⟩, ⟨areaIndex (4,7,8),true,(105097/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[156, 171, 7, 38, 47, 182, 180],⟨areaIndex (3,4,8),true,(122973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[157, 172, 8, 39, 53, 38],⟨areaIndex (3,5,8),true,(46917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[16, 12, 185, 10, 42, 205, 27],⟨areaIndex (0,5,7),true,(28297/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 176, 15, 1, 200, 8],⟨areaIndex (1,5,8),true,(7163/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 177, 15, 179, 30, 44, 37],⟨areaIndex (0,2,8),true,(17569/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 15, 176, 178, 21, 191, 27],⟨areaIndex (2,4,8),false,(88061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 16, 177, 179, 10, 57],⟨areaIndex (2,5,8),true,(137761/1000000)⟩⟩, .support 41 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [34, 174] ⟨areaIndex (0,1,3),true,(205153/1000000)⟩,
   .regular ⟨.polynomial 23,[16, 181],⟨areaIndex (2,3,5),true,(140057/200000)⟩⟩, .regular ⟨.polynomial 24,[17, 182],⟨areaIndex (2,5,9),true,(140057/200000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 23, 199],⟨areaIndex (0,2,3),true,(185073/500000)⟩⟩, .regular ⟨.polynomial 42,[217, 215, 10],⟨areaIndex (0,3,4),true,(308973/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(308973/1000000)⟩, ⟨areaIndex (0,2,3),true,(185073/500000)⟩, ⟨areaIndex (2,5,9),true,(140057/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140057/200000)⟩, ⟨areaIndex (0,1,3),true,(205153/1000000)⟩, ⟨areaIndex (2,5,8),true,(137761/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(88061/250000)⟩, ⟨areaIndex (0,2,8),true,(17569/100000)⟩, ⟨areaIndex (1,5,8),true,(7163/50000)⟩,
   ⟨areaIndex (0,5,7),true,(28297/200000)⟩, ⟨areaIndex (3,5,8),true,(46917/500000)⟩, ⟨areaIndex (3,4,8),true,(122973/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[206, 8, 187],⟨areaIndex (1,4,5),true,(16463/50000)⟩⟩, .regular ⟨.polynomial 27,[202, 199, 13],⟨areaIndex (2,3,4),true,(9567/25000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 7, 189],⟨areaIndex (2,4,5),true,(45457/125000)⟩⟩, .regular ⟨.polynomial 29,[190, 26, 188],⟨areaIndex (4,5,7),true,(291097/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[189, 187, 26],⟨areaIndex (5,7,9),true,(66019/200000)⟩⟩, .regular ⟨.polynomial 49,[8, 203, 206, 2, 32],⟨areaIndex (2,5,7),true,(9691/62500)⟩⟩,
   .regular ⟨.polynomial 43,[7, 198, 6, 206, 33],⟨areaIndex (0,3,9),true,(98973/1000000)⟩⟩, .regular ⟨.polynomial 31,[216, 197, 53, 56, 22],⟨areaIndex (1,3,9),true,(22747/200000)⟩⟩,
   .regular ⟨.polynomial 4,[231, 10, 45, 38, 181],⟨areaIndex (0,2,5),true,(160869/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 192, 14, 58, 177],⟨areaIndex (3,5,8),true,(94131/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 193, 12, 195, 23],⟨areaIndex (2,5,8),true,(68947/500000)⟩⟩, .regular ⟨.polynomial 7,[211, 42, 13, 203, 43],⟨areaIndex (3,5,9),true,(30051/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(30051/250000)⟩, ⟨areaIndex (2,5,8),true,(68947/500000)⟩, ⟨areaIndex (3,5,8),true,(94131/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(160869/1000000)⟩, ⟨areaIndex (1,3,9),true,(22747/200000)⟩, ⟨areaIndex (0,3,9),true,(98973/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9691/62500)⟩, ⟨areaIndex (5,7,9),true,(66019/200000)⟩, ⟨areaIndex (4,5,7),true,(291097/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(45457/125000)⟩, ⟨areaIndex (2,3,4),true,(9567/25000)⟩, ⟨areaIndex (1,4,5),true,(16463/50000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[0, 19, 14, 230, 212, 227, 158],⟨areaIndex (0,8,9),true,(6539/62500)⟩⟩, .regular ⟨.polynomial 8,[223, 2, 24, 43, 219, 16, 41],⟨areaIndex (1,3,8),true,(230001/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[204, 44, 218, 17, 6, 8, 182],⟨areaIndex (1,3,7),true,(129639/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 213, 15, 227, 54, 216, 48],⟨areaIndex (0,2,7),true,(119661/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[242, 27, 52, 232, 17, 222, 22],⟨areaIndex (0,1,3),true,(42643/200000)⟩⟩, .regular ⟨.polynomial 34,[53, 204, 20, 223, 47, 28, 192],⟨areaIndex (2,4,8),true,(43/320)⟩⟩,
   .regular ⟨.polynomial 35,[6, 0, 20, 29, 218, 205, 164],⟨areaIndex (4,8,9),true,(12229/100000)⟩⟩, .regular ⟨.polynomial 36,[58, 204, 225, 28, 235, 36, 33],⟨areaIndex (0,1,8),true,(79697/500000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 15, 214, 215, 17, 210, 166],⟨areaIndex (4,7,9),true,(11631/62500)⟩⟩, .regular ⟨.polynomial 37,[1, 237, 227],⟨areaIndex (0,1,4),true,(172697/500000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 47, 223],⟨areaIndex (0,2,3),true,(37633/100000)⟩⟩, .regular ⟨.polynomial 38,[30, 239, 5],⟨areaIndex (0,2,4),true,(80613/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(80613/200000)⟩, ⟨areaIndex (0,2,3),true,(37633/100000)⟩, ⟨areaIndex (0,1,4),true,(172697/500000)⟩,
   ⟨areaIndex (4,7,9),true,(11631/62500)⟩, ⟨areaIndex (0,1,8),true,(79697/500000)⟩, ⟨areaIndex (4,8,9),true,(12229/100000)⟩,
   ⟨areaIndex (2,4,8),true,(43/320)⟩, ⟨areaIndex (0,1,3),true,(42643/200000)⟩, ⟨areaIndex (0,2,7),true,(119661/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(129639/1000000)⟩, ⟨areaIndex (1,3,8),true,(230001/1000000)⟩, ⟨areaIndex (0,8,9),true,(6539/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 39,[239, 11, 207],⟨areaIndex (0,5,9),true,(4541/15625)⟩⟩, .regular ⟨.polynomial 13,[237, 10, 226],⟨areaIndex (1,2,3),true,(315639/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 15, 213],⟨areaIndex (2,4,5),true,(365269/1000000)⟩⟩, .regular ⟨.polynomial 16,[225, 222, 6],⟨areaIndex (2,4,9),true,(5814/15625)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (1,3,4),false,(327303/500000)⟩⟩, .regular ⟨.polynomial 47,[2],⟨areaIndex (2,4,9),false,(634731/1000000)⟩⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [26, 43] ⟨areaIndex (4,5,9),true,(31737/250000)⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(315639/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[35],⟨areaIndex (3,4,5),false,(59943/200000)⟩⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (2,4,5),false,(15433/25000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(634731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[216, 17, 251, 42, 215, 5],⟨areaIndex (2,8,9),false,(601303/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(601303/1000000)⟩, ⟨areaIndex (2,3,4),false,(634731/1000000)⟩, ⟨areaIndex (2,4,5),false,(15433/25000)⟩,
   ⟨areaIndex (3,4,5),false,(59943/200000)⟩, ⟨areaIndex (1,2,5),true,(315639/1000000)⟩, ⟨areaIndex (4,5,9),true,(31737/250000)⟩,
   ⟨areaIndex (2,4,9),false,(634731/1000000)⟩, ⟨areaIndex (1,3,4),false,(327303/500000)⟩, ⟨areaIndex (2,4,9),true,(5814/15625)⟩,
   ⟨areaIndex (2,4,5),true,(365269/1000000)⟩, ⟨areaIndex (1,2,3),true,(315639/1000000)⟩, ⟨areaIndex (0,5,9),true,(4541/15625)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[212, 231, 240, 248, 19, 13, 29],⟨areaIndex (0,3,7),true,(8479/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[213, 232, 241, 249, 23, 58, 55],⟨areaIndex (3,7,8),true,(171923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[214, 233, 242, 250, 244, 20, 19],⟨areaIndex (4,7,8),true,(105741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[214, 29, 47, 25, 243, 229, 34],⟨areaIndex (7,8,9),true,(148079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[214, 227, 48, 246, 14, 38, 43],⟨areaIndex (2,3,8),true,(377351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[215, 228, 49, 247, 253, 239, 35],⟨areaIndex (2,7,8),true,(6303/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[216, 229, 50, 248, 253, 14, 44],⟨areaIndex (2,8,9),true,(175211/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[217, 230, 51, 249, 35, 235, 31],⟨areaIndex (3,8,9),true,(99063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 56, 242, 245, 12, 253, 43],⟨areaIndex (1,5,7),true,(360311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 57, 243, 246, 48, 18],⟨areaIndex (2,5,7),true,(156123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 58, 244, 247, 192, 240],⟨areaIndex (3,5,7),false,(627589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 59, 245, 248, 13, 14],⟨areaIndex (4,5,7),false,(30021/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(30021/62500)⟩, ⟨areaIndex (3,5,7),false,(627589/1000000)⟩, ⟨areaIndex (2,5,7),true,(156123/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(360311/1000000)⟩, ⟨areaIndex (3,8,9),true,(99063/1000000)⟩, ⟨areaIndex (2,8,9),true,(175211/500000)⟩,
   ⟨areaIndex (2,7,8),true,(6303/62500)⟩, ⟨areaIndex (2,3,8),true,(377351/1000000)⟩, ⟨areaIndex (7,8,9),true,(148079/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(105741/1000000)⟩, ⟨areaIndex (3,7,8),true,(171923/1000000)⟩, ⟨areaIndex (0,3,7),true,(8479/50000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 60, 246, 249, 216, 36, 17],⟨areaIndex (5,7,9),false,(574589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[217, 44, 244, 3, 47, 243, 241],⟨areaIndex (3,4,7),true,(50919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[218, 233, 7, 39, 48, 244, 242],⟨areaIndex (3,4,8),true,(124181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[219, 234, 8, 40, 54, 39],⟨areaIndex (3,5,8),true,(23641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[16, 12, 247, 10, 43, 267, 27],⟨areaIndex (0,5,7),true,(71429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 238, 15, 1, 262, 8],⟨areaIndex (1,5,8),true,(72113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 239, 15, 241, 30, 45, 38],⟨areaIndex (0,2,8),true,(183603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 15, 238, 240, 21, 253, 27],⟨areaIndex (2,4,8),false,(34221/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 16, 239, 241, 10, 58],⟨areaIndex (2,5,8),true,(138613/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 242],⟨areaIndex (2,3,5),true,(350349/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 243],⟨areaIndex (2,5,9),true,(350349/500000)⟩⟩, .regular ⟨.polynomial 48,[43, 22, 260],⟨areaIndex (0,2,3),true,(382241/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(382241/1000000)⟩, ⟨areaIndex (2,5,9),true,(350349/500000)⟩, ⟨areaIndex (2,3,5),true,(350349/500000)⟩,
   ⟨areaIndex (2,5,8),true,(138613/1000000)⟩, ⟨areaIndex (2,4,8),false,(34221/100000)⟩, ⟨areaIndex (0,2,8),true,(183603/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(72113/500000)⟩, ⟨areaIndex (0,5,7),true,(71429/500000)⟩, ⟨areaIndex (3,5,8),true,(23641/250000)⟩,
   ⟨areaIndex (3,4,8),true,(124181/1000000)⟩, ⟨areaIndex (3,4,7),true,(50919/250000)⟩, ⟨areaIndex (5,7,9),false,(574589/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[278, 276, 9],⟨areaIndex (0,3,4),true,(310181/1000000)⟩⟩, .regular ⟨.polynomial 26,[267, 7, 248],⟨areaIndex (1,4,5),true,(165113/500000)⟩⟩,
   .regular ⟨.polynomial 27,[263, 260, 12],⟨areaIndex (2,3,4),true,(97419/250000)⟩⟩, .regular ⟨.polynomial 28,[45, 6, 250],⟨areaIndex (2,4,5),true,(91497/250000)⟩⟩,
   .regular ⟨.polynomial 29,[251, 25, 249],⟨areaIndex (4,5,7),true,(291741/1000000)⟩⟩, .regular ⟨.polynomial 30,[250, 248, 25],⟨areaIndex (5,7,9),true,(334079/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 264, 267, 2, 31],⟨areaIndex (2,5,7),true,(156289/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 259, 6, 267, 32],⟨areaIndex (0,3,9),true,(25363/250000)⟩⟩,
   .regular ⟨.polynomial 31,[277, 258, 53, 56, 21],⟨areaIndex (1,3,9),true,(22953/200000)⟩⟩, .regular ⟨.polynomial 4,[292, 10, 44, 37, 242],⟨areaIndex (0,2,5),true,(161673/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 253, 13, 58, 238],⟨areaIndex (3,5,8),true,(94709/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 254, 12, 256, 22],⟨areaIndex (2,5,8),true,(138707/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(138707/1000000)⟩, ⟨areaIndex (3,5,8),true,(94709/1000000)⟩, ⟨areaIndex (0,2,5),true,(161673/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(22953/200000)⟩, ⟨areaIndex (0,3,9),true,(25363/250000)⟩, ⟨areaIndex (2,5,7),true,(156289/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(334079/1000000)⟩, ⟨areaIndex (4,5,7),true,(291741/1000000)⟩, ⟨areaIndex (2,4,5),true,(91497/250000)⟩,
   ⟨areaIndex (2,3,4),true,(97419/250000)⟩, ⟨areaIndex (1,4,5),true,(165113/500000)⟩, ⟨areaIndex (0,3,4),true,(310181/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[272, 41, 13, 264, 42],⟨areaIndex (3,5,9),true,(24253/200000)⟩⟩, .regular ⟨.polynomial 50,[0, 18, 14, 291, 273, 288, 219],⟨areaIndex (0,8,9),true,(10593/100000)⟩⟩,
   .regular ⟨.polynomial 8,[284, 2, 23, 42, 280, 16, 40],⟨areaIndex (1,3,8),true,(235489/1000000)⟩⟩, .regular ⟨.polynomial 9,[265, 43, 279, 17, 6, 8, 243],⟨areaIndex (1,3,7),true,(1627/12500)⟩⟩,
   .regular ⟨.polynomial 45,[59, 274, 15, 288, 54, 277, 47],⟨areaIndex (0,2,7),true,(123429/1000000)⟩⟩, .regular ⟨.polynomial 46,[303, 26, 51, 293, 17, 283, 21],⟨areaIndex (0,1,3),true,(44681/200000)⟩⟩,
   .regular ⟨.polynomial 34,[52, 265, 20, 284, 46, 27, 253],⟨areaIndex (2,4,8),true,(135059/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 0, 20, 28, 279, 266, 225],⟨areaIndex (4,8,9),true,(15441/125000)⟩⟩,
   .regular ⟨.polynomial 36,[58, 265, 286, 27, 296, 35, 32],⟨areaIndex (0,1,8),true,(82147/500000)⟩⟩, .regular ⟨.polynomial 12,[18, 15, 275, 276, 17, 271, 227],⟨areaIndex (4,7,9),true,(190593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 298, 288],⟨areaIndex (0,1,4),true,(175147/500000)⟩⟩, .regular ⟨.polynomial 51,[6, 46, 284],⟨areaIndex (0,2,3),true,(386009/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(386009/1000000)⟩, ⟨areaIndex (0,1,4),true,(175147/500000)⟩, ⟨areaIndex (4,7,9),true,(190593/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(82147/500000)⟩, ⟨areaIndex (4,8,9),true,(15441/125000)⟩, ⟨areaIndex (2,4,8),true,(135059/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(44681/200000)⟩, ⟨areaIndex (0,2,7),true,(123429/1000000)⟩, ⟨areaIndex (1,3,7),true,(1627/12500)⟩,
   ⟨areaIndex (1,3,8),true,(235489/1000000)⟩, ⟨areaIndex (0,8,9),true,(10593/100000)⟩, ⟨areaIndex (3,5,9),true,(24253/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[29, 300, 5],⟨areaIndex (0,2,4),true,(205831/500000)⟩⟩, .regular ⟨.polynomial 39,[300, 11, 268],⟨areaIndex (0,5,9),true,(29193/100000)⟩⟩,
   .regular ⟨.polynomial 13,[298, 10, 287],⟨areaIndex (1,2,3),true,(988/3125)⟩⟩, .regular ⟨.polynomial 15,[8, 15, 274],⟨areaIndex (2,4,5),true,(183383/500000)⟩⟩,
   .regular ⟨.polynomial 16,[286, 283, 6],⟨areaIndex (2,4,9),true,(376593/1000000)⟩⟩, .regular ⟨.polynomial 40,[6],⟨areaIndex (1,3,4),false,(324853/500000)⟩⟩,
   .regular ⟨.polynomial 47,[2],⟨areaIndex (2,4,9),false,(316617/500000)⟩⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [26, 42] ⟨areaIndex (4,5,9),true,(63939/500000)⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(988/3125)⟩⟩, .regular ⟨.polynomial 21,[35],⟨areaIndex (3,4,5),false,(149651/500000)⟩⟩,
   .regular ⟨.polynomial 22,[31],⟨areaIndex (2,4,5),false,(152581/250000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(316617/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(316617/500000)⟩, ⟨areaIndex (2,4,5),false,(152581/250000)⟩, ⟨areaIndex (3,4,5),false,(149651/500000)⟩,
   ⟨areaIndex (1,2,5),true,(988/3125)⟩, ⟨areaIndex (4,5,9),true,(63939/500000)⟩, ⟨areaIndex (2,4,9),false,(316617/500000)⟩,
   ⟨areaIndex (1,3,4),false,(324853/500000)⟩, ⟨areaIndex (2,4,9),true,(376593/1000000)⟩, ⟨areaIndex (2,4,5),true,(183383/500000)⟩,
   ⟨areaIndex (1,2,3),true,(988/3125)⟩, ⟨areaIndex (0,5,9),true,(29193/100000)⟩, ⟨areaIndex (0,2,4),true,(205831/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[277, 17, 312, 41, 276, 5],⟨areaIndex (2,8,9),false,(600383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[273, 292, 301, 309, 19, 13, 29],⟨areaIndex (0,3,7),true,(174747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[274, 293, 302, 310, 23, 57, 54],⟨areaIndex (3,7,8),true,(86919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[275, 294, 303, 311, 305, 20, 19],⟨areaIndex (4,7,8),true,(106087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[275, 29, 46, 25, 304, 290, 34],⟨areaIndex (7,8,9),true,(150341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[275, 288, 47, 307, 14, 38, 43],⟨areaIndex (2,3,8),true,(23701/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[276, 289, 48, 308, 314, 300, 35],⟨areaIndex (2,7,8),true,(25251/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[277, 290, 49, 309, 314, 14, 44],⟨areaIndex (2,8,9),true,(351479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[278, 291, 50, 310, 35, 296, 31],⟨areaIndex (3,8,9),true,(99327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 55, 303, 306, 12, 314, 43],⟨areaIndex (1,5,7),true,(180463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 56, 304, 307, 48, 18],⟨areaIndex (2,5,7),true,(156773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 57, 305, 308, 253, 301],⟨areaIndex (3,5,7),false,(626929/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(626929/1000000)⟩, ⟨areaIndex (2,5,7),true,(156773/1000000)⟩, ⟨areaIndex (1,5,7),true,(180463/500000)⟩,
   ⟨areaIndex (3,8,9),true,(99327/1000000)⟩, ⟨areaIndex (2,8,9),true,(351479/1000000)⟩, ⟨areaIndex (2,7,8),true,(25251/250000)⟩,
   ⟨areaIndex (2,3,8),true,(23701/62500)⟩, ⟨areaIndex (7,8,9),true,(150341/1000000)⟩, ⟨areaIndex (4,7,8),true,(106087/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(86919/500000)⟩, ⟨areaIndex (0,3,7),true,(174747/1000000)⟩, ⟨areaIndex (2,8,9),false,(600383/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 58, 306, 309, 13, 14],⟨areaIndex (4,5,7),false,(475011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 59, 307, 310, 277, 36, 17],⟨areaIndex (5,7,9),false,(143403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[278, 44, 305, 3, 47, 304, 302],⟨areaIndex (3,4,7),true,(207717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[279, 294, 7, 39, 48, 305, 303],⟨areaIndex (3,4,8),true,(62467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[280, 295, 8, 40, 54, 39],⟨areaIndex (3,5,8),true,(23723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[16, 12, 308, 10, 43, 328, 27],⟨areaIndex (0,5,7),true,(71831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 299, 15, 1, 323, 8],⟨areaIndex (1,5,8),true,(7233/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 300, 15, 302, 30, 45, 38],⟨areaIndex (0,2,8),true,(188401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 15, 299, 301, 21, 314, 27],⟨areaIndex (2,4,8),false,(67257/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 16, 300, 302, 10, 58],⟨areaIndex (2,5,8),true,(69511/500000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 303],⟨areaIndex (2,3,5),true,(350427/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 304],⟨areaIndex (2,5,9),true,(350427/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(350427/500000)⟩, ⟨areaIndex (2,3,5),true,(350427/500000)⟩, ⟨areaIndex (2,5,8),true,(69511/500000)⟩,
   ⟨areaIndex (2,4,8),false,(67257/200000)⟩, ⟨areaIndex (0,2,8),true,(188401/1000000)⟩, ⟨areaIndex (1,5,8),true,(7233/50000)⟩,
   ⟨areaIndex (0,5,7),true,(71831/500000)⟩, ⟨areaIndex (3,5,8),true,(23723/250000)⟩, ⟨areaIndex (3,4,8),true,(62467/500000)⟩,
   ⟨areaIndex (3,4,7),true,(207717/1000000)⟩, ⟨areaIndex (5,7,9),false,(143403/250000)⟩, ⟨areaIndex (4,5,7),false,(475011/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[43, 22, 321],⟨areaIndex (0,2,3),true,(48897/125000)⟩⟩, .regular ⟨.polynomial 42,[339, 337, 9],⟨areaIndex (0,3,4),true,(155467/500000)⟩⟩,
   .regular ⟨.polynomial 26,[328, 7, 309],⟨areaIndex (1,4,5),true,(16533/50000)⟩⟩, .regular ⟨.polynomial 27,[324, 321, 12],⟨areaIndex (2,3,4),true,(393717/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 6, 311],⟨areaIndex (2,4,5),true,(367081/1000000)⟩⟩, .regular ⟨.polynomial 29,[312, 25, 310],⟨areaIndex (4,5,7),true,(292087/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[311, 309, 25],⟨areaIndex (5,7,9),true,(336341/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 325, 328, 2, 31],⟨areaIndex (2,5,7),true,(78421/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 320, 6, 328, 32],⟨areaIndex (0,3,9),true,(20623/200000)⟩⟩, .regular ⟨.polynomial 52,[42, 323, 338, 5, 275],⟨areaIndex (1,3,4),true,(295869/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[339, 320, 54, 57, 22],⟨areaIndex (1,3,9),true,(57603/500000)⟩⟩, .regular ⟨.polynomial 4,[354, 11, 45, 38, 304],⟨areaIndex (0,2,5),true,(16227/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(16227/100000)⟩, ⟨areaIndex (1,3,9),true,(57603/500000)⟩, ⟨areaIndex (1,3,4),true,(295869/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(20623/200000)⟩, ⟨areaIndex (2,5,7),true,(78421/500000)⟩, ⟨areaIndex (5,7,9),true,(336341/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(292087/1000000)⟩, ⟨areaIndex (2,4,5),true,(367081/1000000)⟩, ⟨areaIndex (2,3,4),true,(393717/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(16533/50000)⟩, ⟨areaIndex (0,3,4),true,(155467/500000)⟩, ⟨areaIndex (0,2,3),true,(48897/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 44,[13, 315, 14, 59, 300],⟨areaIndex (3,5,8),true,(94953/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 316, 13, 318, 23],⟨areaIndex (2,5,8),true,(69529/500000)⟩⟩,
   .regular ⟨.polynomial 7,[334, 42, 14, 326, 43],⟨areaIndex (3,5,9),true,(121711/1000000)⟩⟩, .regular ⟨.polynomial 50,[0, 19, 15, 353, 335, 350, 281],⟨areaIndex (0,8,9),true,(2667/25000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 2, 24, 43, 342, 17, 41],⟨areaIndex (1,3,8),true,(59731/250000)⟩⟩, .regular ⟨.polynomial 9,[327, 44, 341, 18, 6, 9, 305],⟨areaIndex (1,3,7),true,(65193/500000)⟩⟩,
   .regular ⟨.polynomial 45,[60, 336, 16, 350, 55, 339, 48],⟨areaIndex (0,2,7),true,(126627/1000000)⟩⟩, .regular ⟨.polynomial 46,[365, 27, 52, 355, 18, 345, 22],⟨areaIndex (0,1,3),true,(46033/200000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 327, 21, 346, 47, 28, 315],⟨areaIndex (2,4,8),true,(33857/250000)⟩⟩, .regular ⟨.polynomial 35,[6, 0, 21, 29, 341, 328, 287],⟨areaIndex (4,8,9),true,(124247/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[59, 327, 348, 28, 358, 36, 33],⟨areaIndex (0,1,8),true,(167373/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 16, 337, 338, 18, 333, 289],⟨areaIndex (4,7,9),true,(24147/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(24147/125000)⟩, ⟨areaIndex (0,1,8),true,(167373/1000000)⟩, ⟨areaIndex (4,8,9),true,(124247/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(33857/250000)⟩, ⟨areaIndex (0,1,3),true,(46033/200000)⟩, ⟨areaIndex (0,2,7),true,(126627/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(65193/500000)⟩, ⟨areaIndex (1,3,8),true,(59731/250000)⟩, ⟨areaIndex (0,8,9),true,(2667/25000)⟩,
   ⟨areaIndex (3,5,9),true,(121711/1000000)⟩, ⟨areaIndex (2,5,8),true,(69529/500000)⟩, ⟨areaIndex (3,5,8),true,(94953/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[1, 360, 350],⟨areaIndex (0,1,4),true,(353373/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 47, 346],⟨areaIndex (0,2,3),true,(197187/500000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 362, 5],⟨areaIndex (0,2,4),true,(416829/1000000)⟩⟩, .regular ⟨.polynomial 39,[362, 11, 330],⟨areaIndex (0,5,9),true,(7317/25000)⟩⟩,
   .regular ⟨.polynomial 13,[360, 10, 349],⟨areaIndex (1,2,3),true,(158193/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 15, 336],⟨areaIndex (2,4,5),true,(183743/500000)⟩⟩,
   .regular ⟨.polynomial 16,[348, 345, 6],⟨areaIndex (2,4,9),true,(47397/125000)⟩⟩, .regular ⟨.polynomial 40,[6],⟨areaIndex (1,3,4),false,(646627/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2],⟨areaIndex (2,4,9),false,(316257/500000)⟩⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 43] ⟨areaIndex (4,5,9),true,(128309/1000000)⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(158193/500000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (3,4,5),false,(149573/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(149573/500000)⟩, ⟨areaIndex (1,2,5),true,(158193/500000)⟩, ⟨areaIndex (4,5,9),true,(128309/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(316257/500000)⟩, ⟨areaIndex (1,3,4),false,(646627/1000000)⟩, ⟨areaIndex (2,4,9),true,(47397/125000)⟩,
   ⟨areaIndex (2,4,5),true,(183743/500000)⟩, ⟨areaIndex (1,2,3),true,(158193/500000)⟩, ⟨areaIndex (0,5,9),true,(7317/25000)⟩,
   ⟨areaIndex (0,2,4),true,(416829/1000000)⟩, ⟨areaIndex (0,2,3),true,(197187/500000)⟩, ⟨areaIndex (0,1,4),true,(353373/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[32],⟨areaIndex (2,4,5),false,(606283/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(316257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[339, 17, 374, 42, 338, 5],⟨areaIndex (2,8,9),false,(299927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[335, 354, 363, 371, 19, 13, 30],⟨areaIndex (0,3,7),true,(89269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[336, 355, 364, 372, 23, 58, 55],⟨areaIndex (3,7,8),true,(87481/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[337, 356, 365, 373, 367, 20, 19],⟨areaIndex (4,7,8),true,(106283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[337, 29, 47, 25, 366, 352, 35],⟨areaIndex (7,8,9),true,(37931/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[337, 350, 48, 369, 14, 39, 44],⟨areaIndex (2,3,8),true,(380227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[338, 351, 49, 370, 376, 362, 36],⟨areaIndex (2,7,8),true,(50537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[339, 352, 50, 371, 376, 14, 45],⟨areaIndex (2,8,9),true,(5501/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 55, 364, 367, 11, 375, 43],⟨areaIndex (1,5,7),true,(361201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 56, 365, 368, 48, 17],⟨areaIndex (2,5,7),true,(3927/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(3927/25000)⟩, ⟨areaIndex (1,5,7),true,(361201/1000000)⟩, ⟨areaIndex (2,8,9),true,(5501/15625)⟩,
   ⟨areaIndex (2,7,8),true,(50537/500000)⟩, ⟨areaIndex (2,3,8),true,(380227/1000000)⟩, ⟨areaIndex (7,8,9),true,(37931/250000)⟩,
   ⟨areaIndex (4,7,8),true,(106283/1000000)⟩, ⟨areaIndex (3,7,8),true,(87481/500000)⟩, ⟨areaIndex (0,3,7),true,(89269/500000)⟩,
   ⟨areaIndex (2,8,9),false,(299927/500000)⟩, ⟨areaIndex (2,3,4),false,(316257/500000)⟩, ⟨areaIndex (2,4,5),false,(606283/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 57, 366, 369, 314, 362],⟨areaIndex (3,5,7),false,(62661/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 58, 367, 370, 12, 13],⟨areaIndex (4,5,7),false,(471981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 59, 368, 371, 338, 35, 16],⟨areaIndex (5,7,9),false,(573153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[339, 44, 366, 3, 47, 365, 363],⟨areaIndex (3,4,7),true,(210067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[340, 355, 6, 38, 48, 366, 364],⟨areaIndex (3,4,8),true,(125369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[341, 356, 7, 39, 54, 38],⟨areaIndex (3,5,8),true,(9503/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[15, 11, 369, 9, 42, 389, 26],⟨areaIndex (0,5,7),true,(72083/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 360, 14, 1, 384, 8],⟨areaIndex (1,5,8),true,(72427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 361, 14, 363, 29, 44, 37],⟨areaIndex (0,2,8),true,(38367/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[7, 362, 15, 364, 369, 42, 367],⟨areaIndex (3,8,9),true,(19893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[7, 15, 361, 363, 21, 376, 27],⟨areaIndex (2,4,8),false,(332917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 16, 362, 364, 11, 59],⟨areaIndex (2,5,8),true,(17401/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(17401/125000)⟩, ⟨areaIndex (2,4,8),false,(332917/1000000)⟩, ⟨areaIndex (3,8,9),true,(19893/200000)⟩,
   ⟨areaIndex (0,2,8),true,(38367/200000)⟩, ⟨areaIndex (1,5,8),true,(72427/500000)⟩, ⟨areaIndex (0,5,7),true,(72083/500000)⟩,
   ⟨areaIndex (3,5,8),true,(9503/100000)⟩, ⟨areaIndex (3,4,8),true,(125369/1000000)⟩, ⟨areaIndex (3,4,7),true,(210067/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(573153/1000000)⟩, ⟨areaIndex (4,5,7),false,(471981/1000000)⟩, ⟨areaIndex (3,5,7),false,(62661/100000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[15, 365],⟨areaIndex (2,3,5),true,(175231/250000)⟩⟩, .regular ⟨.polynomial 24,[16, 366],⟨areaIndex (2,5,9),true,(175231/250000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 22, 383],⟨areaIndex (0,2,3),true,(79633/200000)⟩⟩, .regular ⟨.polynomial 42,[401, 399, 10],⟨areaIndex (0,3,4),true,(311369/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[390, 8, 371],⟨areaIndex (1,4,5),true,(165427/500000)⟩⟩, .regular ⟨.polynomial 27,[386, 383, 13],⟨areaIndex (2,3,4),true,(396067/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 6, 373],⟨areaIndex (2,4,5),true,(91909/250000)⟩⟩, .regular ⟨.polynomial 29,[374, 25, 372],⟨areaIndex (4,5,7),true,(292283/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[373, 371, 25],⟨areaIndex (5,7,9),true,(84431/250000)⟩⟩, .regular ⟨.polynomial 49,[8, 387, 390, 2, 31],⟨areaIndex (2,5,7),true,(19639/125000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 382, 6, 390, 32],⟨areaIndex (0,3,9),true,(26081/250000)⟩⟩, .regular ⟨.polynomial 52,[42, 385, 400, 5, 337],⟨areaIndex (1,3,4),true,(59493/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(59493/200000)⟩, ⟨areaIndex (0,3,9),true,(26081/250000)⟩, ⟨areaIndex (2,5,7),true,(19639/125000)⟩,
   ⟨areaIndex (5,7,9),true,(84431/250000)⟩, ⟨areaIndex (4,5,7),true,(292283/1000000)⟩, ⟨areaIndex (2,4,5),true,(91909/250000)⟩,
   ⟨areaIndex (2,3,4),true,(396067/1000000)⟩, ⟨areaIndex (1,4,5),true,(165427/500000)⟩, ⟨areaIndex (0,3,4),true,(311369/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(79633/200000)⟩, ⟨areaIndex (2,5,9),true,(175231/250000)⟩, ⟨areaIndex (2,3,5),true,(175231/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 31,[401, 382, 54, 57, 23],⟨areaIndex (1,3,9),true,(115401/1000000)⟩⟩, .regular ⟨.polynomial 4,[416, 11, 45, 38, 366],⟨areaIndex (0,2,5),true,(162589/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 377, 14, 59, 362],⟨areaIndex (3,5,8),true,(95059/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 378, 13, 380, 24],⟨areaIndex (2,5,8),true,(5569/40000)⟩⟩,
   .regular ⟨.polynomial 7,[396, 42, 14, 388, 43],⟨areaIndex (3,5,9),true,(30481/250000)⟩⟩, .regular ⟨.polynomial 50,[0, 20, 15, 415, 397, 412, 343],⟨areaIndex (0,8,9),true,(107193/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 2, 25, 43, 404, 17, 41],⟨areaIndex (1,3,8),true,(241249/1000000)⟩⟩, .regular ⟨.polynomial 9,[389, 44, 403, 18, 6, 9, 367],⟨areaIndex (1,3,7),true,(13049/100000)⟩⟩,
   .regular ⟨.polynomial 45,[60, 398, 16, 412, 55, 401, 48],⟨areaIndex (0,2,7),true,(32177/250000)⟩⟩, .regular ⟨.polynomial 46,[427, 28, 52, 417, 18, 407, 22],⟨areaIndex (0,1,3),true,(23463/100000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 389, 21, 408, 47, 29, 377],⟨areaIndex (2,4,8),true,(135623/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 0, 21, 30, 403, 390, 349],⟨areaIndex (4,8,9),true,(124651/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(124651/1000000)⟩, ⟨areaIndex (2,4,8),true,(135623/1000000)⟩, ⟨areaIndex (0,1,3),true,(23463/100000)⟩,
   ⟨areaIndex (0,2,7),true,(32177/250000)⟩, ⟨areaIndex (1,3,7),true,(13049/100000)⟩, ⟨areaIndex (1,3,8),true,(241249/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(107193/1000000)⟩, ⟨areaIndex (3,5,9),true,(30481/250000)⟩, ⟨areaIndex (2,5,8),true,(5569/40000)⟩,
   ⟨areaIndex (3,5,8),true,(95059/1000000)⟩, ⟨areaIndex (0,2,5),true,(162589/1000000)⟩, ⟨areaIndex (1,3,9),true,(115401/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[59, 389, 410, 29, 420, 37, 34],⟨areaIndex (0,1,8),true,(169207/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 16, 399, 400, 18, 395, 351],⟨areaIndex (4,7,9),true,(48677/250000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 422, 412],⟨areaIndex (0,1,4),true,(355207/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 47, 408],⟨areaIndex (0,2,3),true,(200123/500000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 424, 5],⟨areaIndex (0,2,4),true,(210229/500000)⟩⟩, .regular ⟨.polynomial 39,[424, 11, 392],⟨areaIndex (0,5,9),true,(293193/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[422, 10, 411],⟨areaIndex (1,2,3),true,(31649/100000)⟩⟩, .regular ⟨.polynomial 15,[8, 15, 398],⟨areaIndex (2,4,5),true,(45981/125000)⟩⟩,
   .regular ⟨.polynomial 16,[410, 407, 6],⟨areaIndex (2,4,9),true,(95177/250000)⟩⟩, .regular ⟨.polynomial 40,[6],⟨areaIndex (1,3,4),false,(644793/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2],⟨areaIndex (2,4,9),false,(79019/125000)⟩⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 44] ⟨areaIndex (4,5,9),true,(64263/500000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(64263/500000)⟩, ⟨areaIndex (2,4,9),false,(79019/125000)⟩, ⟨areaIndex (1,3,4),false,(644793/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(95177/250000)⟩, ⟨areaIndex (2,4,5),true,(45981/125000)⟩, ⟨areaIndex (1,2,3),true,(31649/100000)⟩,
   ⟨areaIndex (0,5,9),true,(293193/1000000)⟩, ⟨areaIndex (0,2,4),true,(210229/500000)⟩, ⟨areaIndex (0,2,3),true,(200123/500000)⟩,
   ⟨areaIndex (0,1,4),true,(355207/1000000)⟩, ⟨areaIndex (4,7,9),true,(48677/250000)⟩, ⟨areaIndex (0,1,8),true,(169207/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(31649/100000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (3,4,5),false,(74769/250000)⟩⟩,
   .regular ⟨.polynomial 22,[32],⟨areaIndex (2,4,5),false,(603933/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(79019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[401, 17, 436, 43, 400, 5],⟨areaIndex (2,8,9),false,(599507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[397, 416, 425, 433, 19, 13, 30],⟨areaIndex (0,3,7),true,(7247/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[398, 417, 426, 434, 23, 58, 44],⟨areaIndex (3,7,8),true,(43913/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[399, 418, 427, 435, 429, 20, 19],⟨areaIndex (4,7,8),true,(106391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[399, 29, 48, 25, 428, 414, 35],⟨areaIndex (7,8,9),true,(19079/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[399, 412, 49, 431, 14, 39, 44],⟨areaIndex (2,3,8),true,(38079/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[400, 413, 50, 432, 438, 424, 36],⟨areaIndex (2,7,8),true,(25277/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[401, 414, 51, 433, 438, 14, 45],⟨areaIndex (2,8,9),true,(352401/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(352401/1000000)⟩, ⟨areaIndex (2,7,8),true,(25277/250000)⟩, ⟨areaIndex (2,3,8),true,(38079/100000)⟩,
   ⟨areaIndex (7,8,9),true,(19079/125000)⟩, ⟨areaIndex (4,7,8),true,(106391/1000000)⟩, ⟨areaIndex (3,7,8),true,(43913/250000)⟩,
   ⟨areaIndex (0,3,7),true,(7247/40000)⟩, ⟨areaIndex (2,8,9),false,(599507/1000000)⟩, ⟨areaIndex (2,3,4),false,(79019/125000)⟩,
   ⟨areaIndex (2,4,5),false,(603933/1000000)⟩, ⟨areaIndex (3,4,5),false,(74769/250000)⟩, ⟨areaIndex (1,2,5),true,(31649/100000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 56, 426, 429, 11, 437, 43],⟨areaIndex (1,5,7),true,(22583/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 57, 427, 430, 48, 17],⟨areaIndex (2,5,7),true,(78617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 58, 428, 431, 376, 424],⟨areaIndex (3,5,7),false,(626449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 59, 429, 432, 12, 13],⟨areaIndex (4,5,7),false,(94047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 60, 430, 433, 400, 35, 16],⟨areaIndex (5,7,9),false,(572923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[401, 44, 428, 3, 47, 427, 425],⟨areaIndex (3,4,7),true,(211467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[402, 417, 6, 38, 48, 428, 426],⟨areaIndex (3,4,8),true,(62811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[403, 418, 7, 39, 54, 38],⟨areaIndex (3,5,8),true,(19019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[15, 11, 431, 9, 42, 451, 26],⟨areaIndex (0,5,7),true,(903/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 422, 14, 1, 446, 8],⟨areaIndex (1,5,8),true,(36237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 423, 14, 425, 29, 44, 37],⟨areaIndex (0,2,8),true,(97037/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[7, 424, 15, 426, 431, 42, 429],⟨areaIndex (3,8,9),true,(12443/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12443/125000)⟩, ⟨areaIndex (0,2,8),true,(97037/500000)⟩, ⟨areaIndex (1,5,8),true,(36237/250000)⟩,
   ⟨areaIndex (0,5,7),true,(903/6250)⟩, ⟨areaIndex (3,5,8),true,(19019/200000)⟩, ⟨areaIndex (3,4,8),true,(62811/500000)⟩,
   ⟨areaIndex (3,4,7),true,(211467/1000000)⟩, ⟨areaIndex (5,7,9),false,(572923/1000000)⟩, ⟨areaIndex (4,5,7),false,(94047/200000)⟩,
   ⟨areaIndex (3,5,7),false,(626449/1000000)⟩, ⟨areaIndex (2,5,7),true,(78617/500000)⟩, ⟨areaIndex (1,5,7),true,(22583/62500)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[7, 15, 423, 425, 21, 438, 27],⟨areaIndex (2,4,8),false,(330971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 16, 424, 426, 11, 59],⟨areaIndex (2,5,8),true,(1393/10000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 427],⟨areaIndex (2,3,5),true,(350479/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 428],⟨areaIndex (2,5,9),true,(350479/500000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 22, 445],⟨areaIndex (0,2,3),true,(402883/1000000)⟩⟩, .regular ⟨.polynomial 42,[463, 461, 10],⟨areaIndex (0,3,4),true,(155811/500000)⟩⟩,
   .regular ⟨.polynomial 26,[452, 8, 433],⟨areaIndex (1,4,5),true,(82737/250000)⟩⟩, .regular ⟨.polynomial 27,[448, 445, 13],⟨areaIndex (2,3,4),true,(397467/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 6, 435],⟨areaIndex (2,4,5),true,(367923/1000000)⟩⟩, .regular ⟨.polynomial 29,[436, 25, 434],⟨areaIndex (4,5,7),true,(292391/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[435, 433, 25],⟨areaIndex (5,7,9),true,(42329/125000)⟩⟩, .regular ⟨.polynomial 49,[8, 449, 452, 2, 31],⟨areaIndex (2,5,7),true,(629/4000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(629/4000)⟩, ⟨areaIndex (5,7,9),true,(42329/125000)⟩, ⟨areaIndex (4,5,7),true,(292391/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367923/1000000)⟩, ⟨areaIndex (2,3,4),true,(397467/1000000)⟩, ⟨areaIndex (1,4,5),true,(82737/250000)⟩,
   ⟨areaIndex (0,3,4),true,(155811/500000)⟩, ⟨areaIndex (0,2,3),true,(402883/1000000)⟩, ⟨areaIndex (2,5,9),true,(350479/500000)⟩,
   ⟨areaIndex (2,3,5),true,(350479/500000)⟩, ⟨areaIndex (2,5,8),true,(1393/10000)⟩, ⟨areaIndex (2,4,8),false,(330971/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 52,[41, 446, 461, 4, 398],⟨areaIndex (1,3,4),true,(74603/250000)⟩⟩, .regular ⟨.polynomial 31,[462, 443, 53, 56, 22],⟨areaIndex (1,3,9),true,(14437/125000)⟩⟩,
   .regular ⟨.polynomial 4,[477, 10, 44, 37, 427],⟨areaIndex (0,2,5),true,(162791/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 438, 13, 58, 423],⟨areaIndex (3,5,8),true,(9511/100000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 439, 12, 441, 23],⟨areaIndex (2,5,8),true,(139309/1000000)⟩⟩, .regular ⟨.polynomial 7,[457, 41, 13, 449, 42],⟨areaIndex (3,5,9),true,(12203/100000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 19, 14, 476, 458, 473, 404],⟨areaIndex (0,8,9),true,(336/3125)⟩⟩, .regular ⟨.polynomial 8,[6, 2, 24, 42, 465, 16, 40],⟨areaIndex (1,3,8),true,(242607/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[450, 43, 464, 17, 6, 8, 428],⟨areaIndex (1,3,7),true,(6527/50000)⟩⟩, .regular ⟨.polynomial 45,[59, 459, 15, 473, 54, 462, 47],⟨areaIndex (0,2,7),true,(130019/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[488, 27, 51, 478, 17, 468, 21],⟨areaIndex (0,1,3),true,(59359/250000)⟩⟩, .regular ⟨.polynomial 34,[52, 450, 20, 469, 46, 28, 438],⟨areaIndex (2,4,8),true,(13573/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(13573/100000)⟩, ⟨areaIndex (0,1,3),true,(59359/250000)⟩, ⟨areaIndex (0,2,7),true,(130019/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(6527/50000)⟩, ⟨areaIndex (1,3,8),true,(242607/1000000)⟩, ⟨areaIndex (0,8,9),true,(336/3125)⟩,
   ⟨areaIndex (3,5,9),true,(12203/100000)⟩, ⟨areaIndex (2,5,8),true,(139309/1000000)⟩, ⟨areaIndex (3,5,8),true,(9511/100000)⟩,
   ⟨areaIndex (0,2,5),true,(162791/1000000)⟩, ⟨areaIndex (1,3,9),true,(14437/125000)⟩, ⟨areaIndex (1,3,4),true,(74603/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 35,[6, 0, 20, 29, 464, 451, 410],⟨areaIndex (4,8,9),true,(124881/1000000)⟩⟩, .regular ⟨.polynomial 36,[58, 450, 471, 28, 481, 36, 33],⟨areaIndex (0,1,8),true,(34057/200000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 15, 460, 461, 17, 456, 412],⟨areaIndex (4,7,9),true,(24457/125000)⟩⟩, .regular ⟨.polynomial 37,[1, 483, 473],⟨areaIndex (0,1,4),true,(71257/200000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 484, 4],⟨areaIndex (0,2,4),true,(105701/250000)⟩⟩, .regular ⟨.polynomial 39,[484, 10, 452],⟨areaIndex (0,5,9),true,(3669/12500)⟩⟩,
   .regular ⟨.polynomial 13,[482, 9, 471],⟨areaIndex (1,2,3),true,(15827/50000)⟩⟩, .regular ⟨.polynomial 15,[7, 14, 458],⟨areaIndex (2,4,5),true,(368039/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[470, 467, 5],⟨areaIndex (2,4,9),true,(47707/125000)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (1,3,4),false,(128743/200000)⟩⟩,
   .regular ⟨.polynomial 47,[2],⟨areaIndex (2,4,9),false,(631961/1000000)⟩⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [25, 42] ⟨areaIndex (4,5,9),true,(128639/1000000)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(128639/1000000)⟩, ⟨areaIndex (2,4,9),false,(631961/1000000)⟩, ⟨areaIndex (1,3,4),false,(128743/200000)⟩,
   ⟨areaIndex (2,4,9),true,(47707/125000)⟩, ⟨areaIndex (2,4,5),true,(368039/1000000)⟩, ⟨areaIndex (1,2,3),true,(15827/50000)⟩,
   ⟨areaIndex (0,5,9),true,(3669/12500)⟩, ⟨areaIndex (0,2,4),true,(105701/250000)⟩, ⟨areaIndex (0,1,4),true,(71257/200000)⟩,
   ⟨areaIndex (4,7,9),true,(24457/125000)⟩, ⟨areaIndex (0,1,8),true,(34057/200000)⟩, ⟨areaIndex (4,8,9),true,(124881/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(15827/50000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (3,4,5),false,(149521/500000)⟩⟩,
   .regular ⟨.polynomial 22,[30],⟨areaIndex (2,4,5),false,(602533/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (2,3,4),false,(631961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[461, 16, 496, 41, 460, 5],⟨areaIndex (2,8,9),false,(59929/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[457, 476, 485, 493, 21, 55, 41],⟨areaIndex (3,7,8),true,(176049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[458, 477, 486, 494, 488, 18, 17],⟨areaIndex (4,7,8),true,(26613/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[458, 27, 45, 23, 487, 473, 32],⟨areaIndex (7,8,9),true,(15319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[458, 471, 46, 490, 13, 36, 41],⟨areaIndex (2,3,8),true,(190557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[459, 472, 47, 491, 497, 483, 33],⟨areaIndex (2,7,8),true,(50563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[460, 473, 48, 492, 497, 13, 42],⟨areaIndex (2,8,9),true,(70521/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 485, 488, 10, 496, 40],⟨areaIndex (1,5,7),true,(361391/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(361391/1000000)⟩, ⟨areaIndex (2,8,9),true,(70521/200000)⟩, ⟨areaIndex (2,7,8),true,(50563/500000)⟩,
   ⟨areaIndex (2,3,8),true,(190557/500000)⟩, ⟨areaIndex (7,8,9),true,(15319/100000)⟩, ⟨areaIndex (4,7,8),true,(26613/250000)⟩,
   ⟨areaIndex (3,7,8),true,(176049/1000000)⟩, ⟨areaIndex (2,8,9),false,(59929/100000)⟩, ⟨areaIndex (2,3,4),false,(631961/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(602533/1000000)⟩, ⟨areaIndex (3,4,5),false,(149521/500000)⟩, ⟨areaIndex (1,2,5),true,(15827/50000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 54, 486, 489, 45, 16],⟨areaIndex (2,5,7),true,(78657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 55, 487, 490, 435, 483],⟨areaIndex (3,5,7),false,(125273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 56, 488, 491, 11, 12],⟨areaIndex (4,5,7),false,(234601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 57, 489, 492, 459, 33, 15],⟨areaIndex (5,7,9),false,(572803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[460, 41, 487, 3, 44, 486, 484],⟨areaIndex (3,4,7),true,(106167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[461, 476, 6, 36, 45, 487, 485],⟨areaIndex (3,4,8),true,(125773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[462, 477, 7, 37, 51, 36],⟨areaIndex (3,5,8),true,(11891/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 490, 9, 40, 510, 25],⟨areaIndex (0,5,7),true,(36169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 481, 14, 1, 505, 8],⟨areaIndex (1,5,8),true,(36249/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 482, 14, 484, 28, 42, 35],⟨areaIndex (0,2,8),true,(97743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[7, 483, 15, 485, 490, 40, 488],⟨areaIndex (3,8,9),true,(49793/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 15, 482, 484, 10, 55],⟨areaIndex (2,5,8),true,(34837/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(34837/250000)⟩, ⟨areaIndex (3,8,9),true,(49793/500000)⟩, ⟨areaIndex (0,2,8),true,(97743/500000)⟩,
   ⟨areaIndex (1,5,8),true,(36249/250000)⟩, ⟨areaIndex (0,5,7),true,(36169/250000)⟩, ⟨areaIndex (3,5,8),true,(11891/125000)⟩,
   ⟨areaIndex (3,4,8),true,(125773/1000000)⟩, ⟨areaIndex (3,4,7),true,(106167/500000)⟩, ⟨areaIndex (5,7,9),false,(572803/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(234601/500000)⟩, ⟨areaIndex (3,5,7),false,(125273/200000)⟩, ⟨areaIndex (2,5,7),true,(78657/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 23,[14, 485],⟨areaIndex (2,3,5),true,(43811/62500)⟩⟩, .regular ⟨.polynomial 24,[15, 486],⟨areaIndex (2,5,9),true,(43811/62500)⟩⟩,
   .regular ⟨.polynomial 42,[520, 518, 8],⟨areaIndex (0,3,4),true,(311773/1000000)⟩⟩, .regular ⟨.polynomial 26,[509, 6, 490],⟨areaIndex (1,4,5),true,(82749/250000)⟩⟩,
   .regular ⟨.polynomial 27,[505, 502, 11],⟨areaIndex (2,3,4),true,(199167/500000)⟩⟩, .regular ⟨.polynomial 28,[41, 5, 492],⟨areaIndex (2,4,5),true,(184039/500000)⟩⟩,
   .regular ⟨.polynomial 29,[493, 23, 491],⟨areaIndex (4,5,7),true,(73113/250000)⟩⟩, .regular ⟨.polynomial 30,[492, 490, 23],⟨areaIndex (5,7,9),true,(33919/100000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 506, 509, 2, 28],⟨areaIndex (2,5,7),true,(157323/1000000)⟩⟩, .regular ⟨.polynomial 52,[38, 503, 518, 4, 455],⟨areaIndex (1,3,4),true,(298997/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[519, 500, 49, 52, 20],⟨areaIndex (1,3,9),true,(115543/1000000)⟩⟩, .regular ⟨.polynomial 4,[534, 9, 41, 34, 484],⟨areaIndex (0,2,5),true,(81457/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(81457/500000)⟩, ⟨areaIndex (1,3,9),true,(115543/1000000)⟩, ⟨areaIndex (1,3,4),true,(298997/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157323/1000000)⟩, ⟨areaIndex (5,7,9),true,(33919/100000)⟩, ⟨areaIndex (4,5,7),true,(73113/250000)⟩,
   ⟨areaIndex (2,4,5),true,(184039/500000)⟩, ⟨areaIndex (2,3,4),true,(199167/500000)⟩, ⟨areaIndex (1,4,5),true,(82749/250000)⟩,
   ⟨areaIndex (0,3,4),true,(311773/1000000)⟩, ⟨areaIndex (2,5,9),true,(43811/62500)⟩, ⟨areaIndex (2,3,5),true,(43811/62500)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 44,[11, 495, 12, 54, 480],⟨areaIndex (3,5,8),true,(19027/200000)⟩⟩, .regular ⟨.polynomial 6,[4, 496, 11, 498, 21],⟨areaIndex (2,5,8),true,(17419/125000)⟩⟩,
   .regular ⟨.polynomial 7,[514, 38, 12, 506, 39],⟨areaIndex (3,5,9),true,(61043/500000)⟩⟩, .regular ⟨.polynomial 50,[0, 17, 13, 533, 515, 530, 461],⟨areaIndex (0,8,9),true,(26931/250000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 2, 22, 39, 522, 15, 37],⟨areaIndex (1,3,8),true,(12171/50000)⟩⟩, .regular ⟨.polynomial 9,[507, 40, 521, 16, 6, 8, 485],⟨areaIndex (1,3,7),true,(65283/500000)⟩⟩,
   .regular ⟨.polynomial 45,[55, 516, 15, 530, 50, 519, 44],⟨areaIndex (0,2,7),true,(6541/50000)⟩⟩, .regular ⟨.polynomial 34,[48, 506, 18, 525, 42, 25, 494],⟨areaIndex (2,4,8),true,(135791/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 0, 18, 26, 520, 507, 466],⟨areaIndex (4,8,9),true,(125017/1000000)⟩⟩, .regular ⟨.polynomial 36,[53, 506, 527, 25, 537, 33, 30],⟨areaIndex (0,1,8),true,(6837/40000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 14, 516, 517, 16, 512, 468],⟨areaIndex (4,7,9),true,(196241/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 539, 529],⟨areaIndex (0,1,4),true,(14277/40000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(14277/40000)⟩, ⟨areaIndex (4,7,9),true,(196241/1000000)⟩, ⟨areaIndex (0,1,8),true,(6837/40000)⟩,
   ⟨areaIndex (4,8,9),true,(125017/1000000)⟩, ⟨areaIndex (2,4,8),true,(135791/1000000)⟩, ⟨areaIndex (0,2,7),true,(6541/50000)⟩,
   ⟨areaIndex (1,3,7),true,(65283/500000)⟩, ⟨areaIndex (1,3,8),true,(12171/50000)⟩, ⟨areaIndex (0,8,9),true,(26931/250000)⟩,
   ⟨areaIndex (3,5,9),true,(61043/500000)⟩, ⟨areaIndex (2,5,8),true,(17419/125000)⟩, ⟨areaIndex (3,5,8),true,(19027/200000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[26, 540, 4],⟨areaIndex (0,2,4),true,(424277/1000000)⟩⟩, .regular ⟨.polynomial 39,[540, 9, 508],⟨areaIndex (0,5,9),true,(73431/250000)⟩⟩,
   .regular ⟨.polynomial 13,[538, 8, 527],⟨areaIndex (1,2,3),true,(158283/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 13, 514],⟨areaIndex (2,4,5),true,(368143/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[526, 523, 5],⟨areaIndex (2,4,9),true,(382241/1000000)⟩⟩, .regular ⟨.polynomial 47,[1],⟨areaIndex (2,4,9),false,(631857/1000000)⟩⟩,
   .support 19 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [23, 38] ⟨areaIndex (4,5,9),true,(1287/10000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(158283/500000)⟩⟩,
   .regular ⟨.polynomial 21,[31],⟨areaIndex (3,4,5),false,(18689/62500)⟩⟩, .regular ⟨.polynomial 22,[28],⟨areaIndex (2,4,5),false,(300833/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,3,4),false,(631857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[516, 15, 551, 37, 515, 5],⟨areaIndex (2,8,9),false,(599157/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(599157/1000000)⟩, ⟨areaIndex (2,3,4),false,(631857/1000000)⟩, ⟨areaIndex (2,4,5),false,(300833/500000)⟩,
   ⟨areaIndex (3,4,5),false,(18689/62500)⟩, ⟨areaIndex (1,2,5),true,(158283/500000)⟩, ⟨areaIndex (4,5,9),true,(1287/10000)⟩,
   ⟨areaIndex (2,4,9),false,(631857/1000000)⟩, ⟨areaIndex (2,4,9),true,(382241/1000000)⟩, ⟨areaIndex (2,4,5),true,(368143/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(158283/500000)⟩, ⟨areaIndex (0,5,9),true,(73431/250000)⟩, ⟨areaIndex (0,2,4),true,(424277/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[512, 531, 540, 548, 19, 51, 37],⟨areaIndex (3,7,8),true,(4407/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[513, 532, 541, 549, 543, 17, 16],⟨areaIndex (4,7,8),true,(13311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[513, 25, 41, 21, 542, 528, 30],⟨areaIndex (7,8,9),true,(153529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[513, 526, 42, 545, 551, 537, 30],⟨areaIndex (2,7,8),true,(20227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[514, 527, 43, 546, 551, 11, 38],⟨areaIndex (2,8,9),true,(35273/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 48, 539, 542, 9, 550, 37],⟨areaIndex (1,5,7),true,(22589/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 49, 540, 543, 41, 14],⟨areaIndex (2,5,7),true,(78679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 50, 541, 544, 489, 537],⟨areaIndex (3,5,7),false,(313159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 51, 542, 545, 10, 11],⟨areaIndex (4,5,7),false,(234283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 52, 543, 546, 513, 30, 14],⟨areaIndex (5,7,9),false,(286369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[514, 38, 541, 3, 41, 540, 538],⟨areaIndex (3,4,7),true,(212871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[515, 530, 6, 33, 42, 541, 539],⟨areaIndex (3,4,8),true,(62933/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(62933/500000)⟩, ⟨areaIndex (3,4,7),true,(212871/1000000)⟩, ⟨areaIndex (5,7,9),false,(286369/500000)⟩,
   ⟨areaIndex (4,5,7),false,(234283/500000)⟩, ⟨areaIndex (3,5,7),false,(313159/500000)⟩, ⟨areaIndex (2,5,7),true,(78679/500000)⟩,
   ⟨areaIndex (1,5,7),true,(22589/62500)⟩, ⟨areaIndex (2,8,9),true,(35273/100000)⟩, ⟨areaIndex (2,7,8),true,(20227/200000)⟩,
   ⟨areaIndex (7,8,9),true,(153529/1000000)⟩, ⟨areaIndex (4,7,8),true,(13311/125000)⟩, ⟨areaIndex (3,7,8),true,(4407/25000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[516, 531, 7, 34, 47, 33],⟨areaIndex (3,5,8),true,(19029/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[13, 10, 544, 9, 37, 564, 23],⟨areaIndex (0,5,7),true,(36199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 535, 13, 1, 559, 8],⟨areaIndex (1,5,8),true,(72511/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 536, 13, 538, 26, 39, 32],⟨areaIndex (0,2,8),true,(98179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 13, 535, 537, 9, 50],⟨areaIndex (2,5,8),true,(69687/500000)⟩⟩, .regular ⟨.polynomial 23,[13, 538],⟨areaIndex (2,3,5),true,(140197/200000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 539],⟨areaIndex (2,5,9),true,(140197/200000)⟩⟩, .regular ⟨.polynomial 27,[556, 553, 8],⟨areaIndex (2,3,4),true,(398871/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 3, 543],⟨areaIndex (2,4,5),true,(73633/200000)⟩⟩, .regular ⟨.polynomial 30,[542, 540, 18],⟨areaIndex (5,7,9),true,(339529/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 556, 559, 1, 23],⟨areaIndex (2,5,7),true,(157363/1000000)⟩⟩, .regular ⟨.polynomial 52,[32, 553, 568, 3, 505],⟨areaIndex (1,3,4),true,(299359/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(299359/1000000)⟩, ⟨areaIndex (2,5,7),true,(157363/1000000)⟩, ⟨areaIndex (5,7,9),true,(339529/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(73633/200000)⟩, ⟨areaIndex (2,3,4),true,(398871/1000000)⟩, ⟨areaIndex (2,5,9),true,(140197/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140197/200000)⟩, ⟨areaIndex (2,5,8),true,(69687/500000)⟩, ⟨areaIndex (0,2,8),true,(98179/500000)⟩,
   ⟨areaIndex (1,5,8),true,(72511/500000)⟩, ⟨areaIndex (0,5,7),true,(36199/250000)⟩, ⟨areaIndex (3,5,8),true,(19029/200000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 31,[569, 550, 42, 45, 16],⟨areaIndex (1,3,9),true,(7223/62500)⟩⟩, .regular ⟨.polynomial 44,[7, 544, 8, 46, 529],⟨areaIndex (3,5,8),true,(95149/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 545, 7, 547, 16],⟨areaIndex (2,5,8),true,(8711/62500)⟩⟩, .regular ⟨.polynomial 7,[563, 32, 8, 555, 33],⟨areaIndex (3,5,9),true,(122117/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 12, 9, 582, 564, 579, 510],⟨areaIndex (0,8,9),true,(107849/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 2, 17, 33, 571, 11, 31],⟨areaIndex (1,3,8),true,(121961/500000)⟩⟩,
   .regular ⟨.polynomial 9,[556, 34, 570, 12, 5, 7, 534],⟨areaIndex (1,3,7),true,(6529/50000)⟩⟩, .regular ⟨.polynomial 36,[43, 552, 573, 17, 583, 25, 22],⟨areaIndex (0,1,8),true,(34263/200000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 10, 562, 563, 11, 558, 514],⟨areaIndex (4,7,9),true,(983/5000)⟩⟩, .regular ⟨.polynomial 37,[1, 585, 575],⟨areaIndex (0,1,4),true,(71463/200000)⟩⟩,
   .regular ⟨.polynomial 39,[585, 5, 553],⟨areaIndex (0,5,9),true,(293849/1000000)⟩⟩, .regular ⟨.polynomial 16,[569, 566, 2],⟨areaIndex (2,4,9),true,(1913/5000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(1913/5000)⟩, ⟨areaIndex (0,5,9),true,(293849/1000000)⟩, ⟨areaIndex (0,1,4),true,(71463/200000)⟩,
   ⟨areaIndex (4,7,9),true,(983/5000)⟩, ⟨areaIndex (0,1,8),true,(34263/200000)⟩, ⟨areaIndex (1,3,7),true,(6529/50000)⟩,
   ⟨areaIndex (1,3,8),true,(121961/500000)⟩, ⟨areaIndex (0,8,9),true,(107849/1000000)⟩, ⟨areaIndex (3,5,9),true,(122117/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(8711/62500)⟩, ⟨areaIndex (3,5,8),true,(95149/1000000)⟩, ⟨areaIndex (1,3,9),true,(7223/62500)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 40,[2],⟨areaIndex (1,3,4),false,(128537/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[549, 568, 577, 585, 5, 21, 8],⟨areaIndex (0,7,8),true,(541/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[549, 12, 23, 8, 578, 564, 16],⟨areaIndex (7,8,9),true,(76869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[549, 562, 24, 581, 586, 3, 20],⟨areaIndex (2,8,9),true,(70561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[544, 559, 0, 13, 22, 12],⟨areaIndex (3,5,8),true,(47577/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(47577/500000)⟩, ⟨areaIndex (2,8,9),true,(70561/200000)⟩, ⟨areaIndex (7,8,9),true,(76869/500000)⟩,
   ⟨areaIndex (0,7,8),true,(541/4000)⟩, ⟨areaIndex (1,3,4),false,(128537/200000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(293849/1000000)⟩, ⟨areaIndex (0,7,8),true,(541/4000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,3,4),false,(128537/200000)⟩, ⟨areaIndex (1,3,7),true,(6529/50000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(398871/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(140197/200000)⟩, ⟨areaIndex (3,5,8),true,(47577/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(339529/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(76869/500000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppppStage0
