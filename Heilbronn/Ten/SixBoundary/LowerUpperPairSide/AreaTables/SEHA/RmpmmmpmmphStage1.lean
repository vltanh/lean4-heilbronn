module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmpH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(59019/100000)), ((21139/200000),(201211/500000)), ((69713/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(169697/250000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9621/15625),(881851/1000000)), ((288693/1000000),(683183/1000000)), ((301659/1000000),(308239/500000)), ((358687/1000000),(14989/20000)), ((71869/100000),(1)), ((119863/1000000),(477719/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(549690039717/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(81329883/100000000)⟩, ⟨areaIndex (3,4,9),false,(100829367513/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(88590224647/125000000000)⟩, ⟨areaIndex (2,3,5),false,(118516691/125000000)⟩, ⟨areaIndex (2,3,4),false,(591904743/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(188959501941/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(41025694831/200000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(24886292167/200000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(13983543533/50000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(173457019/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(46035274969/100000000000)⟩, ⟨areaIndex (0,2,3),true,(24438598087/62500000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (549690039717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (81329883/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100829367513/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (88590224647/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118516691/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (591904743/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188959501941/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42994856361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (41025694831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (24886292167/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13983543533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (173457019/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (46035274969/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (24438598087/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨9,3,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 3 1 2 4 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 3 1 4 8 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 0 3 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 3 4 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 2 3 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 1 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 8 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,5,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 3 1 4 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 1 3 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 5 9 0 1 3 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,4,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[37, 29, 33, 32, 4],⟨areaIndex (2,4,9),true,(120623/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 36, 43, 37, 12],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 27, 35, 29, 7],⟨areaIndex (3,5,9),true,(68347/200000)⟩⟩, .regular ⟨.polynomial 3,[39, 19, 33, 0, 6],⟨areaIndex (3,5,8),true,(135911/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 20, 26, 23, 5],⟨areaIndex (4,8,9),true,(1598/15625)⟩⟩, .regular ⟨.polynomial 5,[51, 56, 36, 66, 44, 61, 20],⟨areaIndex (1,2,8),true,(113523/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 56, 1, 67, 44, 57, 21],⟨areaIndex (1,8,9),true,(100711/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 57, 23, 63, 36, 58, 21],⟨areaIndex (2,8,9),true,(50139/500000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 47, 4, 68, 59, 49, 17],⟨areaIndex (0,5,8),true,(98563/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 47, 31, 69, 59, 48, 18],⟨areaIndex (0,8,9),true,(126307/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 54, 32, 51, 7, 49, 17],⟨areaIndex (3,5,8),true,(8261/50000)⟩⟩, .regular ⟨.polynomial 11,[32, 44, 29, 47, 30, 46, 16],⟨areaIndex (5,7,9),true,(160821/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(160821/1000000)⟩, ⟨areaIndex (3,5,8),true,(8261/50000)⟩, ⟨areaIndex (0,8,9),true,(126307/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(98563/1000000)⟩, ⟨areaIndex (2,8,9),true,(50139/500000)⟩, ⟨areaIndex (1,8,9),true,(100711/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(113523/1000000)⟩, ⟨areaIndex (4,8,9),true,(1598/15625)⟩, ⟨areaIndex (3,5,8),true,(135911/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(68347/200000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (2,4,9),true,(120623/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 30, 41, 38, 45, 33, 13],⟨areaIndex (2,4,7),true,(12549/100000)⟩⟩, .regular ⟨.polynomial 13,[60, 31, 48, 51, 55, 12, 15],⟨areaIndex (1,2,7),true,(25037/200000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 30, 38, 43, 48, 2, 15],⟨areaIndex (2,7,8),true,(97707/1000000)⟩⟩, .regular ⟨.polynomial 15,[71, 33, 69, 43, 70, 38, 20],⟨areaIndex (0,7,9),true,(177603/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 34, 60, 44, 62, 39, 21],⟨areaIndex (1,7,9),true,(142179/1000000)⟩⟩, .regular ⟨.polynomial 17,[44, 45, 49, 40, 53, 35, 22],⟨areaIndex (5,7,9),true,(92681/500000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 34, 45, 10, 50, 40, 22],⟨areaIndex (4,8,9),true,(6111/40000)⟩⟩, .regular ⟨.polynomial 19,[70, 10, 8],⟨areaIndex (0,3,5),true,(356783/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 62, 55],⟨areaIndex (1,2,3),true,(62237/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 60, 52],⟨areaIndex (1,2,4),true,(299523/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 5, 45],⟨areaIndex (1,3,9),true,(328179/1000000)⟩⟩, .regular ⟨.polynomial 23,[62, 16, 4],⟨areaIndex (1,4,9),true,(173243/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(173243/500000)⟩, ⟨areaIndex (1,3,9),true,(328179/1000000)⟩, ⟨areaIndex (1,2,4),true,(299523/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(62237/200000)⟩, ⟨areaIndex (0,3,5),true,(356783/1000000)⟩, ⟨areaIndex (4,8,9),true,(6111/40000)⟩,
   ⟨areaIndex (5,7,9),true,(92681/500000)⟩, ⟨areaIndex (1,7,9),true,(142179/1000000)⟩, ⟨areaIndex (0,7,9),true,(177603/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(97707/1000000)⟩, ⟨areaIndex (1,2,7),true,(25037/200000)⟩, ⟨areaIndex (2,4,7),true,(12549/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[59, 11, 50],⟨areaIndex (2,3,4),true,(31149/100000)⟩⟩, .regular ⟨.polynomial 25,[60, 10, 49],⟨areaIndex (2,3,8),true,(283707/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 11, 43],⟨areaIndex (2,5,7),true,(283707/1000000)⟩⟩, .regular ⟨.polynomial 27,[57, 19, 43],⟨areaIndex (2,5,9),true,(143139/500000)⟩⟩,
   .regular ⟨.polynomial 28,[26, 51, 10],⟨areaIndex (3,5,9),true,(452577/1000000)⟩⟩, .regular ⟨.polynomial 29,[56],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 30 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [55, 30] ⟨areaIndex (3,4,8),true,(32271/250000)⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(62237/200000)⟩⟩,
   .regular ⟨.polynomial 32,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(68851/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[49, 3, 82, 85, 92, 76, 74],⟨areaIndex (1,7,8),true,(118099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[50, 4, 83, 86, 92, 12, 11],⟨areaIndex (1,8,9),true,(158941/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(158941/1000000)⟩, ⟨areaIndex (1,7,8),true,(118099/1000000)⟩, ⟨areaIndex (2,4,5),false,(68851/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(62237/200000)⟩, ⟨areaIndex (3,4,8),true,(32271/250000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(452577/1000000)⟩, ⟨areaIndex (2,5,9),true,(143139/500000)⟩,
   ⟨areaIndex (2,5,7),true,(283707/1000000)⟩, ⟨areaIndex (2,3,8),true,(283707/1000000)⟩, ⟨areaIndex (2,3,4),true,(31149/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[50, 25, 27, 87, 97, 79],⟨areaIndex (1,3,8),true,(96187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[50, 60, 21, 89, 99, 16, 82],⟨areaIndex (1,2,7),true,(142229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[50, 54, 28, 29, 92, 65, 63],⟨areaIndex (3,4,8),true,(133483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[50, 74, 81, 1, 49, 47],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[51, 75, 82, 2, 81, 72, 67],⟨areaIndex (4,5,7),true,(158183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[50, 2, 80, 4, 100, 21, 90],⟨areaIndex (0,5,8),true,(7941/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[51, 3, 81, 5, 85, 83],⟨areaIndex (1,5,8),true,(14449/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[3, 60, 8, 0, 88, 15, 71],⟨areaIndex (2,8,9),true,(60271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[50, 60, 8, 1, 84, 3, 62],⟨areaIndex (4,7,8),true,(61137/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 43, 18, 80, 107, 106, 104],⟨areaIndex (0,1,7),true,(29369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 35, 76, 20, 108, 107, 105],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 36, 77, 21, 15, 90],⟨areaIndex (1,5,8),true,(29707/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(29707/250000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(29369/250000)⟩,
   ⟨areaIndex (4,7,8),true,(61137/500000)⟩, ⟨areaIndex (2,8,9),true,(60271/500000)⟩, ⟨areaIndex (1,5,8),true,(14449/125000)⟩,
   ⟨areaIndex (0,5,8),true,(7941/62500)⟩, ⟨areaIndex (4,5,7),true,(158183/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (3,4,8),true,(133483/1000000)⟩, ⟨areaIndex (1,2,7),true,(142229/1000000)⟩, ⟨areaIndex (1,3,8),true,(96187/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[14, 68, 78, 79, 76, 66, 30],⟨areaIndex (7,8,9),true,(4219/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[52, 65, 5, 79, 24, 76, 74],⟨areaIndex (3,4,8),true,(73039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[52, 68, 73, 76, 29, 28, 95],⟨areaIndex (1,2,7),true,(34269/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[53, 69, 74, 77, 87, 83, 23],⟨areaIndex (2,5,7),true,(95283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[54, 70, 75, 78, 26, 83, 8],⟨areaIndex (2,7,8),true,(6663/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 71, 76, 79, 42, 73, 69],⟨areaIndex (5,7,8),true,(53161/500000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 0],⟨areaIndex (2,3,5),true,(176543/250000)⟩⟩, .regular ⟨.polynomial 35,[4, 97, 90],⟨areaIndex (1,2,3),true,(71469/200000)⟩⟩,
   .regular ⟨.polynomial 36,[95, 21, 11],⟨areaIndex (1,4,7),true,(333373/1000000)⟩⟩, .regular ⟨.polynomial 37,[96, 21, 38],⟨areaIndex (1,4,9),true,(101179/250000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 22, 74],⟨areaIndex (1,5,9),true,(370769/1000000)⟩⟩, .regular ⟨.polynomial 39,[94, 6, 83],⟨areaIndex (2,3,8),true,(15963/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(15963/50000)⟩, ⟨areaIndex (1,5,9),true,(370769/1000000)⟩, ⟨areaIndex (1,4,9),true,(101179/250000)⟩,
   ⟨areaIndex (1,4,7),true,(333373/1000000)⟩, ⟨areaIndex (1,2,3),true,(71469/200000)⟩, ⟨areaIndex (2,3,5),true,(176543/250000)⟩,
   ⟨areaIndex (5,7,8),true,(53161/500000)⟩, ⟨areaIndex (2,7,8),true,(6663/50000)⟩, ⟨areaIndex (2,5,7),true,(95283/250000)⟩,
   ⟨areaIndex (1,2,7),true,(34269/200000)⟩, ⟨areaIndex (3,4,8),true,(73039/500000)⟩, ⟨areaIndex (7,8,9),true,(4219/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[90, 16, 76],⟨areaIndex (2,5,9),true,(153271/500000)⟩⟩, .regular ⟨.polynomial 41,[85, 84, 12],⟨areaIndex (3,8,9),true,(11659/40000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 10, 30, 97, 29],⟨areaIndex (1,2,7),true,(45517/250000)⟩⟩, .regular ⟨.polynomial 43,[124, 1, 114, 40, 76],⟨areaIndex (1,3,8),true,(25547/250000)⟩⟩,
   .regular ⟨.polynomial 1,[107, 99, 106, 9, 75],⟨areaIndex (3,5,7),true,(87923/500000)⟩⟩, .regular ⟨.polynomial 10,[81, 109, 3, 106, 36, 104, 72],⟨areaIndex (3,5,8),true,(36253/200000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 99, 84, 10, 8, 101, 71],⟨areaIndex (1,7,9),true,(86057/500000)⟩⟩, .regular ⟨.polynomial 45,[3, 6, 5, 35, 44, 97, 34],⟨areaIndex (1,8,9),true,(168189/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 86, 7, 94, 101, 27, 38],⟨areaIndex (2,4,7),true,(138341/1000000)⟩⟩, .regular ⟨.polynomial 46,[130, 85, 120, 10, 22, 40, 81],⟨areaIndex (1,3,8),true,(5461/50000)⟩⟩,
   .regular ⟨.polynomial 17,[97, 98, 102, 93, 15, 88, 75],⟨areaIndex (5,7,9),true,(7491/40000)⟩⟩, .regular ⟨.polynomial 18,[46, 87, 98, 27, 103, 9, 38],⟨areaIndex (4,8,9),true,(34103/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(34103/200000)⟩, ⟨areaIndex (5,7,9),true,(7491/40000)⟩, ⟨areaIndex (1,3,8),true,(5461/50000)⟩,
   ⟨areaIndex (2,4,7),true,(138341/1000000)⟩, ⟨areaIndex (1,8,9),true,(168189/1000000)⟩, ⟨areaIndex (1,7,9),true,(86057/500000)⟩,
   ⟨areaIndex (3,5,8),true,(36253/200000)⟩, ⟨areaIndex (3,5,7),true,(87923/500000)⟩, ⟨areaIndex (1,3,8),true,(25547/250000)⟩,
   ⟨areaIndex (1,2,7),true,(45517/250000)⟩, ⟨areaIndex (3,8,9),true,(11659/40000)⟩, ⟨areaIndex (2,5,9),true,(153271/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[123, 30, 6],⟨areaIndex (0,3,5),true,(401321/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 115, 108],⟨areaIndex (1,2,3),true,(92017/250000)⟩⟩,
   .regular ⟨.polynomial 22,[116, 7, 97],⟨areaIndex (1,3,9),true,(179057/500000)⟩⟩, .regular ⟨.polynomial 23,[114, 7, 3],⟨areaIndex (1,4,9),true,(53963/125000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 7, 102],⟨areaIndex (2,3,4),true,(324341/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 100, 6],⟨areaIndex (3,5,9),true,(456121/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(92017/250000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(675659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[95, 30, 128, 131, 34, 122, 23],⟨areaIndex (1,7,8),true,(2041/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[96, 31, 129, 132, 138, 6, 5],⟨areaIndex (1,8,9),true,(2181/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[93, 117, 124, 19, 3, 49],⟨areaIndex (2,5,7),false,(614591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[92, 33, 122, 13, 142, 10, 132],⟨areaIndex (0,5,8),true,(66403/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(66403/500000)⟩, ⟨areaIndex (2,5,7),false,(614591/1000000)⟩, ⟨areaIndex (1,8,9),true,(2181/12500)⟩,
   ⟨areaIndex (1,7,8),true,(2041/15625)⟩, ⟨areaIndex (2,4,5),false,(675659/1000000)⟩, ⟨areaIndex (1,2,5),true,(92017/250000)⟩,
   ⟨areaIndex (3,5,9),true,(456121/1000000)⟩, ⟨areaIndex (2,3,4),true,(324341/1000000)⟩, ⟨areaIndex (1,4,9),true,(53963/125000)⟩,
   ⟨areaIndex (1,3,9),true,(179057/500000)⟩, ⟨areaIndex (1,2,3),true,(92017/250000)⟩, ⟨areaIndex (0,3,5),true,(401321/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[93, 34, 123, 14, 127, 125],⟨areaIndex (1,5,8),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[45, 31, 4, 0, 130, 24, 113],⟨areaIndex (2,8,9),true,(1979/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[92, 102, 4, 1, 29, 45, 104],⟨areaIndex (4,7,8),true,(64349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[54, 22, 35, 122, 149, 148, 146],⟨areaIndex (0,1,7),true,(62941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[55, 23, 36, 123, 14, 9],⟨areaIndex (1,2,7),true,(96203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[56, 23, 119, 29, 10, 132],⟨areaIndex (1,5,8),true,(135701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 110, 120, 121, 118, 108, 19],⟨areaIndex (7,8,9),true,(13247/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[94, 107, 5, 121, 14, 118, 116],⟨areaIndex (3,4,8),true,(36941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[94, 110, 115, 118, 37, 124, 31],⟨areaIndex (2,5,7),true,(79233/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[95, 111, 116, 119, 33, 124, 7],⟨areaIndex (2,7,8),true,(70473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[96, 112, 117, 120, 28, 114, 110],⟨areaIndex (5,7,8),true,(54641/500000)⟩⟩, .regular ⟨.polynomial 34,[119, 0],⟨areaIndex (2,3,5),true,(177283/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(177283/250000)⟩, ⟨areaIndex (5,7,8),true,(54641/500000)⟩, ⟨areaIndex (2,7,8),true,(70473/500000)⟩,
   ⟨areaIndex (2,5,7),true,(79233/200000)⟩, ⟨areaIndex (3,4,8),true,(36941/250000)⟩, ⟨areaIndex (7,8,9),true,(13247/125000)⟩,
   ⟨areaIndex (1,5,8),true,(135701/1000000)⟩, ⟨areaIndex (1,2,7),true,(96203/500000)⟩, ⟨areaIndex (0,1,7),true,(62941/500000)⟩,
   ⟨areaIndex (4,7,8),true,(64349/500000)⟩, ⟨areaIndex (2,8,9),true,(1979/15625)⟩, ⟨areaIndex (1,5,8),true,(30163/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[7, 138, 131],⟨areaIndex (1,2,3),true,(189203/500000)⟩⟩, .regular ⟨.polynomial 47,[27, 136, 5],⟨areaIndex (1,3,4),true,(10937/31250)⟩⟩,
   .regular ⟨.polynomial 36,[137, 17, 11],⟨areaIndex (1,4,7),true,(176161/500000)⟩⟩, .regular ⟨.polynomial 37,[138, 17, 27],⟨areaIndex (1,4,9),true,(87599/200000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 18, 116],⟨areaIndex (1,5,9),true,(403181/1000000)⟩⟩, .regular ⟨.polynomial 39,[136, 7, 125],⟨areaIndex (2,3,8),true,(163473/500000)⟩⟩,
   .regular ⟨.polynomial 40,[132, 16, 118],⟨areaIndex (2,5,9),true,(19541/62500)⟩⟩, .regular ⟨.polynomial 41,[127, 126, 12],⟨areaIndex (3,8,9),true,(36497/125000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 11, 25, 139, 71],⟨areaIndex (1,2,7),true,(101511/500000)⟩⟩, .regular ⟨.polynomial 1,[148, 140, 147, 9, 116],⟨areaIndex (3,5,7),true,(176243/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[138, 11, 136, 65, 23],⟨areaIndex (4,5,8),true,(93773/1000000)⟩⟩, .regular ⟨.polynomial 10,[123, 9, 3, 148, 29, 146, 114],⟨areaIndex (3,5,8),true,(182143/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(182143/1000000)⟩, ⟨areaIndex (4,5,8),true,(93773/1000000)⟩, ⟨areaIndex (3,5,7),true,(176243/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(101511/500000)⟩, ⟨areaIndex (3,8,9),true,(36497/125000)⟩, ⟨areaIndex (2,5,9),true,(19541/62500)⟩,
   ⟨areaIndex (2,3,8),true,(163473/500000)⟩, ⟨areaIndex (1,5,9),true,(403181/1000000)⟩, ⟨areaIndex (1,4,9),true,(87599/200000)⟩,
   ⟨areaIndex (1,4,7),true,(176161/500000)⟩, ⟨areaIndex (1,3,4),true,(10937/31250)⟩, ⟨areaIndex (1,2,3),true,(189203/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[9, 141, 126, 11, 8, 143, 113],⟨areaIndex (1,7,9),true,(183629/1000000)⟩⟩, .regular ⟨.polynomial 45,[39, 6, 5, 30, 34, 139, 76],⟨areaIndex (1,8,9),true,(38571/200000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 128, 7, 136, 143, 69, 80],⟨areaIndex (2,4,7),true,(139413/1000000)⟩⟩, .regular ⟨.polynomial 46,[172, 127, 162, 10, 64, 33, 123],⟨areaIndex (1,3,8),true,(113051/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[139, 140, 144, 135, 16, 130, 117],⟨areaIndex (5,7,9),true,(9387/50000)⟩⟩, .regular ⟨.polynomial 18,[36, 129, 140, 27, 145, 9, 80],⟨areaIndex (4,8,9),true,(43169/250000)⟩⟩,
   .regular ⟨.polynomial 19,[165, 30, 6],⟨areaIndex (0,3,5),true,(407949/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 157, 150],⟨areaIndex (1,2,3),true,(194511/500000)⟩⟩,
   .regular ⟨.polynomial 22,[158, 7, 139],⟨areaIndex (1,3,9),true,(369629/1000000)⟩⟩, .regular ⟨.polynomial 23,[156, 7, 3],⟨areaIndex (1,4,9),true,(458531/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[153, 7, 144],⟨areaIndex (2,3,4),true,(325413/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 142, 6],⟨areaIndex (3,5,9),true,(456983/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(456983/1000000)⟩, ⟨areaIndex (2,3,4),true,(325413/1000000)⟩, ⟨areaIndex (1,4,9),true,(458531/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(369629/1000000)⟩, ⟨areaIndex (1,2,3),true,(194511/500000)⟩, ⟨areaIndex (0,3,5),true,(407949/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(43169/250000)⟩, ⟨areaIndex (5,7,9),true,(9387/50000)⟩, ⟨areaIndex (1,3,8),true,(113051/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(139413/1000000)⟩, ⟨areaIndex (1,8,9),true,(38571/200000)⟩, ⟨areaIndex (1,7,9),true,(183629/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(194511/500000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(674587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[137, 30, 170, 173, 34, 164, 23],⟨areaIndex (1,7,8),true,(135043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[134, 158, 165, 18, 2, 90],⟨areaIndex (2,5,7),false,(611783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[133, 32, 163, 12, 183, 9, 173],⟨areaIndex (0,5,8),true,(66831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[85, 30, 2, 35, 170, 22, 153],⟨areaIndex (2,8,9),true,(128791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[132, 142, 16, 36, 27, 85, 144],⟨areaIndex (4,7,8),true,(131831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[94, 21, 34, 162, 189, 188, 186],⟨areaIndex (0,1,7),true,(127179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[95, 22, 35, 163, 12, 7],⟨areaIndex (1,2,7),true,(13113/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[96, 21, 159, 27, 8, 172],⟨areaIndex (1,5,8),true,(70133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 160, 161, 158, 148, 17],⟨areaIndex (7,8,9),true,(106061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 36, 37, 161, 163, 90],⟨areaIndex (4,5,8),true,(94203/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94203/1000000)⟩, ⟨areaIndex (7,8,9),true,(106061/1000000)⟩, ⟨areaIndex (1,5,8),true,(70133/500000)⟩,
   ⟨areaIndex (1,2,7),true,(13113/62500)⟩, ⟨areaIndex (0,1,7),true,(127179/1000000)⟩, ⟨areaIndex (4,7,8),true,(131831/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(128791/1000000)⟩, ⟨areaIndex (0,5,8),true,(66831/500000)⟩, ⟨areaIndex (2,5,7),false,(611783/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(135043/1000000)⟩, ⟨areaIndex (2,4,5),false,(674587/1000000)⟩, ⟨areaIndex (1,2,5),true,(194511/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[135, 148, 6, 162, 13, 159, 157],⟨areaIndex (3,4,8),true,(29581/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[135, 151, 156, 159, 37, 165, 30],⟨areaIndex (2,5,7),true,(400569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[136, 152, 157, 160, 32, 165, 8],⟨areaIndex (2,7,8),true,(71379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[137, 153, 158, 161, 27, 3, 151],⟨areaIndex (5,7,8),true,(54833/500000)⟩⟩,
   .regular ⟨.polynomial 34,[160, 0],⟨areaIndex (2,3,5),true,(177379/250000)⟩⟩, .regular ⟨.polynomial 35,[8, 179, 172],⟨areaIndex (1,2,3),true,(12369/31250)⟩⟩,
   .regular ⟨.polynomial 47,[26, 177, 5],⟨areaIndex (1,3,4),true,(88489/250000)⟩⟩, .regular ⟨.polynomial 36,[178, 16, 12],⟨areaIndex (1,4,7),true,(179937/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 30, 156],⟨areaIndex (1,5,9),true,(426121/1000000)⟩⟩, .regular ⟨.polynomial 39,[176, 6, 165],⟨areaIndex (2,3,8),true,(164379/500000)⟩⟩,
   .regular ⟨.polynomial 40,[172, 16, 158],⟨areaIndex (2,5,9),true,(314791/1000000)⟩⟩, .regular ⟨.polynomial 41,[167, 166, 12],⟨areaIndex (3,8,9),true,(292061/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(292061/1000000)⟩, ⟨areaIndex (2,5,9),true,(314791/1000000)⟩, ⟨areaIndex (2,3,8),true,(164379/500000)⟩,
   ⟨areaIndex (1,5,9),true,(426121/1000000)⟩, ⟨areaIndex (1,4,7),true,(179937/500000)⟩, ⟨areaIndex (1,3,4),true,(88489/250000)⟩,
   ⟨areaIndex (1,2,3),true,(12369/31250)⟩, ⟨areaIndex (2,3,5),true,(177379/250000)⟩, ⟨areaIndex (5,7,8),true,(54833/500000)⟩,
   ⟨areaIndex (2,7,8),true,(71379/500000)⟩, ⟨areaIndex (2,5,7),true,(400569/1000000)⟩, ⟨areaIndex (3,4,8),true,(29581/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[6, 10, 23, 179, 111],⟨areaIndex (1,2,7),true,(107347/500000)⟩⟩, .regular ⟨.polynomial 1,[188, 180, 187, 8, 156],⟨areaIndex (3,5,7),true,(88147/500000)⟩⟩,
   .regular ⟨.polynomial 48,[178, 10, 176, 105, 22],⟨areaIndex (4,5,8),true,(94449/1000000)⟩⟩, .regular ⟨.polynomial 10,[163, 8, 3, 188, 27, 186, 154],⟨areaIndex (3,5,8),true,(91347/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 181, 166, 10, 30, 183, 153],⟨areaIndex (1,7,9),true,(23847/125000)⟩⟩, .regular ⟨.polynomial 45,[37, 6, 5, 28, 32, 179, 116],⟨areaIndex (1,8,9),true,(50601/250000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 168, 7, 176, 183, 109, 120],⟨areaIndex (2,4,7),true,(13971/100000)⟩⟩, .regular ⟨.polynomial 46,[212, 167, 202, 10, 104, 31, 163],⟨areaIndex (1,3,8),true,(57787/500000)⟩⟩,
   .regular ⟨.polynomial 17,[179, 180, 184, 175, 15, 170, 157],⟨areaIndex (5,7,9),true,(939/5000)⟩⟩, .regular ⟨.polynomial 18,[34, 169, 180, 27, 185, 9, 120],⟨areaIndex (4,8,9),true,(86521/500000)⟩⟩,
   .regular ⟨.polynomial 19,[205, 29, 6],⟨areaIndex (0,3,5),true,(102339/250000)⟩⟩, .regular ⟨.polynomial 20,[10, 197, 190],⟨areaIndex (1,2,3),true,(200347/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(200347/500000)⟩, ⟨areaIndex (0,3,5),true,(102339/250000)⟩, ⟨areaIndex (4,8,9),true,(86521/500000)⟩,
   ⟨areaIndex (5,7,9),true,(939/5000)⟩, ⟨areaIndex (1,3,8),true,(57787/500000)⟩, ⟨areaIndex (2,4,7),true,(13971/100000)⟩,
   ⟨areaIndex (1,8,9),true,(50601/250000)⟩, ⟨areaIndex (1,7,9),true,(23847/125000)⟩, ⟨areaIndex (3,5,8),true,(91347/500000)⟩,
   ⟨areaIndex (4,5,8),true,(94449/1000000)⟩, ⟨areaIndex (3,5,7),true,(88147/500000)⟩, ⟨areaIndex (1,2,7),true,(107347/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[198, 7, 179],⟨areaIndex (1,3,9),true,(47097/125000)⟩⟩, .regular ⟨.polynomial 23,[196, 7, 3],⟨areaIndex (1,4,9),true,(234223/500000)⟩⟩,
   .regular ⟨.polynomial 24,[193, 7, 184],⟨areaIndex (2,3,4),true,(32571/100000)⟩⟩, .regular ⟨.polynomial 28,[13, 182, 6],⟨areaIndex (3,5,9),true,(228547/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(200347/500000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(67429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[177, 29, 210, 213, 34, 204, 22],⟨areaIndex (1,7,8),true,(136347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[174, 198, 205, 18, 2, 130],⟨areaIndex (2,5,7),false,(610219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[173, 31, 203, 12, 223, 9, 213],⟨areaIndex (0,5,8),true,(133843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[125, 29, 2, 35, 210, 22, 193],⟨areaIndex (2,8,9),true,(8093/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[172, 182, 16, 36, 26, 125, 184],⟨areaIndex (4,7,8),true,(133233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[134, 21, 33, 202, 229, 228, 226],⟨areaIndex (0,1,7),true,(127559/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127559/1000000)⟩, ⟨areaIndex (4,7,8),true,(133233/1000000)⟩, ⟨areaIndex (2,8,9),true,(8093/62500)⟩,
   ⟨areaIndex (0,5,8),true,(133843/1000000)⟩, ⟨areaIndex (2,5,7),false,(610219/1000000)⟩, ⟨areaIndex (1,7,8),true,(136347/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(67429/100000)⟩, ⟨areaIndex (1,2,5),true,(200347/500000)⟩, ⟨areaIndex (3,5,9),true,(228547/500000)⟩,
   ⟨areaIndex (2,3,4),true,(32571/100000)⟩, ⟨areaIndex (1,4,9),true,(234223/500000)⟩, ⟨areaIndex (1,3,9),true,(47097/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[135, 22, 34, 203, 12, 7],⟨areaIndex (1,2,7),true,(3407/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[136, 21, 199, 27, 8, 212],⟨areaIndex (1,5,8),true,(142853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 200, 201, 198, 188, 17],⟨areaIndex (7,8,9),true,(4243/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 35, 36, 201, 203, 130],⟨areaIndex (4,5,8),true,(23673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[175, 188, 6, 202, 13, 199, 197],⟨areaIndex (3,4,8),true,(18493/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[175, 191, 196, 199, 36, 205, 30],⟨areaIndex (2,5,7),true,(401987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[176, 192, 197, 200, 32, 205, 8],⟨areaIndex (2,7,8),true,(143221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[177, 193, 198, 201, 27, 3, 191],⟨areaIndex (5,7,8),true,(109857/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[200, 0],⟨areaIndex (2,3,5),true,(709707/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 219, 212],⟨areaIndex (1,2,3),true,(25253/62500)⟩⟩,
   .regular ⟨.polynomial 47,[26, 217, 5],⟨areaIndex (1,3,4),true,(178259/500000)⟩⟩, .regular ⟨.polynomial 36,[218, 16, 12],⟨areaIndex (1,4,7),true,(18129/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(18129/50000)⟩, ⟨areaIndex (1,3,4),true,(178259/500000)⟩, ⟨areaIndex (1,2,3),true,(25253/62500)⟩,
   ⟨areaIndex (2,3,5),true,(709707/1000000)⟩, ⟨areaIndex (5,7,8),true,(109857/1000000)⟩, ⟨areaIndex (2,7,8),true,(143221/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(401987/1000000)⟩, ⟨areaIndex (3,4,8),true,(18493/125000)⟩, ⟨areaIndex (4,5,8),true,(23673/250000)⟩,
   ⟨areaIndex (7,8,9),true,(4243/40000)⟩, ⟨areaIndex (1,5,8),true,(142853/1000000)⟩, ⟨areaIndex (1,2,7),true,(3407/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[10, 30, 196],⟨areaIndex (1,5,9),true,(438257/1000000)⟩⟩, .regular ⟨.polynomial 39,[216, 6, 205],⟨areaIndex (2,3,8),true,(329221/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[212, 16, 198],⟨areaIndex (2,5,9),true,(9859/31250)⟩⟩, .regular ⟨.polynomial 41,[207, 206, 12],⟨areaIndex (3,8,9),true,(11683/40000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 10, 23, 219, 151],⟨areaIndex (1,2,7),true,(220161/1000000)⟩⟩, .regular ⟨.polynomial 1,[228, 220, 227, 8, 196],⟨areaIndex (3,5,7),true,(551/3125)⟩⟩,
   .regular ⟨.polynomial 48,[218, 10, 216, 145, 22],⟨areaIndex (4,5,8),true,(47407/500000)⟩⟩, .regular ⟨.polynomial 10,[203, 8, 3, 228, 27, 226, 194],⟨areaIndex (3,5,8),true,(182987/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 221, 206, 10, 30, 223, 193],⟨areaIndex (1,7,9),true,(97027/500000)⟩⟩, .regular ⟨.polynomial 45,[37, 6, 5, 28, 32, 219, 156],⟨areaIndex (1,8,9),true,(103933/500000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 208, 7, 216, 223, 149, 160],⟨areaIndex (2,4,7),true,(27963/200000)⟩⟩, .regular ⟨.polynomial 46,[252, 207, 242, 10, 144, 31, 203],⟨areaIndex (1,3,8),true,(116869/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(116869/1000000)⟩, ⟨areaIndex (2,4,7),true,(27963/200000)⟩, ⟨areaIndex (1,8,9),true,(103933/500000)⟩,
   ⟨areaIndex (1,7,9),true,(97027/500000)⟩, ⟨areaIndex (3,5,8),true,(182987/1000000)⟩, ⟨areaIndex (4,5,8),true,(47407/500000)⟩,
   ⟨areaIndex (3,5,7),true,(551/3125)⟩, ⟨areaIndex (1,2,7),true,(220161/1000000)⟩, ⟨areaIndex (3,8,9),true,(11683/40000)⟩,
   ⟨areaIndex (2,5,9),true,(9859/31250)⟩, ⟨areaIndex (2,3,8),true,(329221/1000000)⟩, ⟨areaIndex (1,5,9),true,(438257/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[219, 220, 224, 215, 15, 210, 197],⟨areaIndex (5,7,9),true,(18783/100000)⟩⟩, .regular ⟨.polynomial 18,[34, 209, 220, 27, 225, 9, 160],⟨areaIndex (4,8,9),true,(3463/20000)⟩⟩,
   .regular ⟨.polynomial 19,[245, 29, 6],⟨areaIndex (0,3,5),true,(40983/100000)⟩⟩, .regular ⟨.polynomial 20,[10, 237, 230],⟨areaIndex (1,2,3),true,(406161/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[238, 7, 219],⟨areaIndex (1,3,9),true,(190027/500000)⟩⟩, .regular ⟨.polynomial 23,[236, 7, 3],⟨areaIndex (1,4,9),true,(14813/31250)⟩⟩,
   .regular ⟨.polynomial 24,[233, 7, 224],⟨areaIndex (2,3,4),true,(65163/200000)⟩⟩, .regular ⟨.polynomial 28,[13, 222, 6],⟨areaIndex (3,5,9),true,(9143/20000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(406161/1000000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(134837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[217, 29, 250, 253, 34, 244, 22],⟨areaIndex (1,7,8),true,(34199/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[214, 238, 245, 18, 2, 170],⟨areaIndex (2,5,7),false,(304743/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(304743/500000)⟩, ⟨areaIndex (1,7,8),true,(34199/250000)⟩, ⟨areaIndex (2,4,5),false,(134837/200000)⟩,
   ⟨areaIndex (1,2,5),true,(406161/1000000)⟩, ⟨areaIndex (3,5,9),true,(9143/20000)⟩, ⟨areaIndex (2,3,4),true,(65163/200000)⟩,
   ⟨areaIndex (1,4,9),true,(14813/31250)⟩, ⟨areaIndex (1,3,9),true,(190027/500000)⟩, ⟨areaIndex (1,2,3),true,(406161/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(40983/100000)⟩, ⟨areaIndex (4,8,9),true,(3463/20000)⟩, ⟨areaIndex (5,7,9),true,(18783/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[213, 31, 243, 12, 263, 9, 253],⟨areaIndex (0,5,8),true,(26781/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[165, 29, 2, 35, 250, 22, 233],⟨areaIndex (2,8,9),true,(129723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[212, 222, 16, 36, 26, 165, 224],⟨areaIndex (4,7,8),true,(33469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[174, 21, 33, 242, 269, 268, 266],⟨areaIndex (0,1,7),true,(127681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[175, 22, 34, 243, 12, 7],⟨areaIndex (1,2,7),true,(110829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[176, 21, 239, 27, 8, 252],⟨areaIndex (1,5,8),true,(28817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 240, 241, 238, 228, 17],⟨areaIndex (7,8,9),true,(106081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 35, 36, 241, 243, 170],⟨areaIndex (4,5,8),true,(94929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[215, 228, 6, 242, 13, 239, 237],⟨areaIndex (3,4,8),true,(147957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[215, 231, 236, 239, 36, 245, 30],⟨areaIndex (2,5,7),true,(402463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[216, 232, 237, 240, 32, 245, 8],⟨areaIndex (2,7,8),true,(143349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[217, 233, 238, 241, 27, 3, 231],⟨areaIndex (5,7,8),true,(21991/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(21991/200000)⟩, ⟨areaIndex (2,7,8),true,(143349/1000000)⟩, ⟨areaIndex (2,5,7),true,(402463/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(147957/1000000)⟩, ⟨areaIndex (4,5,8),true,(94929/1000000)⟩, ⟨areaIndex (7,8,9),true,(106081/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28817/200000)⟩, ⟨areaIndex (1,2,7),true,(110829/500000)⟩, ⟨areaIndex (0,1,7),true,(127681/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(33469/250000)⟩, ⟨areaIndex (2,8,9),true,(129723/1000000)⟩, ⟨areaIndex (0,5,8),true,(26781/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[240, 0],⟨areaIndex (2,3,5),true,(141961/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 259, 252],⟨areaIndex (1,2,3),true,(203829/500000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 257, 5],⟨areaIndex (1,3,4),true,(178913/500000)⟩⟩, .regular ⟨.polynomial 36,[258, 16, 12],⟨areaIndex (1,4,7),true,(45459/125000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 30, 236],⟨areaIndex (1,5,9),true,(444951/1000000)⟩⟩, .regular ⟨.polynomial 39,[256, 6, 245],⟨areaIndex (2,3,8),true,(329349/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[252, 16, 238],⟨areaIndex (2,5,9),true,(315723/1000000)⟩⟩, .regular ⟨.polynomial 41,[247, 246, 12],⟨areaIndex (3,8,9),true,(292081/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 10, 23, 259, 191],⟨areaIndex (1,2,7),true,(27817/125000)⟩⟩, .regular ⟨.polynomial 1,[268, 260, 267, 8, 236],⟨areaIndex (3,5,7),true,(176333/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[258, 10, 256, 185, 22],⟨areaIndex (4,5,8),true,(5937/62500)⟩⟩, .regular ⟨.polynomial 10,[243, 8, 3, 268, 27, 266, 234],⟨areaIndex (3,5,8),true,(183137/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(183137/1000000)⟩, ⟨areaIndex (4,5,8),true,(5937/62500)⟩, ⟨areaIndex (3,5,7),true,(176333/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(27817/125000)⟩, ⟨areaIndex (3,8,9),true,(292081/1000000)⟩, ⟨areaIndex (2,5,9),true,(315723/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(329349/1000000)⟩, ⟨areaIndex (1,5,9),true,(444951/1000000)⟩, ⟨areaIndex (1,4,7),true,(45459/125000)⟩,
   ⟨areaIndex (1,3,4),true,(178913/500000)⟩, ⟨areaIndex (1,2,3),true,(203829/500000)⟩, ⟨areaIndex (2,3,5),true,(141961/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[8, 261, 246, 10, 30, 263, 233],⟨areaIndex (1,7,9),true,(48917/250000)⟩⟩, .regular ⟨.polynomial 45,[37, 6, 5, 28, 32, 259, 196],⟨areaIndex (1,8,9),true,(105223/500000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 248, 7, 256, 263, 189, 200],⟨areaIndex (2,4,7),true,(27971/200000)⟩⟩, .regular ⟨.polynomial 46,[292, 247, 282, 10, 184, 31, 243],⟨areaIndex (1,3,8),true,(117583/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[259, 260, 264, 255, 15, 250, 237],⟨areaIndex (5,7,9),true,(93923/500000)⟩⟩, .regular ⟨.polynomial 18,[34, 249, 260, 27, 265, 9, 200],⟨areaIndex (4,8,9),true,(173187/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[285, 29, 6],⟨areaIndex (0,3,5),true,(205021/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 277, 270],⟨areaIndex (1,2,3),true,(51067/125000)⟩⟩,
   .regular ⟨.polynomial 22,[278, 7, 259],⟨areaIndex (1,3,9),true,(95417/250000)⟩⟩, .regular ⟨.polynomial 23,[276, 7, 3],⟨areaIndex (1,4,9),true,(476633/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[273, 7, 264],⟨areaIndex (2,3,4),true,(65171/200000)⟩⟩, .regular ⟨.polynomial 28,[13, 262, 6],⟨areaIndex (3,5,9),true,(457179/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(457179/1000000)⟩, ⟨areaIndex (2,3,4),true,(65171/200000)⟩, ⟨areaIndex (1,4,9),true,(476633/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(95417/250000)⟩, ⟨areaIndex (1,2,3),true,(51067/125000)⟩, ⟨areaIndex (0,3,5),true,(205021/500000)⟩,
   ⟨areaIndex (4,8,9),true,(173187/1000000)⟩, ⟨areaIndex (5,7,9),true,(93923/500000)⟩, ⟨areaIndex (1,3,8),true,(117583/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(27971/200000)⟩, ⟨areaIndex (1,8,9),true,(105223/500000)⟩, ⟨areaIndex (1,7,9),true,(48917/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(51067/125000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(134829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[257, 29, 290, 293, 34, 284, 22],⟨areaIndex (1,7,8),true,(13697/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[254, 278, 285, 18, 2, 210],⟨areaIndex (2,5,7),false,(38073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[253, 31, 283, 12, 303, 9, 293],⟨areaIndex (0,5,8),true,(33483/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[205, 29, 2, 35, 290, 22, 273],⟨areaIndex (2,8,9),true,(129809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[252, 262, 16, 36, 26, 205, 264],⟨areaIndex (4,7,8),true,(67081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[214, 21, 33, 282, 309, 308, 306],⟨areaIndex (0,1,7),true,(63861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[215, 22, 34, 283, 12, 7],⟨areaIndex (1,2,7),true,(223169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[216, 21, 279, 27, 8, 292],⟨areaIndex (1,5,8),true,(18079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 23, 280, 281, 278, 268, 17],⟨areaIndex (7,8,9),true,(26521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 35, 36, 281, 283, 210],⟨areaIndex (4,5,8),true,(95041/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(95041/1000000)⟩, ⟨areaIndex (7,8,9),true,(26521/250000)⟩, ⟨areaIndex (1,5,8),true,(18079/125000)⟩,
   ⟨areaIndex (1,2,7),true,(223169/1000000)⟩, ⟨areaIndex (0,1,7),true,(63861/500000)⟩, ⟨areaIndex (4,7,8),true,(67081/500000)⟩,
   ⟨areaIndex (2,8,9),true,(129809/1000000)⟩, ⟨areaIndex (0,5,8),true,(33483/250000)⟩, ⟨areaIndex (2,5,7),false,(38073/62500)⟩,
   ⟨areaIndex (1,7,8),true,(13697/100000)⟩, ⟨areaIndex (2,4,5),false,(134829/200000)⟩, ⟨areaIndex (1,2,5),true,(51067/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[255, 268, 6, 282, 13, 279, 277],⟨areaIndex (3,4,8),true,(147963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[255, 271, 276, 279, 36, 285, 30],⟨areaIndex (2,5,7),true,(402629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[256, 272, 277, 280, 32, 285, 8],⟨areaIndex (2,7,8),true,(143389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[257, 273, 278, 281, 27, 3, 271],⟨areaIndex (5,7,8),true,(27501/250000)⟩⟩,
   .regular ⟨.polynomial 34,[280, 0],⟨areaIndex (2,3,5),true,(354927/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 299, 292],⟨areaIndex (1,2,3),true,(409169/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 297, 5],⟨areaIndex (1,3,4),true,(179273/500000)⟩⟩, .regular ⟨.polynomial 36,[298, 16, 12],⟨areaIndex (1,4,7),true,(91033/250000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 30, 276],⟨areaIndex (1,5,9),true,(224039/500000)⟩⟩, .regular ⟨.polynomial 39,[296, 6, 285],⟨areaIndex (2,3,8),true,(329389/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[292, 16, 278],⟨areaIndex (2,5,9),true,(315809/1000000)⟩⟩, .regular ⟨.polynomial 41,[287, 286, 12],⟨areaIndex (3,8,9),true,(73021/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(73021/250000)⟩, ⟨areaIndex (2,5,9),true,(315809/1000000)⟩, ⟨areaIndex (2,3,8),true,(329389/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(224039/500000)⟩, ⟨areaIndex (1,4,7),true,(91033/250000)⟩, ⟨areaIndex (1,3,4),true,(179273/500000)⟩,
   ⟨areaIndex (1,2,3),true,(409169/1000000)⟩, ⟨areaIndex (2,3,5),true,(354927/500000)⟩, ⟨areaIndex (5,7,8),true,(27501/250000)⟩,
   ⟨areaIndex (2,7,8),true,(143389/1000000)⟩, ⟨areaIndex (2,5,7),true,(402629/1000000)⟩, ⟨areaIndex (3,4,8),true,(147963/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[6, 10, 23, 299, 231],⟨areaIndex (1,2,7),true,(55881/250000)⟩⟩, .regular ⟨.polynomial 1,[308, 300, 307, 8, 276],⟨areaIndex (3,5,7),true,(8817/50000)⟩⟩,
   .regular ⟨.polynomial 48,[298, 10, 296, 225, 22],⟨areaIndex (4,5,8),true,(95073/1000000)⟩⟩, .regular ⟨.polynomial 10,[283, 8, 3, 308, 27, 306, 274],⟨areaIndex (3,5,8),true,(183219/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 301, 286, 10, 30, 303, 273],⟨areaIndex (1,7,9),true,(196389/1000000)⟩⟩, .regular ⟨.polynomial 45,[37, 6, 5, 28, 32, 299, 236],⟨areaIndex (1,8,9),true,(105819/500000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 288, 7, 296, 303, 229, 240],⟨areaIndex (2,4,7),true,(139871/1000000)⟩⟩, .regular ⟨.polynomial 46,[332, 287, 322, 10, 224, 31, 283],⟨areaIndex (1,3,8),true,(117917/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[299, 300, 304, 295, 15, 290, 277],⟨areaIndex (5,7,9),true,(187853/1000000)⟩⟩, .regular ⟨.polynomial 19,[324, 28, 5],⟨areaIndex (0,3,5),true,(410151/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 316, 309],⟨areaIndex (1,2,3),true,(102381/250000)⟩⟩, .regular ⟨.polynomial 22,[317, 6, 298],⟨areaIndex (1,3,9),true,(382389/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(382389/1000000)⟩, ⟨areaIndex (1,2,3),true,(102381/250000)⟩, ⟨areaIndex (0,3,5),true,(410151/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(187853/1000000)⟩, ⟨areaIndex (1,3,8),true,(117917/1000000)⟩, ⟨areaIndex (2,4,7),true,(139871/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(105819/500000)⟩, ⟨areaIndex (1,7,9),true,(196389/1000000)⟩, ⟨areaIndex (3,5,8),true,(183219/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(95073/1000000)⟩, ⟨areaIndex (3,5,7),true,(8817/50000)⟩, ⟨areaIndex (1,2,7),true,(55881/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[311, 5, 302],⟨areaIndex (2,3,4),true,(325871/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 300, 4],⟨areaIndex (3,5,9),true,(457193/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(102381/250000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(674129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[295, 27, 328, 331, 32, 322, 20],⟨areaIndex (1,7,8),true,(137041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[292, 316, 323, 16, 2, 248],⟨areaIndex (2,5,7),false,(121807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[291, 29, 321, 10, 341, 8, 331],⟨areaIndex (0,5,8),true,(66973/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[243, 27, 2, 33, 328, 20, 311],⟨areaIndex (2,8,9),true,(64921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[290, 300, 14, 34, 24, 243, 302],⟨areaIndex (4,7,8),true,(134289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[252, 19, 31, 320, 347, 346, 344],⟨areaIndex (0,1,7),true,(15967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[253, 20, 32, 321, 11, 7],⟨areaIndex (1,2,7),true,(223783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[254, 19, 317, 25, 8, 330],⟨areaIndex (1,5,8),true,(144869/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(144869/1000000)⟩, ⟨areaIndex (1,2,7),true,(223783/1000000)⟩, ⟨areaIndex (0,1,7),true,(15967/125000)⟩,
   ⟨areaIndex (4,7,8),true,(134289/1000000)⟩, ⟨areaIndex (2,8,9),true,(64921/500000)⟩, ⟨areaIndex (0,5,8),true,(66973/500000)⟩,
   ⟨areaIndex (2,5,7),false,(121807/200000)⟩, ⟨areaIndex (1,7,8),true,(137041/1000000)⟩, ⟨areaIndex (2,4,5),false,(674129/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(102381/250000)⟩, ⟨areaIndex (3,5,9),true,(457193/1000000)⟩, ⟨areaIndex (2,3,4),true,(325871/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 21, 318, 319, 316, 306, 15],⟨areaIndex (7,8,9),true,(21217/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 33, 34, 319, 321, 248],⟨areaIndex (4,5,8),true,(47547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[293, 306, 6, 320, 13, 317, 315],⟨areaIndex (3,4,8),true,(29593/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[293, 309, 314, 317, 34, 323, 28],⟨areaIndex (2,5,7),true,(100673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[294, 310, 315, 318, 30, 323, 8],⟨areaIndex (2,7,8),true,(71701/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[295, 311, 316, 319, 25, 3, 309],⟨areaIndex (5,7,8),true,(27507/250000)⟩⟩,
   .regular ⟨.polynomial 34,[318, 0],⟨areaIndex (2,3,5),true,(354939/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 337, 330],⟨areaIndex (1,2,3),true,(409783/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 335, 5],⟨areaIndex (1,3,4),true,(179441/500000)⟩⟩, .regular ⟨.polynomial 36,[336, 16, 12],⟨areaIndex (1,4,7),true,(36433/100000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 28, 314],⟨areaIndex (1,5,9),true,(449507/1000000)⟩⟩, .regular ⟨.polynomial 39,[334, 6, 323],⟨areaIndex (2,3,8),true,(164701/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(164701/500000)⟩, ⟨areaIndex (1,5,9),true,(449507/1000000)⟩, ⟨areaIndex (1,4,7),true,(36433/100000)⟩,
   ⟨areaIndex (1,3,4),true,(179441/500000)⟩, ⟨areaIndex (1,2,3),true,(409783/1000000)⟩, ⟨areaIndex (2,3,5),true,(354939/500000)⟩,
   ⟨areaIndex (5,7,8),true,(27507/250000)⟩, ⟨areaIndex (2,7,8),true,(71701/500000)⟩, ⟨areaIndex (2,5,7),true,(100673/250000)⟩,
   ⟨areaIndex (3,4,8),true,(29593/200000)⟩, ⟨areaIndex (4,5,8),true,(47547/500000)⟩, ⟨areaIndex (7,8,9),true,(21217/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 40,[330, 16, 316],⟨areaIndex (2,5,9),true,(157921/500000)⟩⟩, .regular ⟨.polynomial 41,[325, 324, 12],⟨areaIndex (3,8,9),true,(58417/200000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 10, 23, 337, 269],⟨areaIndex (1,2,7),true,(223927/1000000)⟩⟩, .regular ⟨.polynomial 1,[346, 338, 345, 8, 314],⟨areaIndex (3,5,7),true,(176343/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[336, 10, 334, 263, 22],⟨areaIndex (4,5,8),true,(95109/1000000)⟩⟩, .regular ⟨.polynomial 10,[321, 8, 3, 346, 27, 344, 312],⟨areaIndex (3,5,8),true,(183257/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[34, 5, 4, 27, 30, 336, 273],⟨areaIndex (1,8,9),true,(212151/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 325, 6, 333, 340, 266, 277],⟨areaIndex (2,4,7),true,(139877/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[369, 324, 359, 9, 261, 30, 320],⟨areaIndex (1,3,8),true,(118069/1000000)⟩⟩, .regular ⟨.polynomial 17,[336, 337, 341, 332, 14, 327, 314],⟨areaIndex (5,7,9),true,(187857/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[361, 27, 4],⟨areaIndex (0,3,5),true,(410203/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 353, 346],⟨areaIndex (1,2,3),true,(409927/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(409927/1000000)⟩, ⟨areaIndex (0,3,5),true,(410203/1000000)⟩, ⟨areaIndex (5,7,9),true,(187857/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(118069/1000000)⟩, ⟨areaIndex (2,4,7),true,(139877/1000000)⟩, ⟨areaIndex (1,8,9),true,(212151/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(183257/1000000)⟩, ⟨areaIndex (4,5,8),true,(95109/1000000)⟩, ⟨areaIndex (3,5,7),true,(176343/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(223927/1000000)⟩, ⟨areaIndex (3,8,9),true,(58417/200000)⟩, ⟨areaIndex (2,5,9),true,(157921/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[3, 351, 21],⟨areaIndex (1,3,4),true,(179517/500000)⟩⟩, .regular ⟨.polynomial 24,[348, 5, 339],⟨areaIndex (2,3,4),true,(325877/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 337, 4],⟨areaIndex (3,5,9),true,(1143/2500)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(409927/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (2,4,5),false,(674123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[332, 26, 365, 368, 31, 359, 19],⟨areaIndex (1,7,8),true,(137071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[329, 353, 360, 15, 2, 285],⟨areaIndex (2,5,7),false,(608981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[328, 28, 358, 10, 378, 8, 368],⟨areaIndex (0,5,8),true,(133953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[280, 26, 2, 32, 365, 19, 348],⟨areaIndex (2,8,9),true,(2029/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[327, 337, 14, 33, 23, 280, 339],⟨areaIndex (4,7,8),true,(16793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[289, 18, 30, 357, 384, 383, 381],⟨areaIndex (0,1,7),true,(63871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[290, 19, 31, 358, 11, 7],⟨areaIndex (1,2,7),true,(7001/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7001/31250)⟩, ⟨areaIndex (0,1,7),true,(63871/500000)⟩, ⟨areaIndex (4,7,8),true,(16793/125000)⟩,
   ⟨areaIndex (2,8,9),true,(2029/15625)⟩, ⟨areaIndex (0,5,8),true,(133953/1000000)⟩, ⟨areaIndex (2,5,7),false,(608981/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(137071/1000000)⟩, ⟨areaIndex (2,4,5),false,(674123/1000000)⟩, ⟨areaIndex (1,2,5),true,(409927/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1143/2500)⟩, ⟨areaIndex (2,3,4),true,(325877/1000000)⟩, ⟨areaIndex (1,3,4),true,(179517/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[291, 18, 354, 24, 8, 367],⟨areaIndex (1,5,8),true,(144967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 20, 355, 356, 353, 343, 15],⟨areaIndex (7,8,9),true,(53043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 32, 33, 356, 358, 285],⟨areaIndex (4,5,8),true,(47559/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[329, 345, 350, 353, 32, 359, 26],⟨areaIndex (2,5,7),true,(402717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[330, 346, 351, 354, 28, 359, 7],⟨areaIndex (2,7,8),true,(143407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[331, 347, 352, 355, 23, 2, 345],⟨areaIndex (5,7,8),true,(2751/25000)⟩⟩,
   .regular ⟨.polynomial 34,[354, 0],⟨areaIndex (2,3,5),true,(70989/100000)⟩⟩, .regular ⟨.polynomial 35,[7, 373, 366],⟨areaIndex (1,2,3),true,(25627/62500)⟩⟩,
   .regular ⟨.polynomial 36,[371, 14, 10],⟨areaIndex (1,4,7),true,(72883/200000)⟩⟩, .regular ⟨.polynomial 38,[8, 26, 349],⟨areaIndex (1,5,9),true,(225059/500000)⟩⟩,
   .regular ⟨.polynomial 39,[369, 5, 358],⟨areaIndex (2,3,8),true,(329407/1000000)⟩⟩, .regular ⟨.polynomial 40,[365, 14, 351],⟨areaIndex (2,5,9),true,(19741/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(19741/62500)⟩, ⟨areaIndex (2,3,8),true,(329407/1000000)⟩, ⟨areaIndex (1,5,9),true,(225059/500000)⟩,
   ⟨areaIndex (1,4,7),true,(72883/200000)⟩, ⟨areaIndex (1,2,3),true,(25627/62500)⟩, ⟨areaIndex (2,3,5),true,(70989/100000)⟩,
   ⟨areaIndex (5,7,8),true,(2751/25000)⟩, ⟨areaIndex (2,7,8),true,(143407/1000000)⟩, ⟨areaIndex (2,5,7),true,(402717/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47559/500000)⟩, ⟨areaIndex (7,8,9),true,(53043/500000)⟩, ⟨areaIndex (1,5,8),true,(144967/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[360, 359, 10],⟨areaIndex (3,8,9),true,(146043/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 9, 21, 372, 304],⟨areaIndex (1,2,7),true,(22409/100000)⟩⟩,
   .regular ⟨.polynomial 1,[381, 373, 380, 7, 349],⟨areaIndex (3,5,7),true,(35269/200000)⟩⟩, .regular ⟨.polynomial 10,[355, 26, 2, 380, 24, 378, 346],⟨areaIndex (3,5,8),true,(7331/40000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 358, 4, 366, 373, 299, 310],⟨areaIndex (2,4,7),true,(3497/25000)⟩⟩, .regular ⟨.polynomial 46,[402, 357, 392, 7, 294, 26, 353],⟨areaIndex (1,3,8),true,(23627/200000)⟩⟩,
   .regular ⟨.polynomial 17,[369, 370, 374, 365, 11, 360, 347],⟨areaIndex (5,7,9),true,(187859/1000000)⟩⟩, .regular ⟨.polynomial 19,[394, 23, 3],⟨areaIndex (0,3,5),true,(102557/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 386, 379],⟨areaIndex (1,2,3),true,(41009/100000)⟩⟩, .regular ⟨.polynomial 24,[380, 4, 371],⟨areaIndex (2,3,4),true,(8147/25000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 369, 3],⟨areaIndex (3,5,9),true,(114301/250000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(41009/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(41009/100000)⟩, ⟨areaIndex (3,5,9),true,(114301/250000)⟩, ⟨areaIndex (2,3,4),true,(8147/25000)⟩,
   ⟨areaIndex (1,2,3),true,(41009/100000)⟩, ⟨areaIndex (0,3,5),true,(102557/250000)⟩, ⟨areaIndex (5,7,9),true,(187859/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(23627/200000)⟩, ⟨areaIndex (2,4,7),true,(3497/25000)⟩, ⟨areaIndex (3,5,8),true,(7331/40000)⟩,
   ⟨areaIndex (3,5,7),true,(35269/200000)⟩, ⟨areaIndex (1,2,7),true,(22409/100000)⟩, ⟨areaIndex (3,8,9),true,(146043/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[363, 57, 396, 399, 25, 390, 15],⟨areaIndex (1,7,8),true,(34271/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[360, 384, 391, 11, 1, 316],⟨areaIndex (2,5,7),false,(1903/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[359, 59, 389, 8, 409, 6, 399],⟨areaIndex (0,5,8),true,(33489/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[311, 21, 2, 26, 396, 15, 379],⟨areaIndex (2,8,9),true,(64931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[319, 13, 24, 387, 7, 4],⟨areaIndex (1,2,7),true,(56033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 23, 24, 383, 385, 312],⟨areaIndex (4,5,8),true,(95129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[357, 370, 2, 384, 8, 381, 379],⟨areaIndex (3,4,8),true,(73983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[357, 373, 378, 381, 24, 387, 19],⟨areaIndex (2,5,7),true,(402729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[358, 374, 379, 382, 21, 387, 4],⟨areaIndex (2,7,8),true,(143409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[359, 375, 380, 383, 17, 3, 373],⟨areaIndex (5,7,8),true,(22009/200000)⟩⟩,
   .regular ⟨.polynomial 34,[382, 0],⟨areaIndex (2,3,5),true,(141979/200000)⟩⟩, .regular ⟨.polynomial 35,[6, 401, 394],⟨areaIndex (1,2,3),true,(102533/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(102533/250000)⟩, ⟨areaIndex (2,3,5),true,(141979/200000)⟩, ⟨areaIndex (5,7,8),true,(22009/200000)⟩,
   ⟨areaIndex (2,7,8),true,(143409/1000000)⟩, ⟨areaIndex (2,5,7),true,(402729/1000000)⟩, ⟨areaIndex (3,4,8),true,(73983/500000)⟩,
   ⟨areaIndex (4,5,8),true,(95129/1000000)⟩, ⟨areaIndex (1,2,7),true,(56033/250000)⟩, ⟨areaIndex (2,8,9),true,(64931/500000)⟩,
   ⟨areaIndex (0,5,8),true,(33489/250000)⟩, ⟨areaIndex (2,5,7),false,(1903/3125)⟩, ⟨areaIndex (1,7,8),true,(34271/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[18, 399, 5],⟨areaIndex (1,3,4),true,(359101/1000000)⟩⟩, .regular ⟨.polynomial 39,[396, 4, 385],⟨areaIndex (2,3,8),true,(329409/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 6, 14, 397, 329],⟨areaIndex (1,2,7),true,(224157/1000000)⟩⟩, .regular ⟨.polynomial 10,[379, 2, 26, 404, 16, 402, 370],⟨areaIndex (3,5,8),true,(91641/500000)⟩⟩,
   .regular ⟨.polynomial 17,[391, 392, 396, 387, 5, 382, 369],⟨areaIndex (5,7,9),true,(9393/50000)⟩⟩, .regular ⟨.polynomial 19,[416, 14, 1],⟨areaIndex (0,3,5),true,(205119/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 408, 401],⟨areaIndex (1,2,3),true,(410157/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 390, 2],⟨areaIndex (3,5,9),true,(91441/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (1,2,5),true,(410157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[336, 30, 13, 404, 2, 0],⟨areaIndex (1,2,7),true,(112087/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(112087/500000)⟩, ⟨areaIndex (1,2,5),true,(410157/1000000)⟩, ⟨areaIndex (3,5,9),true,(91441/200000)⟩,
   ⟨areaIndex (1,2,3),true,(410157/1000000)⟩, ⟨areaIndex (0,3,5),true,(205119/500000)⟩, ⟨areaIndex (5,7,9),true,(9393/50000)⟩,
   ⟨areaIndex (3,5,8),true,(91641/500000)⟩, ⟨areaIndex (1,2,7),true,(224157/1000000)⟩, ⟨areaIndex (2,3,8),true,(329409/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(359101/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(205119/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(410157/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112087/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(329409/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(91441/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphStage1
