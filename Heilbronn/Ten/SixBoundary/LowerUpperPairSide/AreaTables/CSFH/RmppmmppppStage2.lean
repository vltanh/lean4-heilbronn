module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpppp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((68877/500000),(375287/1000000)), ((107857/1000000),(340949/1000000)), ((274701/500000),(12216/15625)), ((355177/500000),(907/1000)), ((208749/500000),(143259/250000)), ((762467/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9156/15625),(777149/1000000)), ((176299/1000000),(84761/200000)), ((1653/8000),(357321/1000000)), ((122191/200000),(837707/1000000)), ((890769/1000000),(1)), ((489681/1000000),(686327/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(9998338137/15625000000)⟩, ⟨areaIndex (4,5,7),false,(104098779893/200000000000)⟩, ⟨areaIndex (2,5,9),false,(413833713227/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(8455113697/15625000000)⟩, ⟨areaIndex (2,4,5),false,(155657510001/250000000000)⟩, ⟨areaIndex (2,3,5),false,(474452807/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(35639683/62500000)⟩, ⟨areaIndex (1,5,9),false,(966168171239/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(143259/250000)⟩,
   ⟨areaIndex (1,3,5),false,(989969299/1000000000)⟩, ⟨areaIndex (1,2,9),false,(462561749209/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(673967/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(611288069/1000000000)⟩, ⟨areaIndex (0,5,9),false,(431123/500000)⟩, ⟨areaIndex (0,4,5),false,(61762249857/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(431123/500000)⟩, ⟨areaIndex (0,2,9),false,(1932704803/3125000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(65478925077/500000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93447003991/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(208749/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(102935151941/250000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(11276934467/15625000000)⟩,
   ⟨areaIndex (1,8,9),true,(38388765279/125000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(586175853209/1000000000000)⟩,
   ⟨areaIndex (1,5,7),true,(30867508637/125000000000)⟩, ⟨areaIndex (1,4,5),true,(343948044347/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(744699124763/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(448548091/1000000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(378237856857/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(42283657743/125000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(80005577333/250000000000)⟩,
   ⟨areaIndex (0,2,5),true,(5317936659/25000000000)⟩, ⟨areaIndex (0,2,4),true,(7810939743/15625000000)⟩, ⟨areaIndex (0,2,3),true,(1130853963/2500000000)⟩,
   ⟨areaIndex (0,1,9),true,(32132956653/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(75255643157/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(997564591/5000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) true false
      [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12])] (9998338137/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (104098779893/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (413833713227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (8455113697/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (155657510001/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474452807/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (35639683/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (966168171239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (143259/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989969299/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (462561749209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (673967/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (611288069/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (431123/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (61762249857/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (431123/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1932704803/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (65478925077/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (93447003991/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (208749/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (102935151941/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (11276934467/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (38388765279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (586175853209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (30867508637/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (343948044347/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (744699124763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (448548091/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (378237856857/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (42283657743/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (80005577333/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (5317936659/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7810939743/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (1130853963/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (32132956653/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (75255643157/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (997564591/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,5,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 4 5 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 3 4 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 8 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 8 2 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 8 2 3 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 0 1 2 3

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 1 2 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (5,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(5,7,9),(4,5,7)]), ((-1023/1000),[(5,7,9)]), ((1023/1000),[(4,7,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,5,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (5,7,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 3 4 5 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 3 4 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 0 1 2 4

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 2 3 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,2,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,3,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,4,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,5,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def terms65 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (0,4,5) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,3,5) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,4,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 4 2 3 5 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 5 1 3 8 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 9 0 2 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 8 9 2 3 4 5

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,2,4,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .fan (1,5,9) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (3,5,7) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 5 8 0 1 7 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (2,5,8,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (0,2,9) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (0,3,5) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (2,5,9) 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,1,7,8,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 3 1 5 7 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 3 8 0 1 2 5

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 8 0 2 3 5

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 4 8 0 2 5 9

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 4 8 0 3 5 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 5 9 0 1 3 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .fan (1,2,3) 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 0 8 1 2 3 5

def clause109 : Clause := [(relation109.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   clause65_holds S hbox hs,
   clause66_holds S hbox hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[37, 33, 27],⟨areaIndex (2,3,4),true,(186447/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 38, 34],⟨areaIndex (3,4,7),false,(76847/200000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 39, 33],⟨areaIndex (3,5,7),false,(381453/500000)⟩⟩, .regular ⟨.polynomial 2,[48, 43, 47, 45, 10],⟨areaIndex (1,3,7),true,(95451/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[65, 36, 59, 51, 20],⟨areaIndex (1,2,4),true,(267467/1000000)⟩⟩, .regular ⟨.polynomial 4,[66, 35, 59, 52, 21],⟨areaIndex (1,2,5),true,(100159/500000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 39, 61, 43, 12],⟨areaIndex (0,2,7),true,(155301/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 36, 54, 40, 10],⟨areaIndex (1,2,7),true,(93917/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 37, 41, 38, 11],⟨areaIndex (2,5,7),true,(7641/40000)⟩⟩, .regular ⟨.polynomial 8,[65, 34, 62, 44, 15],⟨areaIndex (0,3,9),true,(25193/200000)⟩⟩,
   .regular ⟨.polynomial 9,[56, 33, 6, 35, 8],⟨areaIndex (1,3,9),true,(131669/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 36, 46, 39, 17],⟨areaIndex (3,5,9),true,(132873/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(132873/1000000)⟩, ⟨areaIndex (1,3,9),true,(131669/1000000)⟩, ⟨areaIndex (0,3,9),true,(25193/200000)⟩,
   ⟨areaIndex (2,5,7),true,(7641/40000)⟩, ⟨areaIndex (1,2,7),true,(93917/1000000)⟩, ⟨areaIndex (0,2,7),true,(155301/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(100159/500000)⟩, ⟨areaIndex (1,2,4),true,(267467/1000000)⟩, ⟨areaIndex (1,3,7),true,(95451/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(381453/500000)⟩, ⟨areaIndex (3,4,7),false,(76847/200000)⟩, ⟨areaIndex (2,3,4),true,(186447/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 33, 62, 46, 26],⟨areaIndex (2,4,8),true,(86337/500000)⟩⟩, .regular ⟨.polynomial 12,[64, 34, 63, 35, 27],⟨areaIndex (4,7,8),true,(116183/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 31, 55, 33, 14],⟨areaIndex (1,5,8),true,(60541/500000)⟩⟩, .regular ⟨.polynomial 14,[53, 34, 6, 39, 12],⟨areaIndex (2,5,8),true,(55633/500000)⟩⟩,
   .regular ⟨.polynomial 15,[54, 33, 0, 4, 18],⟨areaIndex (3,5,8),true,(49479/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 34, 47, 36, 17],⟨areaIndex (2,5,8),true,(64313/500000)⟩⟩,
   .regular ⟨.polynomial 17,[53, 38, 48, 43, 21],⟨areaIndex (3,5,9),true,(7089/50000)⟩⟩, .regular ⟨.polynomial 18,[38, 68, 36, 70, 37, 69, 33],⟨areaIndex (7,8,9),true,(11711/62500)⟩⟩,
   .regular ⟨.polynomial 19,[41, 55, 37, 19, 40, 56, 25],⟨areaIndex (4,8,9),true,(20497/200000)⟩⟩, .regular ⟨.polynomial 20,[71, 51, 0, 75, 70, 3, 25],⟨areaIndex (0,8,9),true,(216811/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[45, 16, 62, 60, 11, 13, 24],⟨areaIndex (1,3,7),true,(133993/1000000)⟩⟩, .regular ⟨.polynomial 22,[83, 44, 68, 73, 81, 49, 38],⟨areaIndex (1,4,8),true,(111871/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(111871/1000000)⟩, ⟨areaIndex (1,3,7),true,(133993/1000000)⟩, ⟨areaIndex (0,8,9),true,(216811/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(20497/200000)⟩, ⟨areaIndex (7,8,9),true,(11711/62500)⟩, ⟨areaIndex (3,5,9),true,(7089/50000)⟩,
   ⟨areaIndex (2,5,8),true,(64313/500000)⟩, ⟨areaIndex (3,5,8),true,(49479/500000)⟩, ⟨areaIndex (2,5,8),true,(55633/500000)⟩,
   ⟨areaIndex (1,5,8),true,(60541/500000)⟩, ⟨areaIndex (4,7,8),true,(116183/1000000)⟩, ⟨areaIndex (2,4,8),true,(86337/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[23, 43, 57, 7, 61, 45, 22],⟨areaIndex (2,5,8),true,(34179/250000)⟩⟩, .regular ⟨.polynomial 24,[24, 42, 50, 0, 60, 46, 28],⟨areaIndex (3,5,8),true,(51783/500000)⟩⟩,
   .regular ⟨.polynomial 25,[87, 49, 82, 66, 86, 55, 38],⟨areaIndex (0,7,9),true,(2833/25000)⟩⟩, .regular ⟨.polynomial 26,[26, 67, 73, 56, 22, 50, 39],⟨areaIndex (4,7,9),true,(5177/31250)⟩⟩,
   .regular ⟨.polynomial 27,[76, 6, 45],⟨areaIndex (0,5,9),true,(402811/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 6, 66],⟨areaIndex (1,2,3),true,(32091/100000)⟩⟩,
   .regular ⟨.polynomial 29,[63, 59, 2],⟨areaIndex (2,4,9),true,(21979/62500)⟩⟩, .regular ⟨.polynomial 30,[22, 33, 60],⟨areaIndex (5,7,9),false,(543643/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[53, 18, 51],⟨areaIndex (4,5,7),true,(302183/1000000)⟩⟩, .regular ⟨.polynomial 32,[52, 50, 13],⟨areaIndex (5,7,9),true,(5834/15625)⟩⟩,
   .support 33 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [0, 35] ⟨areaIndex (4,7,9),true,(36681/200000)⟩, .support 34 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [2, 3] ⟨areaIndex (4,5,9),true,(35399/250000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(35399/250000)⟩, ⟨areaIndex (4,7,9),true,(36681/200000)⟩, ⟨areaIndex (5,7,9),true,(5834/15625)⟩,
   ⟨areaIndex (4,5,7),true,(302183/1000000)⟩, ⟨areaIndex (5,7,9),false,(543643/1000000)⟩, ⟨areaIndex (2,4,9),true,(21979/62500)⟩,
   ⟨areaIndex (1,2,3),true,(32091/100000)⟩, ⟨areaIndex (0,5,9),true,(402811/1000000)⟩, ⟨areaIndex (4,7,9),true,(5177/31250)⟩,
   ⟨areaIndex (0,7,9),true,(2833/25000)⟩, ⟨areaIndex (3,5,8),true,(51783/500000)⟩, ⟨areaIndex (2,5,8),true,(34179/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[6],⟨areaIndex (1,2,5),true,(32091/100000)⟩⟩, .regular ⟨.polynomial 36,[89],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 37,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[53, 60, 87, 89, 99, 85, 84],⟨areaIndex (1,3,8),true,(174501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[54, 61, 88, 90, 98, 48],⟨areaIndex (1,5,8),false,(42477/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[55, 62, 89, 91, 97, 40, 79],⟨areaIndex (2,3,8),true,(90701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[56, 63, 90, 92, 35, 75, 33],⟨areaIndex (2,7,8),true,(15397/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[57, 64, 91, 93, 33, 68, 24],⟨areaIndex (3,8,9),true,(54193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[57, 61, 22, 92, 97, 72, 69],⟨areaIndex (3,4,8),true,(58743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[57, 82, 22, 37, 21, 32, 0],⟨areaIndex (4,7,8),true,(126061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[56, 75, 86, 38, 106, 102, 36],⟨areaIndex (0,3,7),true,(206371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[57, 76, 87, 39, 93, 46, 72],⟨areaIndex (3,4,7),true,(110379/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(110379/500000)⟩, ⟨areaIndex (0,3,7),true,(206371/1000000)⟩, ⟨areaIndex (4,7,8),true,(126061/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(58743/500000)⟩, ⟨areaIndex (3,8,9),true,(54193/500000)⟩, ⟨areaIndex (2,7,8),true,(15397/125000)⟩,
   ⟨areaIndex (2,3,8),true,(90701/200000)⟩, ⟨areaIndex (1,5,8),false,(42477/125000)⟩, ⟨areaIndex (1,3,8),true,(174501/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(32091/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[58, 77, 88, 40, 8, 6, 4],⟨areaIndex (3,7,8),true,(4523/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[58, 23, 34, 9, 89, 72, 15],⟨areaIndex (7,8,9),true,(191843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[57, 67, 89, 35, 96, 78, 75],⟨areaIndex (3,4,8),true,(127223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[57, 3, 84, 88, 14, 96, 94],⟨areaIndex (1,5,7),true,(393783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[58, 4, 85, 89, 13, 80],⟨areaIndex (3,5,7),false,(595987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[59, 5, 86, 90, 56, 78],⟨areaIndex (4,7,9),false,(69891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[60, 6, 87, 91, 56, 35, 18],⟨areaIndex (5,7,9),false,(255741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[58, 20, 84, 88, 17, 107, 26],⟨areaIndex (0,5,7),true,(150139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[1, 6, 73, 75, 0, 27],⟨areaIndex (0,5,8),true,(63919/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[2, 7, 74, 76, 61, 90, 26],⟨areaIndex (2,4,8),false,(315361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[3, 8, 75, 77, 49, 88],⟨areaIndex (2,5,8),true,(160919/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 78],⟨areaIndex (2,3,5),true,(361513/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(361513/500000)⟩, ⟨areaIndex (2,5,8),true,(160919/1000000)⟩, ⟨areaIndex (2,4,8),false,(315361/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(63919/500000)⟩, ⟨areaIndex (0,5,7),true,(150139/500000)⟩, ⟨areaIndex (5,7,9),false,(255741/500000)⟩,
   ⟨areaIndex (4,7,9),false,(69891/200000)⟩, ⟨areaIndex (3,5,7),false,(595987/1000000)⟩, ⟨areaIndex (1,5,7),true,(393783/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127223/1000000)⟩, ⟨areaIndex (7,8,9),true,(191843/1000000)⟩, ⟨areaIndex (3,7,8),true,(4523/20000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[17, 79],⟨areaIndex (2,5,9),true,(361513/500000)⟩⟩, .regular ⟨.polynomial 40,[54, 14, 98],⟨areaIndex (0,2,3),true,(28417/62500)⟩⟩,
   .regular ⟨.polynomial 41,[5, 40, 79],⟨areaIndex (0,5,9),true,(437649/1000000)⟩⟩, .regular ⟨.polynomial 0,[100, 96, 15],⟨areaIndex (2,3,4),true,(203379/500000)⟩⟩,
   .regular ⟨.polynomial 42,[51, 5, 85],⟨areaIndex (2,4,5),true,(426593/1000000)⟩⟩, .regular ⟨.polynomial 43,[86, 19, 84],⟨areaIndex (4,5,7),true,(312061/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[85, 83, 16],⟨areaIndex (5,7,9),true,(377843/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 100, 122, 104, 73],⟨areaIndex (0,2,7),true,(155681/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[105, 7, 103, 59, 29],⟨areaIndex (2,7,9),true,(46861/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 0, 102, 8, 72],⟨areaIndex (2,5,7),true,(99073/500000)⟩⟩,
   .regular ⟨.polynomial 46,[115, 93, 47, 51, 17],⟨areaIndex (1,3,9),true,(148081/1000000)⟩⟩, .regular ⟨.polynomial 47,[126, 20, 121, 7, 13],⟨areaIndex (0,3,4),true,(160811/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(160811/500000)⟩, ⟨areaIndex (1,3,9),true,(148081/1000000)⟩, ⟨areaIndex (2,5,7),true,(99073/500000)⟩,
   ⟨areaIndex (2,7,9),true,(46861/500000)⟩, ⟨areaIndex (0,2,7),true,(155681/1000000)⟩, ⟨areaIndex (5,7,9),true,(377843/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(312061/1000000)⟩, ⟨areaIndex (2,4,5),true,(426593/1000000)⟩, ⟨areaIndex (2,3,4),true,(203379/500000)⟩,
   ⟨areaIndex (0,5,9),true,(437649/1000000)⟩, ⟨areaIndex (0,2,3),true,(28417/62500)⟩, ⟨areaIndex (2,5,9),true,(361513/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[127, 93, 122, 7, 86],⟨areaIndex (2,4,8),true,(87193/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 90, 10, 92, 18],⟨areaIndex (0,5,8),true,(134173/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 55, 119, 13, 35],⟨areaIndex (1,5,9),true,(643809/1000000)⟩⟩, .regular ⟨.polynomial 13,[23, 92, 0, 94, 20],⟨areaIndex (1,5,8),true,(188659/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 93, 15, 95, 21],⟨areaIndex (2,5,8),true,(167491/1000000)⟩⟩, .regular ⟨.polynomial 50,[25, 8, 117, 7, 22],⟨areaIndex (1,2,7),true,(108183/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[127, 101, 51, 103, 24],⟨areaIndex (0,3,9),true,(130817/1000000)⟩⟩, .regular ⟨.polynomial 17,[114, 43, 18, 104, 82],⟨areaIndex (3,5,9),true,(37149/250000)⟩⟩,
   .regular ⟨.polynomial 18,[99, 129, 97, 131, 13, 130, 94],⟨areaIndex (7,8,9),true,(10299/50000)⟩⟩, .regular ⟨.polynomial 52,[15, 116, 14, 17, 45, 118, 42],⟨areaIndex (4,7,9),true,(43193/200000)⟩⟩,
   .regular ⟨.polynomial 19,[103, 117, 99, 18, 46, 40, 43],⟨areaIndex (4,8,9),true,(122041/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 6, 32, 45, 133, 23, 87],⟨areaIndex (0,3,8),true,(125761/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(125761/500000)⟩, ⟨areaIndex (4,8,9),true,(122041/1000000)⟩, ⟨areaIndex (4,7,9),true,(43193/200000)⟩,
   ⟨areaIndex (7,8,9),true,(10299/50000)⟩, ⟨areaIndex (3,5,9),true,(37149/250000)⟩, ⟨areaIndex (0,3,9),true,(130817/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(108183/1000000)⟩, ⟨areaIndex (2,5,8),true,(167491/1000000)⟩, ⟨areaIndex (1,5,8),true,(188659/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(643809/1000000)⟩, ⟨areaIndex (0,5,8),true,(134173/1000000)⟩, ⟨areaIndex (2,4,8),true,(87193/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[134, 23, 1, 46, 133, 7, 88],⟨areaIndex (0,8,9),true,(26443/100000)⟩⟩, .regular ⟨.polynomial 21,[108, 48, 125, 25, 14, 15, 87],⟨areaIndex (1,3,7),true,(152751/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[146, 107, 131, 136, 144, 35, 101],⟨areaIndex (1,4,8),true,(57781/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 14, 26, 36, 122, 108, 48],⟨areaIndex (4,8,9),true,(139523/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 105, 113, 11, 123, 109, 91],⟨areaIndex (3,5,8),true,(4587/40000)⟩⟩, .regular ⟨.polynomial 55,[150, 7, 144, 129, 148, 20, 100],⟨areaIndex (0,7,9),true,(119711/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 23, 118, 21, 25, 113, 51],⟨areaIndex (4,7,9),true,(557/2500)⟩⟩, .regular ⟨.polynomial 57,[23, 44, 128],⟨areaIndex (0,2,3),true,(113763/250000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 2, 23],⟨areaIndex (0,2,9),true,(184557/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 19, 4],⟨areaIndex (0,3,5),true,(50037/100000)⟩⟩,
   .regular ⟨.polynomial 60,[144, 20, 115],⟨areaIndex (0,4,5),true,(320173/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 10, 112],⟨areaIndex (0,5,9),true,(491603/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(491603/1000000)⟩, ⟨areaIndex (0,4,5),true,(320173/1000000)⟩, ⟨areaIndex (0,3,5),true,(50037/100000)⟩,
   ⟨areaIndex (0,2,9),true,(184557/500000)⟩, ⟨areaIndex (0,2,3),true,(113763/250000)⟩, ⟨areaIndex (4,7,9),true,(557/2500)⟩,
   ⟨areaIndex (0,7,9),true,(119711/1000000)⟩, ⟨areaIndex (3,5,8),true,(4587/40000)⟩, ⟨areaIndex (4,8,9),true,(139523/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(57781/500000)⟩, ⟨areaIndex (1,3,7),true,(152751/1000000)⟩, ⟨areaIndex (0,8,9),true,(26443/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[18, 10, 133],⟨areaIndex (1,2,3),true,(176967/500000)⟩⟩, .regular ⟨.polynomial 61,[10, 21, 118],⟨areaIndex (1,4,5),true,(397221/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[56, 21, 9],⟨areaIndex (2,3,5),true,(735671/1000000)⟩⟩, .regular ⟨.polynomial 63,[26, 22, 120],⟨areaIndex (2,4,5),true,(434877/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[133, 31, 9],⟨areaIndex (2,4,9),true,(204761/500000)⟩⟩, .regular ⟨.polynomial 64,[12, 52, 120],⟨areaIndex (3,5,7),true,(17353/40000)⟩⟩,
   .regular ⟨.polynomial 32,[121, 119, 21],⟨areaIndex (5,7,9),true,(19599/50000)⟩⟩, .regular ⟨.polynomial 65,[2],⟨areaIndex (2,4,5),false,(295239/500000)⟩⟩,
   .regular ⟨.polynomial 66,[43],⟨areaIndex (4,5,9),false,(138487/500000)⟩⟩, .support 34 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [39, 50] ⟨areaIndex (4,5,9),true,(31207/200000)⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (1,2,5),true,(176967/500000)⟩⟩, .regular ⟨.polynomial 36,[12],⟨areaIndex (0,2,5),true,(320173/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(320173/1000000)⟩, ⟨areaIndex (1,2,5),true,(176967/500000)⟩, ⟨areaIndex (4,5,9),true,(31207/200000)⟩,
   ⟨areaIndex (4,5,9),false,(138487/500000)⟩, ⟨areaIndex (2,4,5),false,(295239/500000)⟩, ⟨areaIndex (5,7,9),true,(19599/50000)⟩,
   ⟨areaIndex (3,5,7),true,(17353/40000)⟩, ⟨areaIndex (2,4,9),true,(204761/500000)⟩, ⟨areaIndex (2,4,5),true,(434877/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(735671/1000000)⟩, ⟨areaIndex (1,4,5),true,(397221/1000000)⟩, ⟨areaIndex (1,2,3),true,(176967/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 67,[8],⟨areaIndex (2,3,4),false,(565123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[123, 130, 35, 159, 169, 155, 154],⟨areaIndex (1,3,8),true,(184877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[124, 131, 36, 160, 18, 46, 11],⟨areaIndex (2,3,8),true,(119439/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[125, 132, 37, 161, 166, 11],⟨areaIndex (2,4,8),true,(35189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[126, 133, 38, 162, 44, 145, 42],⟨areaIndex (2,7,8),true,(31147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[127, 134, 39, 163, 20, 12, 52],⟨areaIndex (2,8,9),true,(4467/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[128, 135, 40, 164, 67, 66, 12],⟨areaIndex (3,7,8),true,(253089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[125, 46, 155, 37, 175, 23, 36],⟨areaIndex (0,3,7),true,(52481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[126, 47, 156, 38, 162, 52, 141],⟨areaIndex (3,4,7),true,(228121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[127, 48, 157, 39, 30, 5, 29],⟨areaIndex (4,7,8),true,(66653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[126, 139, 42, 31, 47, 143, 38],⟨areaIndex (3,8,9),true,(113151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 2, 152, 156, 27, 174],⟨areaIndex (0,2,7),true,(4911/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4911/31250)⟩, ⟨areaIndex (3,8,9),true,(113151/1000000)⟩, ⟨areaIndex (4,7,8),true,(66653/500000)⟩,
   ⟨areaIndex (3,4,7),true,(228121/1000000)⟩, ⟨areaIndex (0,3,7),true,(52481/250000)⟩, ⟨areaIndex (3,7,8),true,(253089/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(4467/10000)⟩, ⟨areaIndex (2,7,8),true,(31147/250000)⟩, ⟨areaIndex (2,4,8),true,(35189/200000)⟩,
   ⟨areaIndex (2,3,8),true,(119439/250000)⟩, ⟨areaIndex (1,3,8),true,(184877/500000)⟩, ⟨areaIndex (2,3,4),false,(565123/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[11, 3, 153, 157, 12, 26, 25],⟨areaIndex (0,5,7),true,(349827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 4, 154, 158, 14, 166, 23],⟨areaIndex (1,5,7),true,(106341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 5, 155, 159, 83, 150],⟨areaIndex (3,5,7),false,(593173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[14, 6, 156, 160, 126, 148],⟨areaIndex (4,7,9),false,(347721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[15, 7, 157, 161, 126, 44, 18],⟨areaIndex (5,7,9),false,(126281/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[86, 23, 55, 162, 160, 64],⟨areaIndex (2,7,9),true,(94453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[129, 35, 0, 159, 26, 65],⟨areaIndex (2,5,7),true,(25021/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[130, 36, 1, 160, 23, 22],⟨areaIndex (4,5,7),false,(108383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[130, 25, 2, 1, 64, 156, 153],⟨areaIndex (3,4,7),true,(120797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[131, 146, 15, 52, 65, 157, 154],⟨areaIndex (3,4,8),true,(25651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 149, 15, 41, 175, 8],⟨areaIndex (1,5,8),true,(19899/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 150, 13, 152, 186, 23, 11],⟨areaIndex (0,2,8),true,(70201/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(70201/250000)⟩, ⟨areaIndex (1,5,8),true,(19899/100000)⟩, ⟨areaIndex (3,4,8),true,(25651/200000)⟩,
   ⟨areaIndex (3,4,7),true,(120797/500000)⟩, ⟨areaIndex (4,5,7),false,(108383/250000)⟩, ⟨areaIndex (2,5,7),true,(25021/125000)⟩,
   ⟨areaIndex (2,7,9),true,(94453/1000000)⟩, ⟨areaIndex (5,7,9),false,(126281/250000)⟩, ⟨areaIndex (4,7,9),false,(347721/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(593173/1000000)⟩, ⟨areaIndex (1,5,7),true,(106341/250000)⟩, ⟨areaIndex (0,5,7),true,(349827/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[7, 51, 149, 151, 11, 36],⟨areaIndex (0,5,8),true,(77459/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 52, 150, 152, 29, 166, 32],⟨areaIndex (2,4,8),false,(17533/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 53, 151, 153, 7, 73],⟨areaIndex (2,5,8),true,(42493/250000)⟩⟩, .regular ⟨.polynomial 39,[22, 154],⟨areaIndex (2,5,9),true,(362219/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 20, 173],⟨areaIndex (0,2,3),true,(115019/250000)⟩⟩, .regular ⟨.polynomial 68,[187, 4, 158],⟨areaIndex (0,4,5),true,(170459/500000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 53, 155],⟨areaIndex (0,5,9),true,(128087/250000)⟩⟩, .regular ⟨.polynomial 0,[176, 172, 10],⟨areaIndex (2,3,4),true,(213797/500000)⟩⟩,
   .regular ⟨.polynomial 69,[29, 5, 51],⟨areaIndex (2,3,5),true,(762403/1000000)⟩⟩, .regular ⟨.polynomial 42,[29, 6, 162],⟨areaIndex (2,4,5),true,(438917/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[175, 16, 51],⟨areaIndex (2,4,9),true,(410253/1000000)⟩⟩, .regular ⟨.polynomial 43,[164, 25, 162],⟨areaIndex (4,5,7),true,(159653/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(159653/500000)⟩, ⟨areaIndex (2,4,9),true,(410253/1000000)⟩, ⟨areaIndex (2,4,5),true,(438917/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(762403/1000000)⟩, ⟨areaIndex (2,3,4),true,(213797/500000)⟩, ⟨areaIndex (0,5,9),true,(128087/250000)⟩,
   ⟨areaIndex (0,4,5),true,(170459/500000)⟩, ⟨areaIndex (0,2,3),true,(115019/250000)⟩, ⟨areaIndex (2,5,9),true,(362219/500000)⟩,
   ⟨areaIndex (2,5,8),true,(42493/250000)⟩, ⟨areaIndex (2,4,8),false,(17533/62500)⟩, ⟨areaIndex (0,5,8),true,(77459/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[7, 177, 199, 181, 35],⟨areaIndex (0,2,7),true,(157979/1000000)⟩⟩, .regular ⟨.polynomial 45,[182, 9, 180, 18, 106],⟨areaIndex (2,7,9),true,(18961/200000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 0, 179, 10, 149],⟨areaIndex (2,5,7),true,(100701/500000)⟩⟩, .regular ⟨.polynomial 46,[192, 170, 61, 67, 24],⟨areaIndex (1,3,9),true,(77511/500000)⟩⟩,
   .regular ⟨.polynomial 47,[203, 18, 198, 8, 14],⟨areaIndex (0,3,4),true,(74061/200000)⟩⟩, .regular ⟨.polynomial 71,[204, 61, 199, 6, 15],⟨areaIndex (0,4,9),true,(76927/200000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 167, 11, 169, 25],⟨areaIndex (0,5,8),true,(158737/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 168, 15, 170, 26],⟨areaIndex (2,5,8),true,(170459/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[66, 5, 30, 189, 29],⟨areaIndex (1,2,7),true,(59277/500000)⟩⟩, .regular ⟨.polynomial 51,[3, 176, 63, 178, 29],⟨areaIndex (0,3,9),true,(13489/100000)⟩⟩,
   .regular ⟨.polynomial 17,[189, 48, 18, 179, 157],⟨areaIndex (3,5,9),true,(151321/1000000)⟩⟩, .regular ⟨.polynomial 73,[0, 210, 19, 6, 190, 17, 116],⟨areaIndex (0,4,9),true,(414127/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(414127/1000000)⟩, ⟨areaIndex (3,5,9),true,(151321/1000000)⟩, ⟨areaIndex (0,3,9),true,(13489/100000)⟩,
   ⟨areaIndex (1,2,7),true,(59277/500000)⟩, ⟨areaIndex (2,5,8),true,(170459/1000000)⟩, ⟨areaIndex (0,5,8),true,(158737/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(76927/200000)⟩, ⟨areaIndex (0,3,4),true,(74061/200000)⟩, ⟨areaIndex (1,3,9),true,(77511/500000)⟩,
   ⟨areaIndex (2,5,7),true,(100701/500000)⟩, ⟨areaIndex (2,7,9),true,(18961/200000)⟩, ⟨areaIndex (0,2,7),true,(157979/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[175, 0, 173, 207, 53, 206, 170],⟨areaIndex (7,8,9),true,(53849/250000)⟩⟩, .regular ⟨.polynomial 52,[13, 192, 54, 17, 51, 194, 118],⟨areaIndex (4,7,9),true,(233533/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 6, 28, 50, 208, 17, 54],⟨areaIndex (0,3,8),true,(7413/25000)⟩⟩, .regular ⟨.polynomial 20,[209, 23, 71, 51, 3, 7, 55],⟨areaIndex (0,8,9),true,(309301/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[183, 53, 200, 19, 12, 13, 162],⟨areaIndex (1,3,7),true,(81579/500000)⟩⟩, .regular ⟨.polynomial 74,[51, 25, 42, 54, 13, 9, 122],⟨areaIndex (1,8,9),true,(184309/500000)⟩⟩,
   .regular ⟨.polynomial 22,[222, 183, 207, 212, 220, 32, 177],⟨areaIndex (1,4,8),true,(115673/1000000)⟩⟩, .regular ⟨.polynomial 24,[23, 180, 188, 11, 198, 184, 166],⟨areaIndex (3,5,8),true,(59383/500000)⟩⟩,
   .regular ⟨.polynomial 75,[219, 181, 214, 28, 32, 58, 177],⟨areaIndex (2,4,8),true,(182869/1000000)⟩⟩, .regular ⟨.polynomial 75,[220, 182, 215, 29, 33, 59, 31],⟨areaIndex (0,5,9),true,(281039/500000)⟩⟩,
   .regular ⟨.polynomial 55,[227, 8, 221, 206, 225, 20, 177],⟨areaIndex (0,7,9),true,(122377/1000000)⟩⟩, .regular ⟨.polynomial 56,[27, 64, 195, 21, 25, 190, 128],⟨areaIndex (4,7,9),true,(239519/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(239519/1000000)⟩, ⟨areaIndex (0,7,9),true,(122377/1000000)⟩, ⟨areaIndex (0,5,9),true,(281039/500000)⟩,
   ⟨areaIndex (2,4,8),true,(182869/1000000)⟩, ⟨areaIndex (3,5,8),true,(59383/500000)⟩, ⟨areaIndex (1,4,8),true,(115673/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(184309/500000)⟩, ⟨areaIndex (1,3,7),true,(81579/500000)⟩, ⟨areaIndex (0,8,9),true,(309301/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(7413/25000)⟩, ⟨areaIndex (4,7,9),true,(233533/1000000)⟩, ⟨areaIndex (7,8,9),true,(53849/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 76,[28, 185, 196, 54, 26, 49, 129],⟨areaIndex (4,8,9),true,(72201/500000)⟩⟩, .regular ⟨.polynomial 57,[24, 53, 206],⟨areaIndex (0,2,3),true,(460903/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[225, 220, 36],⟨areaIndex (0,2,8),true,(78093/250000)⟩⟩, .regular ⟨.polynomial 58,[26, 4, 25],⟨areaIndex (0,2,9),true,(375161/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 21, 8],⟨areaIndex (0,3,5),true,(574023/1000000)⟩⟩, .regular ⟨.polynomial 60,[223, 22, 194],⟨areaIndex (0,4,5),true,(344737/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 13, 211],⟨areaIndex (1,2,3),true,(46839/125000)⟩⟩, .regular ⟨.polynomial 61,[12, 44, 196],⟨areaIndex (1,4,5),true,(407663/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[65, 24, 12],⟨areaIndex (2,3,5),true,(766981/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 25, 198],⟨areaIndex (2,4,5),true,(55791/125000)⟩⟩,
   .regular ⟨.polynomial 29,[211, 32, 10],⟨areaIndex (2,4,9),true,(106831/250000)⟩⟩, .regular ⟨.polynomial 64,[15, 64, 198],⟨areaIndex (3,5,7),true,(92971/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(92971/200000)⟩, ⟨areaIndex (2,4,9),true,(106831/250000)⟩, ⟨areaIndex (2,4,5),true,(55791/125000)⟩,
   ⟨areaIndex (2,3,5),true,(766981/1000000)⟩, ⟨areaIndex (1,4,5),true,(407663/1000000)⟩, ⟨areaIndex (1,2,3),true,(46839/125000)⟩,
   ⟨areaIndex (0,4,5),true,(344737/1000000)⟩, ⟨areaIndex (0,3,5),true,(574023/1000000)⟩, ⟨areaIndex (0,2,9),true,(375161/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(78093/250000)⟩, ⟨areaIndex (0,2,3),true,(460903/1000000)⟩, ⟨areaIndex (4,8,9),true,(72201/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[199, 197, 23],⟨areaIndex (5,7,9),true,(100349/250000)⟩⟩, .support 34 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [37, 56] ⟨areaIndex (4,5,9),true,(161643/1000000)⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (1,2,5),true,(46839/125000)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (0,2,5),true,(344737/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[44],⟨areaIndex (2,4,5),false,(286203/500000)⟩⟩, .regular ⟨.polynomial 67,[7],⟨areaIndex (2,3,4),false,(69209/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[200, 207, 35, 236, 16, 46, 9],⟨areaIndex (2,3,8),true,(497743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[201, 208, 36, 237, 42, 220, 40],⟨areaIndex (2,7,8),true,(62817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[202, 209, 37, 238, 16, 9, 52],⟨areaIndex (2,8,9),true,(22883/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[203, 210, 38, 239, 73, 60, 9],⟨areaIndex (3,7,8),true,(134041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[200, 44, 230, 37, 250, 20, 36],⟨areaIndex (0,3,7),true,(213681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[201, 45, 231, 38, 28, 26, 22],⟨areaIndex (4,7,8),true,(68273/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(68273/500000)⟩, ⟨areaIndex (0,3,7),true,(213681/1000000)⟩, ⟨areaIndex (3,7,8),true,(134041/500000)⟩,
   ⟨areaIndex (2,8,9),true,(22883/50000)⟩, ⟨areaIndex (2,7,8),true,(62817/500000)⟩, ⟨areaIndex (2,3,8),true,(497743/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(69209/125000)⟩, ⟨areaIndex (2,4,5),false,(286203/500000)⟩, ⟨areaIndex (0,2,5),true,(344737/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(46839/125000)⟩, ⟨areaIndex (4,5,9),true,(161643/1000000)⟩, ⟨areaIndex (5,7,9),true,(100349/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[200, 213, 61, 29, 44, 217, 37],⟨areaIndex (3,8,9),true,(57419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 64, 226, 230, 254, 253, 252],⟨areaIndex (0,1,7),true,(120551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 65, 227, 231, 24, 249],⟨areaIndex (0,2,7),true,(32277/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 66, 228, 232, 11, 22, 21],⟨areaIndex (0,5,7),true,(1533/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 67, 229, 233, 13, 241, 20],⟨areaIndex (1,5,7),true,(442393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 68, 230, 234, 20, 19],⟨areaIndex (2,5,7),true,(101899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 69, 231, 235, 159, 226],⟨areaIndex (3,5,7),false,(586683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[13, 70, 232, 236, 202, 224],⟨areaIndex (4,7,9),false,(343721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[14, 71, 233, 237, 202, 45, 18],⟨areaIndex (5,7,9),false,(248527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[162, 21, 3, 238, 236, 65],⟨areaIndex (2,7,9),true,(95177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[204, 21, 0, 4, 62, 230, 227],⟨areaIndex (3,4,7),true,(63817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[205, 220, 14, 51, 63, 231, 228],⟨areaIndex (3,4,8),true,(32649/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(32649/250000)⟩, ⟨areaIndex (3,4,7),true,(63817/250000)⟩, ⟨areaIndex (2,7,9),true,(95177/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(248527/500000)⟩, ⟨areaIndex (4,7,9),false,(343721/1000000)⟩, ⟨areaIndex (3,5,7),false,(586683/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(101899/500000)⟩, ⟨areaIndex (1,5,7),true,(442393/1000000)⟩, ⟨areaIndex (0,5,7),true,(1533/4000)⟩,
   ⟨areaIndex (0,2,7),true,(32277/200000)⟩, ⟨areaIndex (0,1,7),true,(120551/1000000)⟩, ⟨areaIndex (3,8,9),true,(57419/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 223, 14, 40, 249, 7],⟨areaIndex (1,5,8),true,(51901/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[4, 48, 222, 224, 9, 39],⟨areaIndex (0,5,8),true,(176873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[5, 49, 223, 225, 21, 239, 27],⟨areaIndex (2,4,8),false,(32607/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 50, 224, 226, 9, 71],⟨areaIndex (2,5,8),true,(6947/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,7, false⟩,[7, 51, 225, 227, 9, 231],⟨areaIndex (3,7,8),false,(349743/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 228],⟨areaIndex (2,5,9),true,(181371/250000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 19, 247],⟨areaIndex (0,2,3),true,(234033/500000)⟩⟩, .regular ⟨.polynomial 68,[261, 5, 232],⟨areaIndex (0,4,5),true,(362873/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 52, 229],⟨areaIndex (0,5,9),true,(289587/500000)⟩⟩, .regular ⟨.polynomial 78,[8, 51, 230],⟨areaIndex (1,5,9),true,(334611/500000)⟩⟩,
   .regular ⟨.polynomial 0,[251, 247, 11],⟨areaIndex (2,3,4),true,(110317/250000)⟩⟩, .regular ⟨.polynomial 69,[28, 7, 51],⟨areaIndex (2,3,5),true,(98773/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(98773/125000)⟩, ⟨areaIndex (2,3,4),true,(110317/250000)⟩, ⟨areaIndex (1,5,9),true,(334611/500000)⟩,
   ⟨areaIndex (0,5,9),true,(289587/500000)⟩, ⟨areaIndex (0,4,5),true,(362873/1000000)⟩, ⟨areaIndex (0,2,3),true,(234033/500000)⟩,
   ⟨areaIndex (2,5,9),true,(181371/250000)⟩, ⟨areaIndex (3,7,8),false,(349743/1000000)⟩, ⟨areaIndex (2,5,8),true,(6947/40000)⟩,
   ⟨areaIndex (2,4,8),false,(32607/125000)⟩, ⟨areaIndex (0,5,8),true,(176873/1000000)⟩, ⟨areaIndex (1,5,8),true,(51901/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[51, 8, 237],⟨areaIndex (2,4,5),true,(56193/125000)⟩⟩, .regular ⟨.polynomial 70,[250, 15, 49],⟨areaIndex (2,4,9),true,(26731/62500)⟩⟩,
   .regular ⟨.polynomial 79,[54, 28, 237],⟨areaIndex (3,5,7),true,(59981/125000)⟩⟩, .regular ⟨.polynomial 43,[240, 27, 238],⟨areaIndex (4,5,7),true,(161273/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 253, 275, 257, 34],⟨areaIndex (0,2,7),true,(40647/250000)⟩⟩, .regular ⟨.polynomial 80,[5, 254, 258, 4, 35],⟨areaIndex (2,5,7),true,(52059/250000)⟩⟩,
   .regular ⟨.polynomial 46,[267, 245, 61, 67, 23],⟨areaIndex (1,3,9),true,(160131/1000000)⟩⟩, .regular ⟨.polynomial 47,[278, 19, 273, 8, 16],⟨areaIndex (0,3,4),true,(50949/125000)⟩⟩,
   .regular ⟨.polynomial 81,[279, 4, 12, 257, 39],⟨areaIndex (0,4,7),true,(170323/500000)⟩⟩, .regular ⟨.polynomial 71,[280, 56, 275, 7, 18],⟨areaIndex (0,4,9),true,(429211/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 243, 13, 245, 25],⟨areaIndex (0,5,8),true,(180071/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 244, 13, 246, 26],⟨areaIndex (1,5,8),true,(41597/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(41597/200000)⟩, ⟨areaIndex (0,5,8),true,(180071/1000000)⟩, ⟨areaIndex (0,4,9),true,(429211/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(170323/500000)⟩, ⟨areaIndex (0,3,4),true,(50949/125000)⟩, ⟨areaIndex (1,3,9),true,(160131/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(52059/250000)⟩, ⟨areaIndex (0,2,7),true,(40647/250000)⟩, ⟨areaIndex (4,5,7),true,(161273/500000)⟩,
   ⟨areaIndex (3,5,7),true,(59981/125000)⟩, ⟨areaIndex (2,4,9),true,(26731/62500)⟩, ⟨areaIndex (2,4,5),true,(56193/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[12, 245, 20, 73, 230],⟨areaIndex (3,5,8),true,(6027/50000)⟩⟩, .regular ⟨.polynomial 72,[68, 7, 32, 266, 30],⟨areaIndex (1,2,7),true,(64019/500000)⟩⟩,
   .regular ⟨.polynomial 82,[33, 253, 270, 11, 29],⟨areaIndex (1,3,7),true,(172553/1000000)⟩⟩, .regular ⟨.polynomial 83,[268, 50, 9, 254, 32],⟨areaIndex (2,7,9),true,(96637/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[61, 28, 282, 45, 25],⟨areaIndex (0,3,8),true,(333841/1000000)⟩⟩, .regular ⟨.polynomial 85,[46, 252, 45, 4, 24],⟨areaIndex (2,5,8),true,(87827/500000)⟩⟩,
   .regular ⟨.polynomial 86,[291, 53, 21, 274, 241],⟨areaIndex (0,7,9),true,(122497/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 258, 0, 260, 35],⟨areaIndex (0,3,9),true,(74637/500000)⟩⟩,
   .regular ⟨.polynomial 17,[271, 54, 26, 261, 239],⟨areaIndex (3,5,9),true,(9529/62500)⟩⟩, .regular ⟨.polynomial 73,[0, 292, 27, 13, 272, 25, 198],⟨areaIndex (0,4,9),true,(22363/50000)⟩⟩,
   .regular ⟨.polynomial 18,[257, 0, 255, 13, 57, 288, 252],⟨areaIndex (7,8,9),true,(55963/250000)⟩⟩, .regular ⟨.polynomial 20,[289, 29, 70, 55, 1, 5, 54],⟨areaIndex (0,8,9),true,(42761/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(42761/125000)⟩, ⟨areaIndex (7,8,9),true,(55963/250000)⟩, ⟨areaIndex (0,4,9),true,(22363/50000)⟩,
   ⟨areaIndex (3,5,9),true,(9529/62500)⟩, ⟨areaIndex (0,3,9),true,(74637/500000)⟩, ⟨areaIndex (0,7,9),true,(122497/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(87827/500000)⟩, ⟨areaIndex (0,3,8),true,(333841/1000000)⟩, ⟨areaIndex (2,7,9),true,(96637/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(172553/1000000)⟩, ⟨areaIndex (1,2,7),true,(64019/500000)⟩, ⟨areaIndex (3,5,8),true,(6027/50000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[300, 261, 285, 290, 298, 36, 255],⟨areaIndex (1,4,8),true,(57963/500000)⟩⟩, .regular ⟨.polynomial 87,[47, 258, 281, 14, 298, 260, 200],⟨areaIndex (0,7,9),true,(126243/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 259, 267, 8, 277, 263, 245],⟨areaIndex (3,5,8),true,(122009/1000000)⟩⟩, .regular ⟨.polynomial 75,[298, 260, 293, 33, 72, 61, 256],⟨areaIndex (2,4,8),true,(95363/500000)⟩⟩,
   .regular ⟨.polynomial 75,[299, 261, 294, 34, 73, 62, 37],⟨areaIndex (0,5,9),true,(630437/1000000)⟩⟩, .regular ⟨.polynomial 56,[30, 64, 273, 13, 28, 268, 206],⟨areaIndex (4,7,9),true,(251287/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[31, 263, 274, 57, 29, 53, 207],⟨areaIndex (4,8,9),true,(14909/100000)⟩⟩, .regular ⟨.polynomial 57,[26, 56, 284],⟨areaIndex (0,2,3),true,(469269/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[303, 298, 41],⟨areaIndex (0,2,8),true,(83011/250000)⟩⟩, .regular ⟨.polynomial 58,[28, 7, 17],⟨areaIndex (0,2,9),true,(96367/250000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 23, 7],⟨areaIndex (0,3,5),true,(635921/1000000)⟩⟩, .regular ⟨.polynomial 60,[301, 24, 272],⟨areaIndex (0,4,5),true,(366071/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(366071/1000000)⟩, ⟨areaIndex (0,3,5),true,(635921/1000000)⟩, ⟨areaIndex (0,2,9),true,(96367/250000)⟩,
   ⟨areaIndex (0,2,8),true,(83011/250000)⟩, ⟨areaIndex (0,2,3),true,(469269/1000000)⟩, ⟨areaIndex (4,8,9),true,(14909/100000)⟩,
   ⟨areaIndex (4,7,9),true,(251287/1000000)⟩, ⟨areaIndex (0,5,9),true,(630437/1000000)⟩, ⟨areaIndex (2,4,8),true,(95363/500000)⟩,
   ⟨areaIndex (3,5,8),true,(122009/1000000)⟩, ⟨areaIndex (0,7,9),true,(126243/1000000)⟩, ⟨areaIndex (1,4,8),true,(57963/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[22, 21, 289],⟨areaIndex (1,2,3),true,(393591/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 25, 274],⟨areaIndex (1,4,5),true,(416911/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[67, 20, 11],⟨areaIndex (2,3,5),true,(397703/500000)⟩⟩, .regular ⟨.polynomial 63,[11, 21, 276],⟨areaIndex (2,4,5),true,(22969/50000)⟩⟩,
   .regular ⟨.polynomial 29,[289, 24, 10],⟨areaIndex (2,4,9),true,(110231/250000)⟩⟩, .regular ⟨.polynomial 88,[23, 68, 274],⟨areaIndex (2,5,9),true,(363157/500000)⟩⟩,
   .regular ⟨.polynomial 64,[15, 68, 277],⟨areaIndex (3,5,7),true,(483091/1000000)⟩⟩, .regular ⟨.polynomial 32,[278, 276, 20],⟨areaIndex (5,7,9),true,(102463/250000)⟩⟩,
   .regular ⟨.polynomial 65,[4],⟨areaIndex (2,4,9),false,(27031/50000)⟩⟩, .support 34 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [41, 60] ⟨areaIndex (4,5,9),true,(165827/1000000)⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (1,2,5),true,(393591/1000000)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (0,2,5),true,(366071/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(366071/1000000)⟩, ⟨areaIndex (1,2,5),true,(393591/1000000)⟩, ⟨areaIndex (4,5,9),true,(165827/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(27031/50000)⟩, ⟨areaIndex (5,7,9),true,(102463/250000)⟩, ⟨areaIndex (3,5,7),true,(483091/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(363157/500000)⟩, ⟨areaIndex (2,4,9),true,(110231/250000)⟩, ⟨areaIndex (2,4,5),true,(22969/50000)⟩,
   ⟨areaIndex (2,3,5),true,(397703/500000)⟩, ⟨areaIndex (1,4,5),true,(416911/1000000)⟩, ⟨areaIndex (1,2,3),true,(393591/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 67,[49],⟨areaIndex (2,4,5),false,(139683/250000)⟩⟩, .regular ⟨.polynomial 67,[9],⟨areaIndex (2,3,4),false,(27031/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[280, 287, 39, 316, 326, 312, 311],⟨areaIndex (1,3,8),true,(49111/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[281, 288, 40, 317, 19, 52, 12],⟨areaIndex (2,3,8),true,(256597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[282, 289, 41, 318, 47, 301, 46],⟨areaIndex (2,7,8),true,(127787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[283, 290, 42, 319, 19, 12, 11],⟨areaIndex (2,8,9),true,(469833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[284, 291, 43, 320, 79, 67, 11],⟨areaIndex (3,7,8),true,(55909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[285, 292, 44, 321, 29, 25, 11],⟨areaIndex (7,8,9),true,(45039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[282, 40, 312, 42, 332, 24, 36],⟨areaIndex (0,3,7),true,(112053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[283, 41, 313, 43, 32, 29, 26],⟨areaIndex (4,7,8),true,(8759/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[282, 295, 46, 33, 51, 299, 37],⟨areaIndex (3,8,9),true,(28981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 72, 308, 312, 336, 335, 334],⟨areaIndex (0,1,7),true,(1894/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1894/15625)⟩, ⟨areaIndex (3,8,9),true,(28981/250000)⟩, ⟨areaIndex (4,7,8),true,(8759/62500)⟩,
   ⟨areaIndex (0,3,7),true,(112053/500000)⟩, ⟨areaIndex (7,8,9),true,(45039/200000)⟩, ⟨areaIndex (3,7,8),true,(55909/200000)⟩,
   ⟨areaIndex (2,8,9),true,(469833/1000000)⟩, ⟨areaIndex (2,7,8),true,(127787/1000000)⟩, ⟨areaIndex (2,3,8),true,(256597/500000)⟩,
   ⟨areaIndex (1,3,8),true,(49111/125000)⟩, ⟨areaIndex (2,3,4),false,(27031/50000)⟩, ⟨areaIndex (2,4,5),false,(139683/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 73, 309, 313, 28, 331],⟨areaIndex (0,2,7),true,(166721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[11, 74, 310, 314, 13, 26, 25],⟨areaIndex (0,5,7),true,(412491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 75, 311, 315, 15, 323, 24],⟨areaIndex (1,5,7),true,(458001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 76, 312, 316, 24, 23],⟨areaIndex (2,5,7),true,(107927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 77, 313, 317, 241, 308],⟨areaIndex (3,5,7),false,(578949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[15, 78, 314, 318, 20, 306],⟨areaIndex (4,7,9),false,(169311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[16, 79, 315, 319, 284, 45, 20],⟨areaIndex (5,7,9),false,(122039/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[22, 37, 51, 316, 22],⟨areaIndex (2,7,9),false,(196333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[286, 24, 52, 4, 69, 312, 309],⟨areaIndex (3,4,7),true,(132729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[287, 302, 15, 51, 70, 313, 310],⟨areaIndex (3,4,8),true,(33033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[3, 14, 303, 305, 8, 41],⟨areaIndex (0,5,8),true,(198691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,3, true⟩,[4, 15, 304, 306, 296, 56, 64],⟨areaIndex (1,3,8),false,(109877/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(109877/200000)⟩, ⟨areaIndex (0,5,8),true,(198691/1000000)⟩, ⟨areaIndex (3,4,8),true,(33033/250000)⟩,
   ⟨areaIndex (3,4,7),true,(132729/500000)⟩, ⟨areaIndex (2,7,9),false,(196333/1000000)⟩, ⟨areaIndex (5,7,9),false,(122039/250000)⟩,
   ⟨areaIndex (4,7,9),false,(169311/500000)⟩, ⟨areaIndex (3,5,7),false,(578949/1000000)⟩, ⟨areaIndex (2,5,7),true,(107927/500000)⟩,
   ⟨areaIndex (1,5,7),true,(458001/1000000)⟩, ⟨areaIndex (0,5,7),true,(412491/1000000)⟩, ⟨areaIndex (0,2,7),true,(166721/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[5, 16, 305, 307, 23, 321, 31],⟨areaIndex (2,4,8),false,(122061/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 17, 306, 308, 9, 31],⟨areaIndex (2,5,8),true,(35899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, true⟩,[7, 18, 307, 309, 292, 6],⟨areaIndex (2,8,9),false,(549709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,7, false⟩,[8, 19, 308, 310, 10, 314],⟨areaIndex (3,7,8),false,(340637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[9, 20, 309, 311, 72, 30],⟨areaIndex (4,5,8),true,(93041/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 20, 330],⟨areaIndex (0,2,3),true,(483827/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[17, 52, 62],⟨areaIndex (0,2,9),true,(389601/1000000)⟩⟩, .regular ⟨.polynomial 90,[62, 8, 52],⟨areaIndex (0,3,5),true,(654541/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[346, 9, 3],⟨areaIndex (0,4,5),true,(96183/250000)⟩⟩, .regular ⟨.polynomial 41,[10, 57, 314],⟨areaIndex (0,5,9),true,(633779/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[335, 331, 13],⟨areaIndex (2,3,4),true,(225729/500000)⟩⟩, .regular ⟨.polynomial 69,[31, 9, 56],⟨areaIndex (2,3,5),true,(407349/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(407349/500000)⟩, ⟨areaIndex (2,3,4),true,(225729/500000)⟩, ⟨areaIndex (0,5,9),true,(633779/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(96183/250000)⟩, ⟨areaIndex (0,3,5),true,(654541/1000000)⟩, ⟨areaIndex (0,2,9),true,(389601/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(483827/1000000)⟩, ⟨areaIndex (4,5,8),true,(93041/1000000)⟩, ⟨areaIndex (3,7,8),false,(340637/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(549709/1000000)⟩, ⟨areaIndex (2,5,8),true,(35899/200000)⟩, ⟨areaIndex (2,4,8),false,(122061/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 42,[56, 10, 7],⟨areaIndex (2,4,5),true,(231631/500000)⟩⟩, .regular ⟨.polynomial 91,[11, 31, 318],⟨areaIndex (2,5,9),true,(92791/125000)⟩⟩,
   .regular ⟨.polynomial 79,[59, 31, 321],⟨areaIndex (3,5,7),true,(247277/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 29, 322],⟨areaIndex (4,5,7),true,(65237/200000)⟩⟩,
   .regular ⟨.polynomial 44,[323, 321, 32],⟨areaIndex (5,7,9),true,(82239/200000)⟩⟩, .regular ⟨.polynomial 5,[11, 338, 360, 342, 39],⟨areaIndex (0,2,7),true,(6769/40000)⟩⟩,
   .regular ⟨.polynomial 80,[6, 339, 343, 5, 40],⟨areaIndex (2,5,7),true,(687/3125)⟩⟩, .regular ⟨.polynomial 92,[34, 32, 74, 330, 15],⟨areaIndex (0,3,9),true,(167411/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[77, 33, 41, 331, 16],⟨areaIndex (1,3,9),true,(165987/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 334, 344, 337, 43],⟨areaIndex (3,5,9),true,(78073/500000)⟩⟩,
   .regular ⟨.polynomial 47,[365, 24, 360, 11, 21],⟨areaIndex (0,3,4),true,(442559/1000000)⟩⟩, .regular ⟨.polynomial 81,[366, 7, 14, 344, 46],⟨areaIndex (0,4,7),true,(355877/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(355877/1000000)⟩, ⟨areaIndex (0,3,4),true,(442559/1000000)⟩, ⟨areaIndex (3,5,9),true,(78073/500000)⟩,
   ⟨areaIndex (1,3,9),true,(165987/1000000)⟩, ⟨areaIndex (0,3,9),true,(167411/1000000)⟩, ⟨areaIndex (2,5,7),true,(687/3125)⟩,
   ⟨areaIndex (0,2,7),true,(6769/40000)⟩, ⟨areaIndex (5,7,9),true,(82239/200000)⟩, ⟨areaIndex (4,5,7),true,(65237/200000)⟩,
   ⟨areaIndex (3,5,7),true,(247277/500000)⟩, ⟨areaIndex (2,5,9),true,(92791/125000)⟩, ⟨areaIndex (2,4,5),true,(231631/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[34, 329, 14, 331, 29],⟨areaIndex (0,5,8),true,(199327/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 330, 23, 3, 315],⟨areaIndex (3,5,8),true,(25081/200000)⟩⟩,
   .regular ⟨.polynomial 94,[10, 331, 52, 333, 31],⟨areaIndex (4,5,8),true,(46867/500000)⟩⟩, .regular ⟨.polynomial 72,[84, 8, 36, 352, 34],⟨areaIndex (1,2,7),true,(139093/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[37, 339, 356, 13, 33],⟨areaIndex (1,3,7),true,(181473/1000000)⟩⟩, .regular ⟨.polynomial 83,[354, 12, 10, 340, 36],⟨areaIndex (2,7,9),true,(50683/500000)⟩⟩,
   .regular ⟨.polynomial 84,[69, 32, 368, 50, 29],⟨areaIndex (0,3,8),true,(15009/40000)⟩⟩, .regular ⟨.polynomial 85,[51, 338, 50, 5, 27],⟨areaIndex (2,5,8),true,(37431/200000)⟩⟩,
   .regular ⟨.polynomial 95,[52, 337, 0, 45, 29],⟨areaIndex (3,5,8),true,(12629/100000)⟩⟩, .regular ⟨.polynomial 96,[346, 16, 344, 59, 39],⟨areaIndex (3,5,9),true,(79237/500000)⟩⟩,
   .regular ⟨.polynomial 97,[43, 14, 17, 382, 362, 26, 329],⟨areaIndex (0,3,7),true,(113637/500000)⟩⟩, .regular ⟨.polynomial 73,[1, 378, 21, 12, 358, 26, 284],⟨areaIndex (0,4,9),true,(244501/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(244501/500000)⟩, ⟨areaIndex (0,3,7),true,(113637/500000)⟩, ⟨areaIndex (3,5,9),true,(79237/500000)⟩,
   ⟨areaIndex (3,5,8),true,(12629/100000)⟩, ⟨areaIndex (2,5,8),true,(37431/200000)⟩, ⟨areaIndex (0,3,8),true,(15009/40000)⟩,
   ⟨areaIndex (2,7,9),true,(50683/500000)⟩, ⟨areaIndex (1,3,7),true,(181473/1000000)⟩, ⟨areaIndex (1,2,7),true,(139093/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(46867/500000)⟩, ⟨areaIndex (3,5,8),true,(25081/200000)⟩, ⟨areaIndex (0,5,8),true,(199327/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 18,[343, 0, 341, 12, 19, 374, 338],⟨areaIndex (7,8,9),true,(11821/50000)⟩⟩, .regular ⟨.polynomial 19,[10, 360, 342, 26, 63, 57, 286],⟨areaIndex (4,8,9),true,(149729/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[387, 5, 63, 7, 384, 58, 38],⟨areaIndex (0,2,5),true,(377071/1000000)⟩⟩, .regular ⟨.polynomial 99,[33, 12, 27, 377, 0, 41, 342],⟨areaIndex (2,4,8),true,(793/4000)⟩⟩,
   .regular ⟨.polynomial 100,[1, 2, 26, 378, 33, 13, 39],⟨areaIndex (0,5,9),true,(663659/1000000)⟩⟩, .regular ⟨.polynomial 101,[26, 379, 51, 43, 6, 14, 344],⟨areaIndex (4,7,8),true,(141259/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[54, 347, 370, 17, 387, 349, 289],⟨areaIndex (0,7,9),true,(26339/200000)⟩⟩, .regular ⟨.polynomial 102,[391, 26, 14, 2, 55, 9, 338],⟨areaIndex (0,3,7),true,(229447/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 27, 360, 14, 31, 355, 293],⟨areaIndex (4,7,9),true,(131283/500000)⟩⟩, .regular ⟨.polynomial 57,[27, 1, 370],⟨areaIndex (0,2,3),true,(61459/125000)⟩⟩,
   .regular ⟨.polynomial 58,[28, 3, 16],⟨areaIndex (0,2,9),true,(201143/500000)⟩⟩, .regular ⟨.polynomial 28,[19, 18, 372],⟨areaIndex (1,2,3),true,(206783/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(206783/500000)⟩, ⟨areaIndex (0,2,9),true,(201143/500000)⟩, ⟨areaIndex (0,2,3),true,(61459/125000)⟩,
   ⟨areaIndex (4,7,9),true,(131283/500000)⟩, ⟨areaIndex (0,3,7),true,(229447/1000000)⟩, ⟨areaIndex (0,7,9),true,(26339/200000)⟩,
   ⟨areaIndex (4,7,8),true,(141259/1000000)⟩, ⟨areaIndex (0,5,9),true,(663659/1000000)⟩, ⟨areaIndex (2,4,8),true,(793/4000)⟩,
   ⟨areaIndex (0,2,5),true,(377071/1000000)⟩, ⟨areaIndex (4,8,9),true,(149729/1000000)⟩, ⟨areaIndex (7,8,9),true,(11821/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 62,[68, 16, 15],⟨areaIndex (2,3,5),true,(826639/1000000)⟩⟩, .regular ⟨.polynomial 63,[9, 17, 22],⟨areaIndex (2,4,5),true,(479139/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[371, 20, 5],⟨areaIndex (2,4,9),true,(114233/250000)⟩⟩, .regular ⟨.polynomial 88,[19, 69, 356],⟨areaIndex (2,5,9),true,(187497/250000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 69, 359],⟨areaIndex (3,5,7),true,(99767/200000)⟩⟩, .regular ⟨.polynomial 31,[26, 11, 360],⟨areaIndex (4,5,7),true,(327993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[361, 359, 17],⟨areaIndex (5,7,9),true,(21121/50000)⟩⟩, .regular ⟨.polynomial 65,[4],⟨areaIndex (2,4,5),false,(135767/250000)⟩⟩,
   .support 34 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [2, 61] ⟨areaIndex (4,5,9),true,(171481/1000000)⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (1,2,5),true,(206783/500000)⟩⟩,
   .regular ⟨.polynomial 67,[8],⟨areaIndex (2,3,4),false,(520861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[362, 26, 34, 28, 16, 370, 4],⟨areaIndex (7,8,9),true,(242021/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(242021/1000000)⟩, ⟨areaIndex (2,3,4),false,(520861/1000000)⟩, ⟨areaIndex (1,2,5),true,(206783/500000)⟩,
   ⟨areaIndex (4,5,9),true,(171481/1000000)⟩, ⟨areaIndex (2,4,5),false,(135767/250000)⟩, ⟨areaIndex (5,7,9),true,(21121/50000)⟩,
   ⟨areaIndex (4,5,7),true,(327993/1000000)⟩, ⟨areaIndex (3,5,7),true,(99767/200000)⟩, ⟨areaIndex (2,5,9),true,(187497/250000)⟩,
   ⟨areaIndex (2,4,9),true,(114233/250000)⟩, ⟨areaIndex (2,4,5),true,(479139/1000000)⟩, ⟨areaIndex (2,3,5),true,(826639/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[362, 33, 35, 398, 14, 49, 11],⟨areaIndex (2,3,8),true,(66213/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[363, 34, 36, 399, 43, 382, 42],⟨areaIndex (2,7,8),true,(65667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[364, 35, 37, 400, 15, 11, 10],⟨areaIndex (2,8,9),true,(30611/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[365, 36, 38, 401, 19, 66, 10],⟨areaIndex (3,7,8),true,(294679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[362, 34, 392, 36, 412, 18, 44],⟨areaIndex (0,3,7),true,(239639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 68, 386, 390, 414, 413, 412],⟨areaIndex (0,1,7),true,(61143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 69, 387, 391, 17, 16],⟨areaIndex (2,5,7),true,(233147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[8, 70, 388, 392, 8],⟨areaIndex (3,4,7),false,(334861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 71, 389, 393, 317, 384],⟨areaIndex (3,5,7),false,(113301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 72, 390, 394, 359, 35, 12],⟨areaIndex (5,7,9),false,(473193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[319, 17, 3, 395, 22, 12],⟨areaIndex (1,2,7),true,(148713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[361, 376, 8, 39, 60, 387, 384],⟨areaIndex (3,4,8),true,(133277/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(133277/1000000)⟩, ⟨areaIndex (1,2,7),true,(148713/1000000)⟩, ⟨areaIndex (5,7,9),false,(473193/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(113301/200000)⟩, ⟨areaIndex (3,4,7),false,(334861/1000000)⟩, ⟨areaIndex (2,5,7),true,(233147/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61143/500000)⟩, ⟨areaIndex (0,3,7),true,(239639/1000000)⟩, ⟨areaIndex (3,7,8),true,(294679/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(30611/62500)⟩, ⟨areaIndex (2,7,8),true,(65667/500000)⟩, ⟨areaIndex (2,3,8),true,(66213/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[362, 377, 9, 40, 23, 38],⟨areaIndex (3,5,8),true,(128719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 380, 9, 0, 421, 419, 7],⟨areaIndex (0,1,8),true,(117139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,3, true⟩,[4, 14, 379, 381, 377, 9, 54],⟨areaIndex (0,3,8),false,(443319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,3, true⟩,[5, 15, 380, 382, 372, 46, 54],⟨areaIndex (1,3,8),false,(10651/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 16, 381, 383, 20, 397, 25],⟨areaIndex (2,4,8),false,(2769/12500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 17, 382, 384, 10, 25],⟨areaIndex (2,5,8),true,(96611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,5, false⟩,[8, 18, 383, 385, 25, 44],⟨areaIndex (3,5,8),true,(25837/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,7, false⟩,[9, 19, 384, 386, 10, 390],⟨areaIndex (3,7,8),false,(325549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[10, 20, 385, 387, 26, 23],⟨areaIndex (4,5,8),true,(19633/200000)⟩⟩, .regular ⟨.polynomial 103,[10, 52, 406],⟨areaIndex (1,2,3),true,(211593/500000)⟩⟩,
   .regular ⟨.polynomial 69,[21, 4, 3],⟨areaIndex (2,3,5),true,(852111/1000000)⟩⟩, .regular ⟨.polynomial 42,[43, 5, 2],⟨areaIndex (2,4,5),true,(489637/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(489637/1000000)⟩, ⟨areaIndex (2,3,5),true,(852111/1000000)⟩, ⟨areaIndex (1,2,3),true,(211593/500000)⟩,
   ⟨areaIndex (4,5,8),true,(19633/200000)⟩, ⟨areaIndex (3,7,8),false,(325549/1000000)⟩, ⟨areaIndex (3,5,8),true,(25837/200000)⟩,
   ⟨areaIndex (2,5,8),true,(96611/500000)⟩, ⟨areaIndex (2,4,8),false,(2769/12500)⟩, ⟨areaIndex (1,3,8),false,(10651/20000)⟩,
   ⟨areaIndex (0,3,8),false,(443319/1000000)⟩, ⟨areaIndex (0,1,8),true,(117139/1000000)⟩, ⟨areaIndex (3,5,8),true,(128719/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 79,[5, 20, 391],⟨areaIndex (3,5,7),true,(8076/15625)⟩⟩, .regular ⟨.polynomial 104,[3, 7, 27, 24, 334],⟨areaIndex (1,2,8),true,(165841/500000)⟩⟩,
   .regular ⟨.polynomial 80,[3, 407, 411, 2, 27],⟨areaIndex (2,5,7),true,(239569/1000000)⟩⟩, .regular ⟨.polynomial 105,[403, 398, 400, 2, 19],⟨areaIndex (3,5,9),true,(271/1600)⟩⟩,
   .regular ⟨.polynomial 14,[5, 395, 1, 9, 19],⟨areaIndex (2,5,8),true,(194517/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 394, 0, 1, 379],⟨areaIndex (3,5,8),true,(2118/15625)⟩⟩,
   .regular ⟨.polynomial 106,[16, 29, 59, 4, 14],⟨areaIndex (0,2,8),true,(35021/100000)⟩⟩, .regular ⟨.polynomial 84,[0, 19, 429, 30, 14],⟨areaIndex (0,3,8),true,(216543/500000)⟩⟩,
   .regular ⟨.polynomial 84,[17, 15, 430, 31, 20],⟨areaIndex (0,2,8),false,(367217/1000000)⟩⟩, .regular ⟨.polynomial 84,[18, 16, 2, 21, 431],⟨areaIndex (2,3,8),false,(554077/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[3, 30, 2, 32, 0],⟨areaIndex (0,7,8),true,(28891/100000)⟩⟩, .regular ⟨.polynomial 108,[3, 402, 0, 5, 15],⟨areaIndex (0,5,8),true,(15251/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(15251/62500)⟩, ⟨areaIndex (0,7,8),true,(28891/100000)⟩, ⟨areaIndex (2,3,8),false,(554077/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(367217/1000000)⟩, ⟨areaIndex (0,3,8),true,(216543/500000)⟩, ⟨areaIndex (0,2,8),true,(35021/100000)⟩,
   ⟨areaIndex (3,5,8),true,(2118/15625)⟩, ⟨areaIndex (2,5,8),true,(194517/1000000)⟩, ⟨areaIndex (3,5,9),true,(271/1600)⟩,
   ⟨areaIndex (2,5,7),true,(239569/1000000)⟩, ⟨areaIndex (1,2,8),true,(165841/500000)⟩, ⟨areaIndex (3,5,7),true,(8076/15625)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 109,[393, 3, 13, 22, 38, 4, 0],⟨areaIndex (1,2,3),false,(173367/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(173367/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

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
  exact false_of_endpoints (l := 15) (u := 0)
    (index := areaIndex (1,2,3)) (low := (211593/500000))
    (high := (173367/500000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage2
