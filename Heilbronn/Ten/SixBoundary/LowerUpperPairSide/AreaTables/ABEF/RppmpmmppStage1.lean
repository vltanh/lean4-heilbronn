module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120207/1000000),(18121/62500)), ((54219/500000),(33267/62500)), ((21409/50000),(881577/1000000)), ((83449/200000),(907/1000)), ((54219/500000),(33267/62500)), ((112277/250000),(243613/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68121/250000),(137171/200000)), ((147039/500000),(632887/1000000)), ((12217/31250),(907/1000)), ((537053/1000000),(907/1000)), ((21/25),(1)), ((3759/31250),(372181/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(35490736421/62500000000)⟩, ⟨areaIndex (2,3,4),false,(430912997/500000000)⟩, ⟨areaIndex (1,4,9),false,(445781/500000)⟩,
   ⟨areaIndex (1,3,4),false,(445781/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(170849/200000)⟩,
   ⟨areaIndex (0,4,9),false,(439892108261/500000000000)⟩, ⟨areaIndex (0,3,4),false,(211895698339/250000000000)⟩, ⟨areaIndex (0,1,9),false,(16619194871/31250000000)⟩,
   ⟨areaIndex (0,1,8),false,(2310225943/3906250000)⟩, ⟨areaIndex (0,1,4),false,(33267/62500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(421018312049/1000000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(27009263579/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(6184818271/25000000000)⟩,
   ⟨areaIndex (0,1,9),true,(50491331739/500000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(54219/500000)⟩, ⟨areaIndex (0,1,3),true,(38104301661/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (35490736421/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (430912997/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (445781/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (445781/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (170849/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (439892108261/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (211895698339/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (16619194871/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (2310225943/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (33267/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (421018312049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (27009263579/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6184818271/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (50491331739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (54219/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (38104301661/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 4 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 3 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 1 3 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 7 1 3 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 1 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 3 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 7 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 0 4 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 9 0 2 3 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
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

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 7 0 3 4 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 7 4 5 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 9 0 1 3 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (0,2,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,4,8) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 8 3 5 7 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 3 8 0 2 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 7 8 1 2 4 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,1,3,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,3,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,1,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,1,8,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,4,9) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 7 1 3 8 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,1,4,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,5,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 7 8 0 4 5 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,3,5,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (1,5,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 0 7 1 2 4 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,3,4,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 32],⟨areaIndex (3,7,8),false,(4558/15625)⟩⟩, .regular ⟨.polynomial 1,[8, 48, 22],⟨areaIndex (0,4,8),false,(475583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 37, 23],⟨areaIndex (1,3,8),false,(259781/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 38, 17],⟨areaIndex (1,8,9),false,(259781/500000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 41, 44, 43, 6],⟨areaIndex (1,2,3),true,(50747/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 25, 54, 35, 6],⟨areaIndex (0,3,9),true,(50793/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 22, 43, 25, 3],⟨areaIndex (3,5,9),true,(93999/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 30, 53, 46, 14],⟨areaIndex (1,4,5),true,(55921/500000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 29, 57, 43, 11],⟨areaIndex (0,4,8),true,(228487/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 23, 44, 29, 11],⟨areaIndex (3,4,8),true,(50747/500000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 25, 53, 32, 9],⟨areaIndex (0,4,7),true,(29649/250000)⟩⟩, .regular ⟨.polynomial 11,[46, 30, 44, 1, 8],⟨areaIndex (4,5,8),true,(104441/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104441/1000000)⟩, ⟨areaIndex (0,4,7),true,(29649/250000)⟩, ⟨areaIndex (3,4,8),true,(50747/500000)⟩,
   ⟨areaIndex (0,4,8),true,(228487/1000000)⟩, ⟨areaIndex (1,4,5),true,(55921/500000)⟩, ⟨areaIndex (3,5,9),true,(93999/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(50793/500000)⟩, ⟨areaIndex (1,2,3),true,(50747/500000)⟩, ⟨areaIndex (1,8,9),false,(259781/500000)⟩,
   ⟨areaIndex (1,3,8),false,(259781/500000)⟩, ⟨areaIndex (0,4,8),false,(475583/1000000)⟩, ⟨areaIndex (3,7,8),false,(4558/15625)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 38, 57, 52, 14],⟨areaIndex (0,2,9),true,(12999/125000)⟩⟩, .regular ⟨.polynomial 13,[48, 7, 27, 72, 47, 60, 20],⟨areaIndex (1,8,9),true,(278607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 8, 28, 67, 40, 61, 21],⟨areaIndex (2,8,9),true,(13013/100000)⟩⟩, .regular ⟨.polynomial 15,[27, 64, 32, 61, 8, 4, 21],⟨areaIndex (3,5,7),true,(95863/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 59, 6, 72, 51, 64, 13],⟨areaIndex (0,4,7),true,(192331/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 73, 51, 65, 54, 0, 20],⟨areaIndex (0,7,9),true,(20431/200000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 0, 32, 74, 52, 61, 14],⟨areaIndex (0,4,7),true,(97863/500000)⟩⟩, .regular ⟨.polynomial 19,[38, 53, 35, 11, 12, 54, 22],⟨areaIndex (5,8,9),true,(113473/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 52, 10, 76, 67, 56, 18],⟨areaIndex (1,3,7),true,(52529/250000)⟩⟩, .regular ⟨.polynomial 21,[35, 77, 63, 57, 66, 53, 19],⟨areaIndex (1,7,9),true,(41691/200000)⟩⟩,
   .regular ⟨.polynomial 22,[75, 36, 69, 48, 72, 42, 28],⟨areaIndex (2,3,8),true,(144121/1000000)⟩⟩, .regular ⟨.polynomial 23,[74, 4, 51],⟨areaIndex (0,2,4),true,(190863/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(190863/500000)⟩, ⟨areaIndex (2,3,8),true,(144121/1000000)⟩, ⟨areaIndex (1,7,9),true,(41691/200000)⟩,
   ⟨areaIndex (1,3,7),true,(52529/250000)⟩, ⟨areaIndex (5,8,9),true,(113473/1000000)⟩, ⟨areaIndex (0,4,7),true,(97863/500000)⟩,
   ⟨areaIndex (0,7,9),true,(20431/200000)⟩, ⟨areaIndex (0,4,7),true,(192331/1000000)⟩, ⟨areaIndex (3,5,7),true,(95863/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13013/100000)⟩, ⟨areaIndex (1,8,9),true,(278607/1000000)⟩, ⟨areaIndex (0,2,9),true,(12999/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[31, 71, 14],⟨areaIndex (0,4,8),false,(467089/1000000)⟩⟩, .regular ⟨.polynomial 24,[32, 16, 15],⟨areaIndex (0,3,8),false,(258801/500000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 32, 40],⟨areaIndex (0,8,9),false,(279149/500000)⟩⟩, .regular ⟨.polynomial 26,[71, 9, 39],⟨areaIndex (0,5,9),true,(57631/200000)⟩⟩,
   .regular ⟨.polynomial 27,[71, 10, 39],⟨areaIndex (0,8,9),true,(57631/200000)⟩⟩, .regular ⟨.polynomial 28,[31, 15, 43],⟨areaIndex (1,4,8),false,(103991/200000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 57, 20],⟨areaIndex (2,3,4),true,(67723/200000)⟩⟩, .regular ⟨.polynomial 30,[58, 16, 45],⟨areaIndex (2,4,9),true,(31613/100000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 51, 20],⟨areaIndex (3,4,5),true,(59787/200000)⟩⟩, .regular ⟨.polynomial 32,[21, 47, 13],⟨areaIndex (4,5,9),true,(155457/500000)⟩⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [89, 7] ⟨areaIndex (0,1,9),true,(7921/62500)⟩, .support 34 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [90, 5] ⟨areaIndex (0,1,4),true,(68597/500000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(68597/500000)⟩, ⟨areaIndex (0,1,9),true,(7921/62500)⟩, ⟨areaIndex (4,5,9),true,(155457/500000)⟩,
   ⟨areaIndex (3,4,5),true,(59787/200000)⟩, ⟨areaIndex (2,4,9),true,(31613/100000)⟩, ⟨areaIndex (2,3,4),true,(67723/200000)⟩,
   ⟨areaIndex (1,4,8),false,(103991/200000)⟩, ⟨areaIndex (0,8,9),true,(57631/200000)⟩, ⟨areaIndex (0,5,9),true,(57631/200000)⟩,
   ⟨areaIndex (0,8,9),false,(279149/500000)⟩, ⟨areaIndex (0,3,8),false,(258801/500000)⟩, ⟨areaIndex (0,4,8),false,(467089/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,5),false,(140213/200000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(132277/200000)⟩⟩,
   .regular ⟨.polynomial 36,[67],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[48, 71, 82, 95, 88, 78, 29],⟨areaIndex (3,4,7),true,(71959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[49, 72, 83, 96, 34, 77, 56],⟨areaIndex (3,7,9),true,(1887/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[50, 73, 84, 97, 86, 75, 55],⟨areaIndex (4,7,9),true,(282013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[49, 2, 23, 90, 95, 18],⟨areaIndex (0,2,7),true,(24753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[50, 3, 24, 91, 103, 38, 84],⟨areaIndex (1,2,7),true,(11537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[51, 34, 35, 91, 8, 47],⟨areaIndex (1,4,8),false,(474897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[52, 35, 36, 92, 10, 82, 79],⟨areaIndex (1,8,9),true,(294871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[53, 36, 37, 93, 98, 9, 8],⟨areaIndex (2,5,8),false,(296459/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[54, 37, 38, 94, 34, 77, 15],⟨areaIndex (2,8,9),true,(41941/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(41941/250000)⟩, ⟨areaIndex (2,5,8),false,(296459/500000)⟩, ⟨areaIndex (1,8,9),true,(294871/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(474897/1000000)⟩, ⟨areaIndex (1,2,7),true,(11537/100000)⟩, ⟨areaIndex (0,2,7),true,(24753/250000)⟩,
   ⟨areaIndex (4,7,9),true,(282013/1000000)⟩, ⟨areaIndex (3,7,9),true,(1887/20000)⟩, ⟨areaIndex (3,4,7),true,(71959/250000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(132277/200000)⟩, ⟨areaIndex (2,3,5),false,(140213/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[22, 66, 91, 96, 94, 15, 36],⟨areaIndex (4,5,7),true,(16507/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[55, 63, 20, 40, 59, 57],⟨areaIndex (0,1,8),false,(29743/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[55, 62, 32, 94, 97, 69, 66],⟨areaIndex (3,7,8),true,(113249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[24, 62, 33, 94, 59, 47],⟨areaIndex (1,7,9),false,(55123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[54, 10, 30, 88, 109, 98, 24],⟨areaIndex (0,5,7),true,(28339/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[55, 67, 7, 88, 112, 60, 47],⟨areaIndex (0,3,8),false,(89249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[56, 68, 8, 89, 19, 60],⟨areaIndex (0,8,9),false,(499479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[57, 69, 9, 90, 58, 92],⟨areaIndex (1,3,8),false,(24523/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[58, 70, 10, 91, 60, 17, 86],⟨areaIndex (2,3,8),false,(14483/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[59, 71, 11, 92, 49, 23],⟨areaIndex (4,5,8),true,(108961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 71, 82, 83, 118, 115, 113],⟨areaIndex (0,1,7),true,(61087/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[59, 1, 78, 49, 18, 17, 71],⟨areaIndex (7,8,9),true,(62107/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(62107/500000)⟩, ⟨areaIndex (0,1,7),true,(61087/500000)⟩, ⟨areaIndex (4,5,8),true,(108961/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(14483/31250)⟩, ⟨areaIndex (1,3,8),false,(24523/50000)⟩, ⟨areaIndex (0,8,9),false,(499479/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(89249/200000)⟩, ⟨areaIndex (0,5,7),true,(28339/250000)⟩, ⟨areaIndex (1,7,9),false,(55123/125000)⟩,
   ⟨areaIndex (3,7,8),true,(113249/1000000)⟩, ⟨areaIndex (0,1,8),false,(29743/62500)⟩, ⟨areaIndex (4,5,7),true,(16507/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[92, 9],⟨areaIndex (1,3,4),true,(713099/1000000)⟩⟩, .regular ⟨.polynomial 37,[93, 1],⟨areaIndex (1,4,9),true,(22627/31250)⟩⟩,
   .regular ⟨.polynomial 38,[3, 105, 94],⟨areaIndex (0,1,8),true,(154087/500000)⟩⟩, .regular ⟨.polynomial 39,[20, 106, 87],⟨areaIndex (0,2,8),true,(71253/250000)⟩⟩,
   .regular ⟨.polynomial 40,[112, 11, 48],⟨areaIndex (0,3,5),true,(302219/1000000)⟩⟩, .regular ⟨.polynomial 41,[113, 108, 14],⟨areaIndex (0,3,8),true,(299249/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[109, 48, 6],⟨areaIndex (0,8,9),true,(319369/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 103, 95],⟨areaIndex (1,2,4),true,(30137/100000)⟩⟩,
   .regular ⟨.polynomial 44,[96, 93, 19],⟨areaIndex (2,4,5),true,(39757/125000)⟩⟩, .regular ⟨.polynomial 45,[96, 21, 83],⟨areaIndex (2,4,9),true,(88441/250000)⟩⟩,
   .regular ⟨.polynomial 46,[60, 89, 12],⟨areaIndex (3,4,5),true,(60691/200000)⟩⟩, .regular ⟨.polynomial 47,[13, 85, 51],⟨areaIndex (4,5,9),true,(157717/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(157717/500000)⟩, ⟨areaIndex (3,4,5),true,(60691/200000)⟩, ⟨areaIndex (2,4,9),true,(88441/250000)⟩,
   ⟨areaIndex (2,4,5),true,(39757/125000)⟩, ⟨areaIndex (1,2,4),true,(30137/100000)⟩, ⟨areaIndex (0,8,9),true,(319369/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(299249/1000000)⟩, ⟨areaIndex (0,3,5),true,(302219/1000000)⟩, ⟨areaIndex (0,2,8),true,(71253/250000)⟩,
   ⟨areaIndex (0,1,8),true,(154087/500000)⟩, ⟨areaIndex (1,4,9),true,(22627/31250)⟩, ⟨areaIndex (1,3,4),true,(713099/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[125, 115, 8, 120, 18],⟨areaIndex (0,2,7),true,(27739/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 110, 113, 12, 75],⟨areaIndex (1,2,3),true,(5291/50000)⟩⟩,
   .regular ⟨.polynomial 5,[127, 94, 123, 104, 35],⟨areaIndex (0,3,9),true,(121427/1000000)⟩⟩, .regular ⟨.polynomial 49,[1, 95, 14, 105, 36],⟨areaIndex (1,3,9),true,(10563/100000)⟩⟩,
   .regular ⟨.polynomial 50,[107, 92, 106, 95, 19],⟨areaIndex (3,5,9),true,(51573/500000)⟩⟩, .regular ⟨.polynomial 7,[41, 6, 123, 16, 84],⟨areaIndex (1,4,5),true,(63681/500000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 92, 113, 98, 80],⟨areaIndex (3,4,8),true,(103487/1000000)⟩⟩, .regular ⟨.polynomial 51,[16, 0, 13, 114, 23],⟨areaIndex (0,4,8),true,(235253/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 112, 123, 115, 30],⟨areaIndex (4,7,8),true,(100497/1000000)⟩⟩, .regular ⟨.polynomial 12,[46, 11, 126, 121, 83],⟨areaIndex (0,2,9),true,(122679/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[94, 131, 41, 128, 5, 63, 88],⟨areaIndex (3,5,7),true,(106281/1000000)⟩⟩, .regular ⟨.polynomial 16,[22, 126, 4, 24, 118, 131, 27],⟨areaIndex (0,4,7),true,(106949/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(106949/500000)⟩, ⟨areaIndex (3,5,7),true,(106281/1000000)⟩, ⟨areaIndex (0,2,9),true,(122679/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(100497/1000000)⟩, ⟨areaIndex (0,4,8),true,(235253/1000000)⟩, ⟨areaIndex (3,4,8),true,(103487/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(63681/500000)⟩, ⟨areaIndex (3,5,9),true,(51573/500000)⟩, ⟨areaIndex (1,3,9),true,(10563/100000)⟩,
   ⟨areaIndex (0,3,9),true,(121427/1000000)⟩, ⟨areaIndex (1,2,3),true,(5291/50000)⟩, ⟨areaIndex (0,2,7),true,(27739/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[104, 25, 22, 132, 8, 0, 87],⟨areaIndex (0,7,9),true,(56807/500000)⟩⟩, .regular ⟨.polynomial 19,[104, 23, 101, 7, 8, 120, 88],⟨areaIndex (5,8,9),true,(121091/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 27, 132, 65, 21, 122, 93],⟨areaIndex (1,5,7),true,(24989/250000)⟩⟩, .regular ⟨.polynomial 20,[136, 119, 8, 28, 21, 123, 62],⟨areaIndex (1,3,7),true,(224829/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[102, 29, 21, 124, 133, 120, 36],⟨areaIndex (0,4,8),true,(59869/250000)⟩⟩, .regular ⟨.polynomial 21,[103, 30, 22, 125, 134, 121, 64],⟨areaIndex (1,7,9),true,(56523/250000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 126, 104, 3, 18, 122, 38],⟨areaIndex (4,5,8),true,(113139/1000000)⟩⟩, .regular ⟨.polynomial 55,[150, 105, 25, 29, 28, 111, 97],⟨areaIndex (1,3,8),true,(29497/100000)⟩⟩,
   .regular ⟨.polynomial 22,[145, 106, 26, 22, 28, 112, 98],⟨areaIndex (2,3,8),true,(5519/31250)⟩⟩, .regular ⟨.polynomial 56,[20, 136, 117],⟨areaIndex (0,2,8),true,(74239/250000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 9, 106],⟨areaIndex (0,5,9),true,(31997/100000)⟩⟩, .regular ⟨.polynomial 27,[138, 10, 35],⟨areaIndex (0,8,9),true,(82707/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(82707/250000)⟩, ⟨areaIndex (0,5,9),true,(31997/100000)⟩, ⟨areaIndex (0,2,8),true,(74239/250000)⟩,
   ⟨areaIndex (2,3,8),true,(5519/31250)⟩, ⟨areaIndex (1,3,8),true,(29497/100000)⟩, ⟨areaIndex (4,5,8),true,(113139/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(56523/250000)⟩, ⟨areaIndex (0,4,8),true,(59869/250000)⟩, ⟨areaIndex (1,3,7),true,(224829/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(24989/250000)⟩, ⟨areaIndex (5,8,9),true,(121091/1000000)⟩, ⟨areaIndex (0,7,9),true,(56807/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[132, 128, 15],⟨areaIndex (1,4,8),true,(286497/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 99, 111],⟨areaIndex (1,8,9),false,(102413/200000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 125, 19],⟨areaIndex (2,3,4),true,(74619/200000)⟩⟩, .regular ⟨.polynomial 31,[20, 118, 8],⟨areaIndex (3,4,5),true,(154813/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 114, 14],⟨areaIndex (4,5,9),true,(32723/100000)⟩⟩, .support 58 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [38, 47] ⟨areaIndex (0,1,3),true,(10859/62500)⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [39, 47] ⟨areaIndex (0,1,9),true,(39427/250000)⟩, .support 34 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [40, 58] ⟨areaIndex (0,1,4),true,(165113/1000000)⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,5),false,(345187/500000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(125381/200000)⟩⟩,
   .regular ⟨.polynomial 36,[37],⟨areaIndex (2,3,4),false,(85243/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[57, 139, 150, 48, 115, 9],⟨areaIndex (1,7,9),false,(84563/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(84563/200000)⟩, ⟨areaIndex (2,3,4),false,(85243/125000)⟩, ⟨areaIndex (2,4,5),false,(125381/200000)⟩,
   ⟨areaIndex (2,3,5),false,(345187/500000)⟩, ⟨areaIndex (0,1,4),true,(165113/1000000)⟩, ⟨areaIndex (0,1,9),true,(39427/250000)⟩,
   ⟨areaIndex (0,1,3),true,(10859/62500)⟩, ⟨areaIndex (4,5,9),true,(32723/100000)⟩, ⟨areaIndex (3,4,5),true,(154813/500000)⟩,
   ⟨areaIndex (2,3,4),true,(74619/200000)⟩, ⟨areaIndex (1,8,9),false,(102413/200000)⟩, ⟨areaIndex (1,4,8),true,(286497/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[58, 140, 151, 49, 42, 16],⟨areaIndex (3,7,8),true,(29031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[59, 141, 152, 50, 34, 33, 125],⟨areaIndex (3,7,9),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[60, 142, 153, 51, 21, 13],⟨areaIndex (4,7,8),true,(102787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[61, 143, 154, 52, 156, 49, 125],⟨areaIndex (4,7,9),true,(13351/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[119, 33, 23, 46, 9, 36, 50],⟨areaIndex (1,8,9),true,(330333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[120, 34, 24, 47, 31, 143, 43],⟨areaIndex (2,8,9),true,(188689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[60, 5, 157, 162, 167, 20],⟨areaIndex (0,2,7),true,(22689/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[61, 6, 158, 163, 161, 15, 24],⟨areaIndex (4,5,7),true,(142343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[122, 4, 31, 32, 176, 48, 156],⟨areaIndex (1,2,7),true,(29977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[123, 131, 21, 28, 127, 125],⟨areaIndex (0,1,8),false,(475883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[124, 132, 22, 29, 14, 120],⟨areaIndex (1,4,8),false,(444607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[121, 7, 29, 155, 176, 165, 24],⟨areaIndex (0,5,7),true,(4667/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(4667/40000)⟩, ⟨areaIndex (1,4,8),false,(444607/1000000)⟩, ⟨areaIndex (0,1,8),false,(475883/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29977/250000)⟩, ⟨areaIndex (4,5,7),true,(142343/1000000)⟩, ⟨areaIndex (0,2,7),true,(22689/200000)⟩,
   ⟨areaIndex (2,8,9),true,(188689/1000000)⟩, ⟨areaIndex (1,8,9),true,(330333/1000000)⟩, ⟨areaIndex (4,7,9),true,(13351/40000)⟩,
   ⟨areaIndex (4,7,8),true,(102787/1000000)⟩, ⟨areaIndex (3,7,9),true,(101023/1000000)⟩, ⟨areaIndex (3,7,8),true,(29031/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[122, 134, 7, 23, 18, 127, 45],⟨areaIndex (0,3,8),false,(429663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[123, 135, 8, 24, 178, 167, 26],⟨areaIndex (0,5,8),true,(33187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[124, 136, 9, 25, 19, 128],⟨areaIndex (0,8,9),false,(9777/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[125, 137, 10, 26, 126, 47],⟨areaIndex (1,3,8),false,(239061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[126, 138, 11, 27, 128, 17, 154],⟨areaIndex (2,3,8),false,(436637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[127, 139, 12, 28, 64, 145],⟨areaIndex (3,4,8),true,(104269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[128, 140, 13, 29, 48, 25],⟨areaIndex (4,5,8),true,(59219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[20, 1, 154, 34, 22, 21],⟨areaIndex (2,5,8),false,(28419/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 141, 152, 153, 188, 185, 65],⟨areaIndex (0,1,7),true,(128207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[129, 2, 148, 3, 19, 17, 141],⟨areaIndex (7,8,9),true,(67053/500000)⟩⟩,
   .regular ⟨.polynomial 59,[173, 19],⟨areaIndex (0,3,4),true,(702637/1000000)⟩⟩, .regular ⟨.polynomial 60,[174, 20],⟨areaIndex (0,4,9),true,(702637/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(702637/1000000)⟩, ⟨areaIndex (0,3,4),true,(702637/1000000)⟩, ⟨areaIndex (7,8,9),true,(67053/500000)⟩,
   ⟨areaIndex (0,1,7),true,(128207/1000000)⟩, ⟨areaIndex (2,5,8),false,(28419/50000)⟩, ⟨areaIndex (4,5,8),true,(59219/500000)⟩,
   ⟨areaIndex (3,4,8),true,(104269/1000000)⟩, ⟨areaIndex (2,3,8),false,(436637/1000000)⟩, ⟨areaIndex (1,3,8),false,(239061/500000)⟩,
   ⟨areaIndex (0,8,9),false,(9777/20000)⟩, ⟨areaIndex (0,5,8),true,(33187/200000)⟩, ⟨areaIndex (0,3,8),false,(429663/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[164, 23],⟨areaIndex (1,3,4),true,(357987/500000)⟩⟩, .regular ⟨.polynomial 37,[165, 3],⟨areaIndex (1,4,9),true,(183489/250000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 177, 166],⟨areaIndex (0,1,8),true,(314207/1000000)⟩⟩, .regular ⟨.polynomial 61,[20, 51, 163],⟨areaIndex (0,2,4),true,(420343/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[143, 70, 10],⟨areaIndex (0,4,8),false,(88813/200000)⟩⟩, .regular ⟨.polynomial 40,[185, 17, 54],⟨areaIndex (0,3,5),true,(78989/250000)⟩⟩,
   .regular ⟨.polynomial 41,[186, 181, 29],⟨areaIndex (0,3,8),true,(75531/250000)⟩⟩, .regular ⟨.polynomial 42,[182, 54, 9],⟨areaIndex (0,8,9),true,(4259/12500)⟩⟩,
   .regular ⟨.polynomial 43,[23, 176, 168],⟨areaIndex (1,2,4),true,(76477/250000)⟩⟩, .regular ⟨.polynomial 62,[177, 173, 30],⟨areaIndex (1,4,8),true,(288787/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[144, 0, 156],⟨areaIndex (1,8,9),false,(20391/40000)⟩⟩, .regular ⟨.polynomial 44,[171, 168, 27],⟨areaIndex (2,4,5),true,(328343/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(328343/1000000)⟩, ⟨areaIndex (1,8,9),false,(20391/40000)⟩, ⟨areaIndex (1,4,8),true,(288787/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(76477/250000)⟩, ⟨areaIndex (0,8,9),true,(4259/12500)⟩, ⟨areaIndex (0,3,8),true,(75531/250000)⟩,
   ⟨areaIndex (0,3,5),true,(78989/250000)⟩, ⟨areaIndex (0,4,8),false,(88813/200000)⟩, ⟨areaIndex (0,2,4),true,(420343/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(314207/1000000)⟩, ⟨areaIndex (1,4,9),true,(183489/250000)⟩, ⟨areaIndex (1,3,4),true,(357987/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[171, 30, 158],⟨areaIndex (2,4,9),true,(374689/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 164, 18],⟨areaIndex (3,4,5),true,(315707/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 160, 60],⟨areaIndex (4,5,9),true,(332529/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 72, 44, 8, 24],⟨areaIndex (0,1,3),true,(35103/200000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 72, 188, 15, 150],⟨areaIndex (1,2,3),true,(110927/1000000)⟩⟩, .regular ⟨.polynomial 5,[202, 169, 18, 179, 42],⟨areaIndex (0,3,9),true,(3239/25000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 170, 17, 180, 43],⟨areaIndex (1,3,9),true,(1762/15625)⟩⟩, .regular ⟨.polynomial 50,[182, 167, 181, 170, 26],⟨areaIndex (3,5,9),true,(109481/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 6, 198, 19, 159],⟨areaIndex (1,4,5),true,(7003/50000)⟩⟩, .regular ⟨.polynomial 9,[20, 167, 11, 173, 155],⟨areaIndex (3,4,8),true,(104807/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 0, 15, 12, 30],⟨areaIndex (0,4,8),true,(251359/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 187, 198, 63, 37],⟨areaIndex (3,7,8),true,(116687/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(116687/1000000)⟩, ⟨areaIndex (0,4,8),true,(251359/1000000)⟩, ⟨areaIndex (3,4,8),true,(104807/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(7003/50000)⟩, ⟨areaIndex (3,5,9),true,(109481/1000000)⟩, ⟨areaIndex (1,3,9),true,(1762/15625)⟩,
   ⟨areaIndex (0,3,9),true,(3239/25000)⟩, ⟨areaIndex (1,2,3),true,(110927/1000000)⟩, ⟨areaIndex (0,1,3),true,(35103/200000)⟩,
   ⟨areaIndex (4,5,9),true,(332529/1000000)⟩, ⟨areaIndex (3,4,5),true,(315707/1000000)⟩, ⟨areaIndex (2,4,9),true,(374689/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 52,[1, 188, 199, 14, 38],⟨areaIndex (4,7,8),true,(52779/500000)⟩⟩, .regular ⟨.polynomial 65,[65, 171, 15, 173, 14],⟨areaIndex (3,4,8),true,(1664/15625)⟩⟩,
   .regular ⟨.polynomial 12,[55, 13, 26, 198, 160],⟨areaIndex (0,2,9),true,(139571/1000000)⟩⟩, .regular ⟨.polynomial 16,[26, 202, 1, 30, 17, 207, 35],⟨areaIndex (0,4,7),true,(223993/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[180, 31, 26, 208, 9, 0, 163],⟨areaIndex (0,7,9),true,(14783/125000)⟩⟩, .regular ⟨.polynomial 18,[19, 0, 175, 32, 27, 204, 18],⟨areaIndex (0,4,7),true,(224283/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[174, 23, 52, 40, 10, 205, 39],⟨areaIndex (3,5,7),true,(22519/200000)⟩⟩, .regular ⟨.polynomial 19,[182, 29, 179, 10, 11, 21, 166],⟨areaIndex (5,8,9),true,(126631/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 35, 210, 76, 26, 200, 171],⟨areaIndex (1,5,7),true,(107091/1000000)⟩⟩, .regular ⟨.polynomial 20,[34, 197, 7, 36, 26, 201, 28],⟨areaIndex (1,3,7),true,(60293/250000)⟩⟩,
   .regular ⟨.polynomial 21,[180, 37, 26, 202, 34, 198, 58],⟨areaIndex (0,4,8),true,(25769/100000)⟩⟩, .regular ⟨.polynomial 21,[181, 38, 27, 203, 35, 199, 30],⟨areaIndex (1,7,9),true,(245359/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(245359/1000000)⟩, ⟨areaIndex (0,4,8),true,(25769/100000)⟩, ⟨areaIndex (1,3,7),true,(60293/250000)⟩,
   ⟨areaIndex (1,5,7),true,(107091/1000000)⟩, ⟨areaIndex (5,8,9),true,(126631/1000000)⟩, ⟨areaIndex (3,5,7),true,(22519/200000)⟩,
   ⟨areaIndex (0,4,7),true,(224283/1000000)⟩, ⟨areaIndex (0,7,9),true,(14783/125000)⟩, ⟨areaIndex (0,4,7),true,(223993/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(139571/1000000)⟩, ⟨areaIndex (3,4,8),true,(1664/15625)⟩, ⟨areaIndex (4,7,8),true,(52779/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 54,[4, 204, 182, 3, 21, 200, 60],⟨areaIndex (4,5,8),true,(124549/1000000)⟩⟩, .regular ⟨.polynomial 67,[33, 185, 24, 30, 10, 11, 175],⟨areaIndex (2,3,8),true,(189999/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 184, 31, 36, 35, 190, 176],⟨areaIndex (1,3,8),true,(75953/250000)⟩⟩, .regular ⟨.polynomial 68,[30, 41, 26, 203, 211, 14, 173],⟨areaIndex (2,7,8),true,(24027/250000)⟩⟩,
   .regular ⟨.polynomial 69,[37, 51, 1],⟨areaIndex (0,1,3),true,(47089/250000)⟩⟩, .regular ⟨.polynomial 70,[221, 216, 17],⟨areaIndex (0,3,8),true,(302687/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 13, 186],⟨areaIndex (0,5,9),true,(327939/1000000)⟩⟩, .regular ⟨.polynomial 27,[218, 14, 45],⟨areaIndex (0,8,9),true,(34537/100000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 11, 13],⟨areaIndex (1,3,5),true,(230429/500000)⟩⟩, .regular ⟨.polynomial 57,[213, 209, 20],⟨areaIndex (1,4,8),true,(145779/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 180, 192],⟨areaIndex (1,8,9),false,(126751/250000)⟩⟩, .regular ⟨.polynomial 29,[9, 206, 21],⟨areaIndex (2,3,4),true,(77899/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(77899/200000)⟩, ⟨areaIndex (1,8,9),false,(126751/250000)⟩, ⟨areaIndex (1,4,8),true,(145779/500000)⟩,
   ⟨areaIndex (1,3,5),true,(230429/500000)⟩, ⟨areaIndex (0,8,9),true,(34537/100000)⟩, ⟨areaIndex (0,5,9),true,(327939/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(302687/1000000)⟩, ⟨areaIndex (0,1,3),true,(47089/250000)⟩, ⟨areaIndex (2,7,8),true,(24027/250000)⟩,
   ⟨areaIndex (1,3,8),true,(75953/250000)⟩, ⟨areaIndex (2,3,8),true,(189999/1000000)⟩, ⟨areaIndex (4,5,8),true,(124549/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[22, 199, 11],⟨areaIndex (3,4,5),true,(64809/200000)⟩⟩, .regular ⟨.polynomial 32,[12, 195, 17],⟨areaIndex (4,5,9),true,(17209/50000)⟩⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [47, 59] ⟨areaIndex (0,1,9),true,(8203/50000)⟩, .support 34 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [48, 64] ⟨areaIndex (0,1,4),true,(177649/1000000)⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,5),false,(135191/200000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(122101/200000)⟩⟩,
   .regular ⟨.polynomial 36,[42],⟨areaIndex (2,3,4),false,(671657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[69, 219, 230, 58, 195, 8],⟨areaIndex (1,7,9),false,(1053/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[70, 220, 231, 59, 14, 17],⟨areaIndex (3,7,8),true,(4741/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[71, 221, 232, 60, 39, 38, 205],⟨areaIndex (3,7,9),true,(104007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[72, 222, 233, 61, 23, 12],⟨areaIndex (4,7,8),true,(107337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[73, 223, 234, 62, 59, 57, 205],⟨areaIndex (4,7,9),true,(168699/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(168699/500000)⟩, ⟨areaIndex (4,7,8),true,(107337/1000000)⟩, ⟨areaIndex (3,7,9),true,(104007/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4741/40000)⟩, ⟨areaIndex (1,7,9),false,(1053/2500)⟩, ⟨areaIndex (2,3,4),false,(671657/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(122101/200000)⟩, ⟨areaIndex (2,3,5),false,(135191/200000)⟩, ⟨areaIndex (0,1,4),true,(177649/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(8203/50000)⟩, ⟨areaIndex (4,5,9),true,(17209/50000)⟩, ⟨areaIndex (3,4,5),true,(64809/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[199, 34, 25, 18, 199],⟨areaIndex (0,4,8),false,(274/625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[200, 35, 26, 19, 10, 42, 59],⟨areaIndex (1,8,9),true,(6821/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[201, 36, 27, 20, 35, 224, 49],⟨areaIndex (2,8,9),true,(199447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[74, 6, 238, 243, 241, 14, 26],⟨areaIndex (4,5,7),true,(74919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[202, 4, 35, 34, 256, 55, 236],⟨areaIndex (1,2,7),true,(121619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[203, 211, 21, 30, 207, 205],⟨areaIndex (0,1,8),false,(475873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[204, 212, 22, 31, 14, 200],⟨areaIndex (1,4,8),false,(85709/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[201, 7, 31, 235, 256, 245, 24],⟨areaIndex (0,5,7),true,(58753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[202, 214, 6, 22, 27, 207, 50],⟨areaIndex (0,3,8),false,(419979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[203, 215, 7, 23, 258, 247, 26],⟨areaIndex (0,5,8),true,(169829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[204, 216, 8, 24, 19, 208],⟨areaIndex (0,8,9),false,(241597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[205, 217, 9, 25, 206, 52],⟨areaIndex (1,3,8),false,(470127/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(470127/1000000)⟩, ⟨areaIndex (0,8,9),false,(241597/500000)⟩, ⟨areaIndex (0,5,8),true,(169829/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(419979/1000000)⟩, ⟨areaIndex (0,5,7),true,(58753/500000)⟩, ⟨areaIndex (1,4,8),false,(85709/200000)⟩,
   ⟨areaIndex (0,1,8),false,(475873/1000000)⟩, ⟨areaIndex (1,2,7),true,(121619/1000000)⟩, ⟨areaIndex (4,5,7),true,(74919/500000)⟩,
   ⟨areaIndex (2,8,9),true,(199447/1000000)⟩, ⟨areaIndex (1,8,9),true,(6821/20000)⟩, ⟨areaIndex (0,4,8),false,(274/625)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[206, 218, 10, 26, 51, 22],⟨areaIndex (4,5,8),true,(127163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[18, 47, 232, 35, 20, 19],⟨areaIndex (2,5,8),false,(550263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 219, 34, 231, 266, 263, 71],⟨areaIndex (0,1,7),true,(65193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[207, 2, 226, 49, 17, 15, 219],⟨areaIndex (7,8,9),true,(135491/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[251, 17],⟨areaIndex (0,3,4),true,(707187/1000000)⟩⟩, .regular ⟨.polynomial 60,[252, 18],⟨areaIndex (0,4,9),true,(707187/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[242, 21],⟨areaIndex (1,3,4),true,(5747/8000)⟩⟩, .regular ⟨.polynomial 37,[243, 3],⟨areaIndex (1,4,9),true,(735341/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 255, 244],⟨areaIndex (0,1,8),true,(158193/500000)⟩⟩, .regular ⟨.polynomial 40,[261, 13, 50],⟨areaIndex (0,3,5),true,(323101/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[262, 257, 25],⟨areaIndex (0,3,8),true,(12181/40000)⟩⟩, .regular ⟨.polynomial 41,[14, 263, 258],⟨areaIndex (3,7,8),false,(233979/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(233979/1000000)⟩, ⟨areaIndex (0,3,8),true,(12181/40000)⟩, ⟨areaIndex (0,3,5),true,(323101/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(158193/500000)⟩, ⟨areaIndex (1,4,9),true,(735341/1000000)⟩, ⟨areaIndex (1,3,4),true,(5747/8000)⟩,
   ⟨areaIndex (0,4,9),true,(707187/1000000)⟩, ⟨areaIndex (0,3,4),true,(707187/1000000)⟩, ⟨areaIndex (7,8,9),true,(135491/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(65193/500000)⟩, ⟨areaIndex (2,5,8),false,(550263/1000000)⟩, ⟨areaIndex (4,5,8),true,(127163/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[259, 55, 8],⟨areaIndex (0,8,9),true,(69351/200000)⟩⟩, .regular ⟨.polynomial 43,[20, 253, 245],⟨areaIndex (1,2,4),true,(307619/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[254, 250, 27],⟨areaIndex (1,4,8),true,(293337/1000000)⟩⟩, .regular ⟨.polynomial 3,[221, 0, 233],⟨areaIndex (1,8,9),false,(20209/40000)⟩⟩,
   .regular ⟨.polynomial 44,[248, 245, 24],⟨areaIndex (2,4,5),true,(167919/500000)⟩⟩, .regular ⟨.polynomial 45,[248, 26, 235],⟨areaIndex (2,4,9),true,(385447/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[64, 241, 17],⟨areaIndex (3,4,5),true,(326659/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 237, 59],⟨areaIndex (4,5,9),true,(173397/500000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 73, 264, 13, 226],⟨areaIndex (1,2,3),true,(113843/1000000)⟩⟩, .regular ⟨.polynomial 5,[278, 245, 16, 255, 38],⟨areaIndex (0,3,9),true,(66087/500000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 246, 15, 256, 39],⟨areaIndex (1,3,9),true,(115231/1000000)⟩⟩, .regular ⟨.polynomial 6,[50, 243, 0, 246, 23],⟨areaIndex (3,5,9),true,(113961/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(113961/1000000)⟩, ⟨areaIndex (1,3,9),true,(115231/1000000)⟩, ⟨areaIndex (0,3,9),true,(66087/500000)⟩,
   ⟨areaIndex (1,2,3),true,(113843/1000000)⟩, ⟨areaIndex (4,5,9),true,(173397/500000)⟩, ⟨areaIndex (3,4,5),true,(326659/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(385447/1000000)⟩, ⟨areaIndex (2,4,5),true,(167919/500000)⟩, ⟨areaIndex (1,8,9),false,(20209/40000)⟩,
   ⟨areaIndex (1,4,8),true,(293337/1000000)⟩, ⟨areaIndex (1,2,4),true,(307619/1000000)⟩, ⟨areaIndex (0,8,9),true,(69351/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 72,[44, 4, 274, 16, 234],⟨areaIndex (1,4,5),true,(147757/1000000)⟩⟩, .regular ⟨.polynomial 73,[277, 261, 272, 63, 13],⟨areaIndex (0,1,7),true,(132823/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 72, 15, 11, 26],⟨areaIndex (0,4,8),true,(130839/500000)⟩⟩, .regular ⟨.polynomial 64,[16, 263, 274, 60, 33],⟨areaIndex (3,7,8),true,(118887/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 264, 275, 13, 34],⟨areaIndex (4,7,8),true,(54233/500000)⟩⟩, .regular ⟨.polynomial 65,[62, 247, 14, 249, 13],⟨areaIndex (3,4,8),true,(109921/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[51, 12, 24, 274, 236],⟨areaIndex (0,2,9),true,(28939/200000)⟩⟩, .regular ⟨.polynomial 16,[24, 278, 1, 5, 16, 283, 31],⟨areaIndex (0,4,7),true,(231191/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[256, 6, 24, 284, 9, 0, 239],⟨areaIndex (0,7,9),true,(120439/1000000)⟩⟩, .regular ⟨.polynomial 66,[249, 22, 47, 35, 9, 280, 34],⟨areaIndex (3,5,7),true,(117101/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[257, 26, 254, 9, 10, 19, 241],⟨areaIndex (5,8,9),true,(129611/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 9, 285, 73, 25, 275, 246],⟨areaIndex (1,5,7),true,(7069/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(7069/62500)⟩, ⟨areaIndex (5,8,9),true,(129611/1000000)⟩, ⟨areaIndex (3,5,7),true,(117101/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(120439/1000000)⟩, ⟨areaIndex (0,4,7),true,(231191/1000000)⟩, ⟨areaIndex (0,2,9),true,(28939/200000)⟩,
   ⟨areaIndex (3,4,8),true,(109921/1000000)⟩, ⟨areaIndex (4,7,8),true,(54233/500000)⟩, ⟨areaIndex (3,7,8),true,(118887/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(130839/500000)⟩, ⟨areaIndex (0,1,7),true,(132823/1000000)⟩, ⟨areaIndex (1,4,5),true,(147757/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[31, 272, 6, 10, 25, 276, 47],⟨areaIndex (1,3,7),true,(123961/500000)⟩⟩, .regular ⟨.polynomial 21,[255, 11, 24, 277, 31, 273, 53],⟨areaIndex (0,4,8),true,(52407/200000)⟩⟩,
   .regular ⟨.polynomial 21,[256, 12, 25, 278, 32, 274, 49],⟨areaIndex (1,7,9),true,(125877/500000)⟩⟩, .regular ⟨.polynomial 54,[4, 279, 257, 3, 19, 275, 55],⟨areaIndex (4,5,8),true,(65081/500000)⟩⟩,
   .regular ⟨.polynomial 55,[71, 258, 29, 32, 31, 264, 250],⟨areaIndex (1,3,8),true,(307883/1000000)⟩⟩, .regular ⟨.polynomial 69,[32, 44, 0],⟨areaIndex (0,1,3),true,(20429/100000)⟩⟩,
   .regular ⟨.polynomial 74,[16, 289, 278],⟨areaIndex (0,1,8),true,(318823/1000000)⟩⟩, .regular ⟨.polynomial 75,[0, 44, 53],⟨areaIndex (0,1,9),true,(176679/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[296, 291, 16],⟨areaIndex (0,3,8),true,(304887/1000000)⟩⟩, .regular ⟨.polynomial 26,[49, 12, 261],⟨areaIndex (0,5,9),true,(66189/200000)⟩⟩,
   .regular ⟨.polynomial 27,[293, 13, 42],⟨areaIndex (0,8,9),true,(34893/100000)⟩⟩, .regular ⟨.polynomial 71,[10, 11, 13],⟨areaIndex (1,3,5),true,(478127/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(478127/1000000)⟩, ⟨areaIndex (0,8,9),true,(34893/100000)⟩, ⟨areaIndex (0,5,9),true,(66189/200000)⟩,
   ⟨areaIndex (0,3,8),true,(304887/1000000)⟩, ⟨areaIndex (0,1,9),true,(176679/1000000)⟩, ⟨areaIndex (0,1,8),true,(318823/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(20429/100000)⟩, ⟨areaIndex (1,3,8),true,(307883/1000000)⟩, ⟨areaIndex (4,5,8),true,(65081/500000)⟩,
   ⟨areaIndex (1,7,9),true,(125877/500000)⟩, ⟨areaIndex (0,4,8),true,(52407/200000)⟩, ⟨areaIndex (1,3,7),true,(123961/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[288, 284, 19],⟨areaIndex (1,4,8),true,(147233/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 255, 267],⟨areaIndex (1,8,9),false,(15753/31250)⟩⟩,
   .regular ⟨.polynomial 31,[20, 273, 10],⟨areaIndex (3,4,5),true,(333083/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 269, 16],⟨areaIndex (4,5,9),true,(352773/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 57] ⟨areaIndex (0,1,4),true,(11579/62500)⟩, .regular ⟨.polynomial 36,[36],⟨areaIndex (2,3,4),false,(332081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[60, 290, 301, 28, 266, 4],⟨areaIndex (1,7,9),false,(210073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[61, 291, 302, 29, 10, 14],⟨areaIndex (3,7,8),true,(119753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[62, 292, 303, 30, 34, 33, 276],⟨areaIndex (3,7,9),true,(21/200)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[63, 293, 304, 31, 19, 8],⟨areaIndex (4,7,8),true,(108757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[64, 294, 305, 32, 52, 50, 276],⟨areaIndex (4,7,9),true,(338563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[270, 29, 21, 14, 270],⟨areaIndex (0,4,8),false,(17311/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(17311/40000)⟩, ⟨areaIndex (4,7,9),true,(338563/1000000)⟩, ⟨areaIndex (4,7,8),true,(108757/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(21/200)⟩, ⟨areaIndex (3,7,8),true,(119753/1000000)⟩, ⟨areaIndex (1,7,9),false,(210073/500000)⟩,
   ⟨areaIndex (2,3,4),false,(332081/500000)⟩, ⟨areaIndex (0,1,4),true,(11579/62500)⟩, ⟨areaIndex (4,5,9),true,(352773/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(333083/1000000)⟩, ⟨areaIndex (1,8,9),false,(15753/31250)⟩, ⟨areaIndex (1,4,8),true,(147233/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[271, 30, 22, 15, 16, 37, 52],⟨areaIndex (1,8,9),true,(173131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[272, 31, 23, 16, 30, 295, 43],⟨areaIndex (2,8,9),true,(204901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[65, 6, 309, 314, 312, 11, 22],⟨areaIndex (4,5,7),true,(154393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,8,9, false⟩,[66, 7, 310, 315, 64, 283],⟨areaIndex (7,8,9),false,(62151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[274, 5, 31, 32, 328, 50, 308],⟨areaIndex (1,2,7),true,(6119/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[275, 283, 18, 27, 279, 277],⟨areaIndex (0,1,8),false,(475871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[276, 284, 19, 28, 13, 272],⟨areaIndex (1,4,8),false,(106033/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[273, 8, 28, 307, 328, 317, 21],⟨areaIndex (0,5,7),true,(5891/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[274, 286, 7, 19, 26, 279, 46],⟨areaIndex (0,3,8),false,(207133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[275, 287, 8, 20, 330, 319, 23],⟨areaIndex (0,5,8),true,(42897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[276, 288, 9, 21, 26, 280],⟨areaIndex (0,8,9),false,(14969/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[277, 289, 10, 22, 278, 48],⟨areaIndex (1,3,8),false,(233019/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(233019/500000)⟩, ⟨areaIndex (0,8,9),false,(14969/31250)⟩, ⟨areaIndex (0,5,8),true,(42897/250000)⟩,
   ⟨areaIndex (0,3,8),false,(207133/500000)⟩, ⟨areaIndex (0,5,7),true,(5891/50000)⟩, ⟨areaIndex (1,4,8),false,(106033/250000)⟩,
   ⟨areaIndex (0,1,8),false,(475871/1000000)⟩, ⟨areaIndex (1,2,7),true,(6119/50000)⟩, ⟨areaIndex (7,8,9),false,(62151/250000)⟩,
   ⟨areaIndex (4,5,7),true,(154393/1000000)⟩, ⟨areaIndex (2,8,9),true,(204901/1000000)⟩, ⟨areaIndex (1,8,9),true,(173131/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[278, 290, 11, 23, 47, 20],⟨areaIndex (4,5,8),true,(65963/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[277, 0, 296, 43, 16, 14, 289],⟨areaIndex (7,8,9),true,(27201/200000)⟩⟩,
   .regular ⟨.polynomial 59,[321, 16],⟨areaIndex (0,3,4),true,(708607/1000000)⟩⟩, .regular ⟨.polynomial 60,[322, 17],⟨areaIndex (0,4,9),true,(708607/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[312, 20],⟨areaIndex (1,3,4),true,(719603/1000000)⟩⟩, .regular ⟨.polynomial 37,[313, 3],⟨areaIndex (1,4,9),true,(147171/200000)⟩⟩,
   .regular ⟨.polynomial 40,[330, 10, 44],⟨areaIndex (0,3,5),true,(327921/1000000)⟩⟩, .regular ⟨.polynomial 41,[331, 326, 23],⟨areaIndex (0,3,8),true,(305753/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[327, 47, 6],⟨areaIndex (0,8,9),true,(87361/250000)⟩⟩, .regular ⟨.polynomial 43,[16, 321, 313],⟨areaIndex (1,2,4),true,(15419/50000)⟩⟩,
   .regular ⟨.polynomial 62,[322, 318, 24],⟨areaIndex (1,4,8),true,(294757/1000000)⟩⟩, .regular ⟨.polynomial 44,[315, 312, 20],⟨areaIndex (2,4,5),true,(340393/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(340393/1000000)⟩, ⟨areaIndex (1,4,8),true,(294757/1000000)⟩, ⟨areaIndex (1,2,4),true,(15419/50000)⟩,
   ⟨areaIndex (0,8,9),true,(87361/250000)⟩, ⟨areaIndex (0,3,8),true,(305753/1000000)⟩, ⟨areaIndex (0,3,5),true,(327921/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(147171/200000)⟩, ⟨areaIndex (1,3,4),true,(719603/1000000)⟩, ⟨areaIndex (0,4,9),true,(708607/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(708607/1000000)⟩, ⟨areaIndex (7,8,9),true,(27201/200000)⟩, ⟨areaIndex (4,5,8),true,(65963/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[315, 22, 302],⟨areaIndex (2,4,9),true,(390901/1000000)⟩⟩, .regular ⟨.polynomial 46,[55, 308, 12],⟨areaIndex (3,4,5),true,(334847/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 304, 51],⟨areaIndex (4,5,9),true,(354537/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 64, 331, 10, 293],⟨areaIndex (1,2,3),true,(114919/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[345, 312, 13, 322, 34],⟨areaIndex (0,3,9),true,(16733/125000)⟩⟩, .regular ⟨.polynomial 49,[1, 313, 12, 323, 35],⟨areaIndex (1,3,9),true,(58427/500000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 310, 0, 313, 18],⟨areaIndex (3,5,9),true,(118731/1000000)⟩⟩, .regular ⟨.polynomial 72,[38, 4, 341, 13, 301],⟨areaIndex (1,4,5),true,(152443/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[339, 53, 59, 328, 28],⟨areaIndex (0,1,7),true,(139233/1000000)⟩⟩, .regular ⟨.polynomial 51,[50, 63, 13, 10, 21],⟨areaIndex (0,4,8),true,(268579/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 330, 341, 53, 28],⟨areaIndex (3,7,8),true,(119923/1000000)⟩⟩, .regular ⟨.polynomial 52,[1, 331, 342, 12, 29],⟨areaIndex (4,7,8),true,(110093/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(110093/1000000)⟩, ⟨areaIndex (3,7,8),true,(119923/1000000)⟩, ⟨areaIndex (0,4,8),true,(268579/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(139233/1000000)⟩, ⟨areaIndex (1,4,5),true,(152443/1000000)⟩, ⟨areaIndex (3,5,9),true,(118731/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(58427/500000)⟩, ⟨areaIndex (0,3,9),true,(16733/125000)⟩, ⟨areaIndex (1,2,3),true,(114919/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(354537/1000000)⟩, ⟨areaIndex (3,4,5),true,(334847/1000000)⟩, ⟨areaIndex (2,4,9),true,(390901/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 77,[16, 314, 2, 316, 25],⟨areaIndex (3,4,8),true,(111507/1000000)⟩⟩, .regular ⟨.polynomial 12,[53, 12, 21, 341, 303],⟨areaIndex (0,2,9),true,(151379/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 345, 1, 5, 15, 350, 26],⟨areaIndex (0,4,7),true,(235733/1000000)⟩⟩, .regular ⟨.polynomial 17,[323, 6, 21, 351, 9, 0, 306],⟨areaIndex (0,7,9),true,(61089/500000)⟩⟩,
   .regular ⟨.polynomial 66,[316, 20, 43, 30, 9, 347, 29],⟨areaIndex (3,5,7),true,(60013/500000)⟩⟩, .regular ⟨.polynomial 19,[324, 23, 321, 9, 10, 18, 308],⟨areaIndex (5,8,9),true,(16489/125000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 9, 352, 65, 23, 342, 313],⟨areaIndex (1,5,7),true,(118189/1000000)⟩⟩, .regular ⟨.polynomial 20,[28, 339, 6, 10, 23, 343, 43],⟨areaIndex (1,3,7),true,(63463/250000)⟩⟩,
   .regular ⟨.polynomial 21,[322, 11, 23, 344, 28, 340, 44],⟨areaIndex (1,7,9),true,(257287/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 345, 323, 2, 18, 341, 50],⟨areaIndex (4,5,8),true,(133837/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[64, 324, 26, 28, 63, 330, 316],⟨areaIndex (1,3,8),true,(31103/100000)⟩⟩, .regular ⟨.polynomial 69,[64, 38, 0],⟨areaIndex (0,1,3),true,(215587/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(215587/1000000)⟩, ⟨areaIndex (1,3,8),true,(31103/100000)⟩, ⟨areaIndex (4,5,8),true,(133837/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(257287/1000000)⟩, ⟨areaIndex (1,3,7),true,(63463/250000)⟩, ⟨areaIndex (1,5,7),true,(118189/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(16489/125000)⟩, ⟨areaIndex (3,5,7),true,(60013/500000)⟩, ⟨areaIndex (0,7,9),true,(61089/500000)⟩,
   ⟨areaIndex (0,4,7),true,(235733/1000000)⟩, ⟨areaIndex (0,2,9),true,(151379/1000000)⟩, ⟨areaIndex (3,4,8),true,(111507/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 74,[15, 355, 344],⟨areaIndex (0,1,8),true,(325233/1000000)⟩⟩, .regular ⟨.polynomial 75,[0, 38, 48],⟨areaIndex (0,1,9),true,(192487/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[362, 357, 15],⟨areaIndex (0,3,8),true,(305923/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 30, 329],⟨areaIndex (0,4,9),true,(711023/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 12, 328],⟨areaIndex (0,5,9),true,(166499/500000)⟩⟩, .regular ⟨.polynomial 27,[360, 13, 39],⟨areaIndex (0,8,9),true,(351183/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 11, 13],⟨areaIndex (1,3,5),true,(492067/1000000)⟩⟩, .regular ⟨.polynomial 57,[355, 351, 19],⟨areaIndex (1,4,8),true,(296093/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 322, 334],⟨areaIndex (1,8,9),false,(502469/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 340, 11],⟨areaIndex (3,4,5),true,(42293/125000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 336, 16],⟨areaIndex (4,5,9),true,(358749/1000000)⟩⟩, .support 34 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [10, 52] ⟨areaIndex (0,1,4),true,(23799/125000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(23799/125000)⟩, ⟨areaIndex (4,5,9),true,(358749/1000000)⟩, ⟨areaIndex (3,4,5),true,(42293/125000)⟩,
   ⟨areaIndex (1,8,9),false,(502469/1000000)⟩, ⟨areaIndex (1,4,8),true,(296093/1000000)⟩, ⟨areaIndex (1,3,5),true,(492067/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(351183/1000000)⟩, ⟨areaIndex (0,5,9),true,(166499/500000)⟩, ⟨areaIndex (0,4,9),true,(711023/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(305923/1000000)⟩, ⟨areaIndex (0,1,9),true,(192487/1000000)⟩, ⟨areaIndex (0,1,8),true,(325233/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[36],⟨areaIndex (2,3,4),false,(659607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[55, 357, 368, 28, 333, 4],⟨areaIndex (1,7,9),false,(13103/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[56, 358, 369, 29, 11, 15],⟨areaIndex (3,7,8),true,(120571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[57, 359, 370, 30, 34, 33, 343],⟨areaIndex (3,7,9),true,(105647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[58, 360, 371, 31, 30, 8],⟨areaIndex (4,7,8),true,(55177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[59, 361, 372, 32, 13, 47, 343],⟨areaIndex (4,7,9),true,(169707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[337, 29, 32, 15, 337],⟨areaIndex (0,4,8),false,(430153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[338, 30, 33, 16, 17, 37, 49],⟨areaIndex (1,8,9),true,(350223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[339, 31, 34, 17, 30, 362, 43],⟨areaIndex (2,8,9),true,(208203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[60, 6, 376, 381, 379, 11, 23],⟨areaIndex (4,5,7),true,(31449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,8,9, false⟩,[61, 7, 377, 382, 59, 350],⟨areaIndex (7,8,9),false,(121531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[341, 5, 31, 32, 395, 49, 375],⟨areaIndex (1,2,7),true,(12291/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12291/100000)⟩, ⟨areaIndex (7,8,9),false,(121531/500000)⟩, ⟨areaIndex (4,5,7),true,(31449/200000)⟩,
   ⟨areaIndex (2,8,9),true,(208203/1000000)⟩, ⟨areaIndex (1,8,9),true,(350223/1000000)⟩, ⟨areaIndex (0,4,8),false,(430153/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(169707/500000)⟩, ⟨areaIndex (4,7,8),true,(55177/500000)⟩, ⟨areaIndex (3,7,9),true,(105647/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(120571/1000000)⟩, ⟨areaIndex (1,7,9),false,(13103/31250)⟩, ⟨areaIndex (2,3,4),false,(659607/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[342, 350, 18, 38, 346, 344],⟨areaIndex (0,1,8),false,(475867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[343, 351, 19, 39, 13, 339],⟨areaIndex (1,4,8),false,(421307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[340, 8, 29, 374, 395, 384, 21],⟨areaIndex (0,5,7),true,(59017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[341, 353, 7, 19, 27, 346, 46],⟨areaIndex (0,3,8),false,(205369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[342, 354, 8, 20, 397, 386, 23],⟨areaIndex (0,5,8),true,(5397/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[343, 355, 9, 21, 27, 347],⟨areaIndex (0,8,9),false,(475753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[344, 356, 10, 22, 345, 48],⟨areaIndex (1,3,8),false,(231831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[345, 357, 11, 23, 47, 20],⟨areaIndex (4,5,8),true,(33761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[344, 0, 363, 43, 16, 14, 356],⟨areaIndex (7,8,9),true,(34091/250000)⟩⟩, .regular ⟨.polynomial 59,[388, 16],⟨areaIndex (0,3,4),true,(177551/250000)⟩⟩,
   .regular ⟨.polynomial 0,[378, 19],⟨areaIndex (1,3,4),true,(720421/1000000)⟩⟩, .regular ⟨.polynomial 40,[395, 8, 42],⟨areaIndex (0,3,5),true,(16553/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(16553/50000)⟩, ⟨areaIndex (1,3,4),true,(720421/1000000)⟩, ⟨areaIndex (0,3,4),true,(177551/250000)⟩,
   ⟨areaIndex (7,8,9),true,(34091/250000)⟩, ⟨areaIndex (4,5,8),true,(33761/250000)⟩, ⟨areaIndex (1,3,8),false,(231831/500000)⟩,
   ⟨areaIndex (0,8,9),false,(475753/1000000)⟩, ⟨areaIndex (0,5,8),true,(5397/31250)⟩, ⟨areaIndex (0,3,8),false,(205369/500000)⟩,
   ⟨areaIndex (0,5,7),true,(59017/500000)⟩, ⟨areaIndex (1,4,8),false,(421307/1000000)⟩, ⟨areaIndex (0,1,8),false,(475867/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[396, 391, 21],⟨areaIndex (0,3,8),true,(306571/1000000)⟩⟩, .regular ⟨.polynomial 78,[51, 31, 363],⟨areaIndex (0,4,9),true,(356381/500000)⟩⟩,
   .regular ⟨.polynomial 42,[393, 46, 5],⟨areaIndex (0,8,9),true,(175771/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 387, 379],⟨areaIndex (1,2,4),true,(30891/100000)⟩⟩,
   .regular ⟨.polynomial 62,[388, 384, 23],⟨areaIndex (1,4,8),true,(148177/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 21, 367],⟨areaIndex (1,4,9),true,(739577/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[382, 379, 20],⟨areaIndex (2,4,5),true,(68649/200000)⟩⟩, .regular ⟨.polynomial 45,[382, 22, 369],⟨areaIndex (2,4,9),true,(394203/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[55, 375, 12],⟨areaIndex (3,4,5),true,(339551/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 371, 51],⟨areaIndex (4,5,9),true,(89989/250000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 64, 398, 11, 360],⟨areaIndex (1,2,3),true,(23127/200000)⟩⟩, .regular ⟨.polynomial 5,[412, 379, 13, 389, 34],⟨areaIndex (0,3,9),true,(67507/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(67507/500000)⟩, ⟨areaIndex (1,2,3),true,(23127/200000)⟩, ⟨areaIndex (4,5,9),true,(89989/250000)⟩,
   ⟨areaIndex (3,4,5),true,(339551/1000000)⟩, ⟨areaIndex (2,4,9),true,(394203/1000000)⟩, ⟨areaIndex (2,4,5),true,(68649/200000)⟩,
   ⟨areaIndex (1,4,9),true,(739577/1000000)⟩, ⟨areaIndex (1,4,8),true,(148177/500000)⟩, ⟨areaIndex (1,2,4),true,(30891/100000)⟩,
   ⟨areaIndex (0,8,9),true,(175771/500000)⟩, ⟨areaIndex (0,4,9),true,(356381/500000)⟩, ⟨areaIndex (0,3,8),true,(306571/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[1, 380, 13, 390, 35],⟨areaIndex (1,3,9),true,(58939/500000)⟩⟩, .regular ⟨.polynomial 6,[42, 377, 0, 380, 18],⟨areaIndex (3,5,9),true,(122341/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[38, 4, 408, 8, 368],⟨areaIndex (1,4,5),true,(39019/250000)⟩⟩, .regular ⟨.polynomial 76,[406, 54, 59, 395, 28],⟨areaIndex (0,1,7),true,(14519/100000)⟩⟩,
   .regular ⟨.polynomial 51,[51, 63, 15, 11, 21],⟨areaIndex (0,4,8),true,(274163/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 397, 408, 54, 28],⟨areaIndex (3,7,8),true,(120699/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 398, 409, 13, 29],⟨areaIndex (4,7,8),true,(111497/1000000)⟩⟩, .regular ⟨.polynomial 79,[410, 35, 16, 399, 30],⟨areaIndex (7,8,9),true,(137147/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[19, 382, 3, 384, 26],⟨areaIndex (3,4,8),true,(113521/1000000)⟩⟩, .regular ⟨.polynomial 12,[55, 13, 19, 409, 371],⟨areaIndex (0,2,9),true,(159457/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 413, 1, 6, 17, 418, 27],⟨areaIndex (0,4,7),true,(239489/1000000)⟩⟩, .regular ⟨.polynomial 17,[391, 7, 17, 419, 10, 0, 374],⟨areaIndex (0,7,9),true,(24791/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(24791/200000)⟩, ⟨areaIndex (0,4,7),true,(239489/1000000)⟩, ⟨areaIndex (0,2,9),true,(159457/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(113521/1000000)⟩, ⟨areaIndex (7,8,9),true,(137147/1000000)⟩, ⟨areaIndex (4,7,8),true,(111497/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(120699/1000000)⟩, ⟨areaIndex (0,4,8),true,(274163/1000000)⟩, ⟨areaIndex (0,1,7),true,(14519/100000)⟩,
   ⟨areaIndex (1,4,5),true,(39019/250000)⟩, ⟨areaIndex (3,5,9),true,(122341/1000000)⟩, ⟨areaIndex (1,3,9),true,(58939/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 66,[384, 23, 44, 31, 10, 415, 30],⟨areaIndex (3,5,7),true,(61097/500000)⟩⟩, .regular ⟨.polynomial 19,[392, 19, 389, 10, 11, 20, 376],⟨areaIndex (5,8,9),true,(33523/250000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 10, 420, 66, 26, 410, 381],⟨areaIndex (1,5,7),true,(122343/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 407, 6, 11, 26, 411, 44],⟨areaIndex (1,3,7),true,(51629/200000)⟩⟩,
   .regular ⟨.polynomial 21,[390, 12, 25, 412, 26, 408, 45],⟨areaIndex (1,7,9),true,(52299/200000)⟩⟩, .regular ⟨.polynomial 54,[3, 413, 391, 2, 19, 409, 51],⟨areaIndex (4,5,8),true,(27343/200000)⟩⟩,
   .regular ⟨.polynomial 55,[66, 392, 29, 24, 65, 398, 384],⟨areaIndex (1,3,8),true,(314883/1000000)⟩⟩, .regular ⟨.polynomial 69,[66, 39, 0],⟨areaIndex (0,1,3),true,(114689/500000)⟩⟩,
   .regular ⟨.polynomial 74,[16, 423, 412],⟨areaIndex (0,1,8),true,(33119/100000)⟩⟩, .regular ⟨.polynomial 75,[0, 39, 49],⟨areaIndex (0,1,9),true,(10283/50000)⟩⟩,
   .regular ⟨.polynomial 70,[430, 425, 16],⟨areaIndex (0,3,8),true,(306699/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 32, 397],⟨areaIndex (0,4,9),true,(143741/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(143741/200000)⟩, ⟨areaIndex (0,3,8),true,(306699/1000000)⟩, ⟨areaIndex (0,1,9),true,(10283/50000)⟩,
   ⟨areaIndex (0,1,8),true,(33119/100000)⟩, ⟨areaIndex (0,1,3),true,(114689/500000)⟩, ⟨areaIndex (1,3,8),true,(314883/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27343/200000)⟩, ⟨areaIndex (1,7,9),true,(52299/200000)⟩, ⟨areaIndex (1,3,7),true,(51629/200000)⟩,
   ⟨areaIndex (1,5,7),true,(122343/1000000)⟩, ⟨areaIndex (5,8,9),true,(33523/250000)⟩, ⟨areaIndex (3,5,7),true,(61097/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 26,[45, 12, 396],⟨areaIndex (0,5,9),true,(334989/1000000)⟩⟩, .regular ⟨.polynomial 27,[428, 13, 17],⟨areaIndex (0,8,9),true,(177051/500000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 11, 13],⟨areaIndex (1,3,5),true,(251341/500000)⟩⟩, .regular ⟨.polynomial 57,[423, 419, 20],⟨areaIndex (1,4,8),true,(297497/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 390, 402],⟨areaIndex (1,8,9),false,(100213/200000)⟩⟩, .regular ⟨.polynomial 28,[1, 57, 403],⟨areaIndex (1,4,9),true,(9259/12500)⟩⟩,
   .regular ⟨.polynomial 31,[21, 409, 12],⟨areaIndex (3,4,5),true,(85809/250000)⟩⟩, .regular ⟨.polynomial 32,[13, 405, 17],⟨areaIndex (4,5,9),true,(363807/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [11, 54] ⟨areaIndex (0,1,4),true,(97397/500000)⟩, .regular ⟨.polynomial 36,[38],⟨areaIndex (2,3,4),false,(131351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[57, 426, 437, 30, 402, 5],⟨areaIndex (1,7,9),false,(418499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[58, 427, 438, 31, 12, 16],⟨areaIndex (3,7,8),true,(121477/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(121477/1000000)⟩, ⟨areaIndex (1,7,9),false,(418499/1000000)⟩, ⟨areaIndex (2,3,4),false,(131351/200000)⟩,
   ⟨areaIndex (0,1,4),true,(97397/500000)⟩, ⟨areaIndex (4,5,9),true,(363807/1000000)⟩, ⟨areaIndex (3,4,5),true,(85809/250000)⟩,
   ⟨areaIndex (1,4,9),true,(9259/12500)⟩, ⟨areaIndex (1,8,9),false,(100213/200000)⟩, ⟨areaIndex (1,4,8),true,(297497/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(251341/500000)⟩, ⟨areaIndex (0,8,9),true,(177051/500000)⟩, ⟨areaIndex (0,5,9),true,(334989/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[59, 428, 439, 32, 36, 35, 412],⟨areaIndex (3,7,9),true,(13259/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[60, 429, 440, 33, 32, 9],⟨areaIndex (4,7,8),true,(111721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[61, 430, 441, 34, 14, 8, 412],⟨areaIndex (4,7,9),true,(85467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[62, 431, 442, 35, 13, 67],⟨areaIndex (7,8,9),true,(8603/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[407, 31, 35, 17, 407],⟨areaIndex (0,4,8),false,(427363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[408, 32, 36, 18, 19, 40, 11],⟨areaIndex (1,8,9),true,(355011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[409, 33, 37, 19, 32, 432, 46],⟨areaIndex (2,8,9),true,(210891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[63, 7, 446, 451, 449, 12, 25],⟨areaIndex (4,5,7),true,(39889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,8,9, false⟩,[64, 8, 447, 452, 62, 420],⟨areaIndex (7,8,9),false,(47851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[411, 6, 33, 34, 465, 53, 445],⟨areaIndex (1,2,7),true,(6171/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[412, 420, 20, 41, 416, 414],⟨areaIndex (0,1,8),false,(95173/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[413, 421, 21, 42, 14, 409],⟨areaIndex (1,4,8),false,(104471/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(104471/250000)⟩, ⟨areaIndex (0,1,8),false,(95173/200000)⟩, ⟨areaIndex (1,2,7),true,(6171/50000)⟩,
   ⟨areaIndex (7,8,9),false,(47851/200000)⟩, ⟨areaIndex (4,5,7),true,(39889/250000)⟩, ⟨areaIndex (2,8,9),true,(210891/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(355011/1000000)⟩, ⟨areaIndex (0,4,8),false,(427363/1000000)⟩, ⟨areaIndex (7,8,9),true,(8603/62500)⟩,
   ⟨areaIndex (4,7,9),true,(85467/250000)⟩, ⟨areaIndex (4,7,8),true,(111721/1000000)⟩, ⟨areaIndex (3,7,9),true,(13259/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[410, 9, 31, 444, 465, 454, 23],⟨areaIndex (0,5,7),true,(59121/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[411, 423, 7, 21, 29, 416, 49],⟨areaIndex (0,3,8),false,(407371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[412, 424, 8, 22, 467, 456, 25],⟨areaIndex (0,5,8),true,(173747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[413, 425, 9, 23, 29, 417],⟨areaIndex (0,8,9),false,(236497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[414, 426, 10, 24, 415, 51],⟨areaIndex (1,3,8),false,(115433/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[415, 427, 11, 25, 50, 21],⟨areaIndex (4,5,8),true,(5507/40000)⟩⟩,
   .regular ⟨.polynomial 59,[457, 16],⟨areaIndex (0,3,4),true,(711571/1000000)⟩⟩, .regular ⟨.polynomial 40,[463, 6, 42],⟨areaIndex (0,3,5),true,(83359/250000)⟩⟩,
   .regular ⟨.polynomial 41,[464, 459, 20],⟨areaIndex (0,3,8),true,(307477/1000000)⟩⟩, .regular ⟨.polynomial 78,[52, 31, 431],⟨areaIndex (0,4,9),true,(144253/200000)⟩⟩,
   .regular ⟨.polynomial 42,[461, 46, 18],⟨areaIndex (0,8,9),true,(354603/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 455, 447],⟨areaIndex (1,2,4),true,(15471/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(15471/50000)⟩, ⟨areaIndex (0,8,9),true,(354603/1000000)⟩, ⟨areaIndex (0,4,9),true,(144253/200000)⟩,
   ⟨areaIndex (0,3,8),true,(307477/1000000)⟩, ⟨areaIndex (0,3,5),true,(83359/250000)⟩, ⟨areaIndex (0,3,4),true,(711571/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(5507/40000)⟩, ⟨areaIndex (1,3,8),false,(115433/250000)⟩, ⟨areaIndex (0,8,9),false,(236497/500000)⟩,
   ⟨areaIndex (0,5,8),true,(173747/1000000)⟩, ⟨areaIndex (0,3,8),false,(407371/1000000)⟩, ⟨areaIndex (0,5,7),true,(59121/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 2,[41, 32, 51],⟨areaIndex (1,3,4),true,(725901/1000000)⟩⟩, .regular ⟨.polynomial 62,[457, 453, 23],⟨areaIndex (1,4,8),true,(297721/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 20, 436],⟨areaIndex (1,4,9),true,(186433/250000)⟩⟩, .regular ⟨.polynomial 44,[451, 448, 19],⟨areaIndex (2,4,5),true,(86389/250000)⟩⟩,
   .regular ⟨.polynomial 45,[451, 21, 438],⟨areaIndex (2,4,9),true,(396891/1000000)⟩⟩, .regular ⟨.polynomial 46,[56, 444, 11],⟨areaIndex (3,4,5),true,(86049/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 440, 52],⟨areaIndex (4,5,9),true,(364767/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 66, 467, 6, 429],⟨areaIndex (1,2,3),true,(116629/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[481, 448, 13, 458, 34],⟨areaIndex (0,3,9),true,(67897/500000)⟩⟩, .regular ⟨.polynomial 49,[1, 449, 8, 459, 35],⟨areaIndex (1,3,9),true,(59653/500000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 446, 0, 449, 17],⟨areaIndex (3,5,9),true,(62639/500000)⟩⟩, .regular ⟨.polynomial 72,[38, 4, 477, 8, 437],⟨areaIndex (1,4,5),true,(159593/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(159593/1000000)⟩, ⟨areaIndex (3,5,9),true,(62639/500000)⟩, ⟨areaIndex (1,3,9),true,(59653/500000)⟩,
   ⟨areaIndex (0,3,9),true,(67897/500000)⟩, ⟨areaIndex (1,2,3),true,(116629/1000000)⟩, ⟨areaIndex (4,5,9),true,(364767/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(86049/250000)⟩, ⟨areaIndex (2,4,9),true,(396891/1000000)⟩, ⟨areaIndex (2,4,5),true,(86389/250000)⟩,
   ⟨areaIndex (1,4,9),true,(186433/250000)⟩, ⟨areaIndex (1,4,8),true,(297721/1000000)⟩, ⟨areaIndex (1,3,4),true,(725901/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 76,[475, 55, 60, 464, 27],⟨areaIndex (0,1,7),true,(74913/500000)⟩⟩, .regular ⟨.polynomial 51,[52, 64, 16, 11, 20],⟨areaIndex (0,4,8),true,(69921/250000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 466, 477, 55, 27],⟨areaIndex (3,7,8),true,(12163/100000)⟩⟩, .regular ⟨.polynomial 52,[1, 467, 478, 13, 28],⟨areaIndex (4,7,8),true,(28211/250000)⟩⟩,
   .regular ⟨.polynomial 79,[479, 34, 17, 468, 29],⟨areaIndex (7,8,9),true,(69341/500000)⟩⟩, .regular ⟨.polynomial 77,[20, 451, 3, 453, 25],⟨areaIndex (3,4,8),true,(115447/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[56, 13, 20, 478, 440],⟨areaIndex (0,2,9),true,(41697/250000)⟩⟩, .regular ⟨.polynomial 16,[18, 482, 1, 6, 17, 487, 26],⟨areaIndex (0,4,7),true,(121817/500000)⟩⟩,
   .regular ⟨.polynomial 17,[460, 7, 17, 488, 10, 0, 443],⟨areaIndex (0,7,9),true,(126019/1000000)⟩⟩, .regular ⟨.polynomial 66,[453, 24, 44, 30, 10, 484, 29],⟨areaIndex (3,5,7),true,(31013/250000)⟩⟩,
   .regular ⟨.polynomial 19,[461, 19, 458, 10, 11, 20, 445],⟨areaIndex (5,8,9),true,(136269/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 10, 489, 67, 27, 479, 450],⟨areaIndex (1,5,7),true,(125753/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(125753/1000000)⟩, ⟨areaIndex (5,8,9),true,(136269/1000000)⟩, ⟨areaIndex (3,5,7),true,(31013/250000)⟩,
   ⟨areaIndex (0,7,9),true,(126019/1000000)⟩, ⟨areaIndex (0,4,7),true,(121817/500000)⟩, ⟨areaIndex (0,2,9),true,(41697/250000)⟩,
   ⟨areaIndex (3,4,8),true,(115447/1000000)⟩, ⟨areaIndex (7,8,9),true,(69341/500000)⟩, ⟨areaIndex (4,7,8),true,(28211/250000)⟩,
   ⟨areaIndex (3,7,8),true,(12163/100000)⟩, ⟨areaIndex (0,4,8),true,(69921/250000)⟩, ⟨areaIndex (0,1,7),true,(74913/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 20,[29, 476, 6, 11, 27, 480, 43],⟨areaIndex (1,3,7),true,(32779/125000)⟩⟩, .regular ⟨.polynomial 21,[459, 12, 26, 481, 27, 477, 44],⟨areaIndex (1,7,9),true,(266727/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 482, 460, 2, 19, 478, 51],⟨areaIndex (4,5,8),true,(69643/500000)⟩⟩, .regular ⟨.polynomial 55,[67, 461, 30, 24, 66, 467, 453],⟨areaIndex (1,3,8),true,(319883/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[67, 38, 0],⟨areaIndex (0,1,3),true,(121851/500000)⟩⟩, .regular ⟨.polynomial 74,[16, 492, 481],⟨areaIndex (0,1,8),true,(167913/500000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 38, 48],⟨areaIndex (0,1,9),true,(217843/1000000)⟩⟩, .regular ⟨.polynomial 70,[499, 494, 16],⟨areaIndex (0,3,8),true,(30763/100000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 33, 466],⟨areaIndex (0,4,9),true,(727287/1000000)⟩⟩, .regular ⟨.polynomial 26,[44, 12, 465],⟨areaIndex (0,5,9),true,(337261/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[497, 13, 17],⟨areaIndex (0,8,9),true,(357701/1000000)⟩⟩, .regular ⟨.polynomial 71,[10, 11, 13],⟨areaIndex (1,3,5),true,(512037/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(512037/1000000)⟩, ⟨areaIndex (0,8,9),true,(357701/1000000)⟩, ⟨areaIndex (0,5,9),true,(337261/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(727287/1000000)⟩, ⟨areaIndex (0,3,8),true,(30763/100000)⟩, ⟨areaIndex (0,1,9),true,(217843/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(167913/500000)⟩, ⟨areaIndex (0,1,3),true,(121851/500000)⟩, ⟨areaIndex (1,3,8),true,(319883/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(69643/500000)⟩, ⟨areaIndex (1,7,9),true,(266727/1000000)⟩, ⟨areaIndex (1,3,7),true,(32779/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 57,[492, 488, 20],⟨areaIndex (1,4,8),true,(74711/250000)⟩⟩, .regular ⟨.polynomial 28,[0, 459, 471],⟨areaIndex (1,8,9),false,(249859/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 56, 472],⟨areaIndex (1,4,9),true,(149371/200000)⟩⟩, .regular ⟨.polynomial 31,[21, 478, 12],⟨areaIndex (3,4,5),true,(347733/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 474, 17],⟨areaIndex (4,5,9),true,(73711/200000)⟩⟩, .support 34 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [11, 53] ⟨areaIndex (0,1,4),true,(49661/250000)⟩,
   .regular ⟨.polynomial 36,[38],⟨areaIndex (2,3,4),false,(163611/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[56, 495, 506, 30, 471, 5],⟨areaIndex (1,7,9),false,(16711/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[57, 496, 507, 31, 12, 16],⟨areaIndex (3,7,8),true,(122637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[58, 497, 508, 32, 36, 35, 481],⟨areaIndex (3,7,9),true,(13313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[59, 498, 509, 33, 32, 9],⟨areaIndex (4,7,8),true,(113063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[60, 499, 510, 34, 14, 8, 481],⟨areaIndex (4,7,9),true,(172373/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(172373/500000)⟩, ⟨areaIndex (4,7,8),true,(113063/1000000)⟩, ⟨areaIndex (3,7,9),true,(13313/125000)⟩,
   ⟨areaIndex (3,7,8),true,(122637/1000000)⟩, ⟨areaIndex (1,7,9),false,(16711/40000)⟩, ⟨areaIndex (2,3,4),false,(163611/250000)⟩,
   ⟨areaIndex (0,1,4),true,(49661/250000)⟩, ⟨areaIndex (4,5,9),true,(73711/200000)⟩, ⟨areaIndex (3,4,5),true,(347733/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(149371/200000)⟩, ⟨areaIndex (1,8,9),false,(249859/500000)⟩, ⟨areaIndex (1,4,8),true,(74711/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[61, 500, 511, 35, 13, 66],⟨areaIndex (7,8,9),true,(139287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[476, 31, 35, 17, 476],⟨areaIndex (0,4,8),false,(212253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[477, 32, 36, 18, 19, 40, 11],⟨areaIndex (1,8,9),true,(22531/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[478, 33, 37, 19, 32, 501, 46],⟨areaIndex (2,8,9),true,(213347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[62, 7, 515, 520, 518, 12, 25],⟨areaIndex (4,5,7),true,(4043/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,8,9, false⟩,[63, 8, 516, 521, 61, 489],⟨areaIndex (7,8,9),false,(235801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[480, 6, 33, 34, 534, 54, 514],⟨areaIndex (1,2,7),true,(123999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[481, 489, 20, 41, 485, 483],⟨areaIndex (0,1,8),false,(237931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[482, 490, 21, 42, 14, 478],⟨areaIndex (1,4,8),false,(41383/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[479, 9, 31, 513, 534, 523, 23],⟨areaIndex (0,5,7),true,(118479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[480, 492, 7, 21, 29, 485, 49],⟨areaIndex (0,3,8),false,(40413/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[481, 493, 8, 22, 536, 525, 25],⟨areaIndex (0,5,8),true,(87437/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(87437/500000)⟩, ⟨areaIndex (0,3,8),false,(40413/100000)⟩, ⟨areaIndex (0,5,7),true,(118479/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(41383/100000)⟩, ⟨areaIndex (0,1,8),false,(237931/500000)⟩, ⟨areaIndex (1,2,7),true,(123999/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(235801/1000000)⟩, ⟨areaIndex (4,5,7),true,(4043/25000)⟩, ⟨areaIndex (2,8,9),true,(213347/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(22531/62500)⟩, ⟨areaIndex (0,4,8),false,(212253/500000)⟩, ⟨areaIndex (7,8,9),true,(139287/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[482, 494, 9, 23, 29, 486],⟨areaIndex (0,8,9),false,(235197/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[483, 495, 10, 24, 484, 51],⟨areaIndex (1,3,8),false,(28733/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[484, 496, 11, 25, 50, 21],⟨areaIndex (4,5,8),true,(140183/1000000)⟩⟩, .regular ⟨.polynomial 59,[526, 16],⟨areaIndex (0,3,4),true,(712913/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[532, 6, 42],⟨areaIndex (0,3,5),true,(335531/1000000)⟩⟩, .regular ⟨.polynomial 41,[533, 528, 20],⟨areaIndex (0,3,8),true,(308637/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[52, 31, 500],⟨areaIndex (0,4,9),true,(146077/200000)⟩⟩, .regular ⟨.polynomial 42,[530, 46, 18],⟨areaIndex (0,8,9),true,(179153/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 524, 516],⟨areaIndex (1,2,4),true,(309999/1000000)⟩⟩, .regular ⟨.polynomial 2,[41, 32, 51],⟨areaIndex (1,3,4),true,(367087/500000)⟩⟩,
   .regular ⟨.polynomial 62,[526, 522, 23],⟨areaIndex (1,4,8),true,(299063/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 20, 505],⟨areaIndex (1,4,9),true,(752559/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(752559/1000000)⟩, ⟨areaIndex (1,4,8),true,(299063/1000000)⟩, ⟨areaIndex (1,3,4),true,(367087/500000)⟩,
   ⟨areaIndex (1,2,4),true,(309999/1000000)⟩, ⟨areaIndex (0,8,9),true,(179153/500000)⟩, ⟨areaIndex (0,4,9),true,(146077/200000)⟩,
   ⟨areaIndex (0,3,8),true,(308637/1000000)⟩, ⟨areaIndex (0,3,5),true,(335531/1000000)⟩, ⟨areaIndex (0,3,4),true,(712913/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(140183/1000000)⟩, ⟨areaIndex (1,3,8),false,(28733/62500)⟩, ⟨areaIndex (0,8,9),false,(235197/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 44,[520, 517, 19],⟨areaIndex (2,4,5),true,(8693/25000)⟩⟩, .regular ⟨.polynomial 45,[520, 21, 507],⟨areaIndex (2,4,9),true,(399347/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[56, 513, 11],⟨areaIndex (3,4,5),true,(34863/100000)⟩⟩, .regular ⟨.polynomial 47,[12, 509, 52],⟨areaIndex (4,5,9),true,(92363/250000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 66, 536, 6, 498],⟨areaIndex (1,2,3),true,(23613/200000)⟩⟩, .regular ⟨.polynomial 5,[550, 517, 13, 527, 34],⟨areaIndex (0,3,9),true,(8529/62500)⟩⟩,
   .regular ⟨.polynomial 49,[1, 518, 8, 528, 35],⟨areaIndex (1,3,9),true,(121107/1000000)⟩⟩, .regular ⟨.polynomial 6,[43, 515, 0, 518, 17],⟨areaIndex (3,5,9),true,(1601/12500)⟩⟩,
   .regular ⟨.polynomial 72,[38, 4, 546, 8, 506],⟨areaIndex (1,4,5),true,(20371/125000)⟩⟩, .regular ⟨.polynomial 76,[544, 55, 60, 533, 27],⟨areaIndex (0,1,7),true,(154899/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[52, 64, 16, 11, 20],⟨areaIndex (0,4,8),true,(285107/1000000)⟩⟩, .regular ⟨.polynomial 64,[17, 535, 546, 55, 27],⟨areaIndex (3,7,8),true,(61417/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(61417/500000)⟩, ⟨areaIndex (0,4,8),true,(285107/1000000)⟩, ⟨areaIndex (0,1,7),true,(154899/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(20371/125000)⟩, ⟨areaIndex (3,5,9),true,(1601/12500)⟩, ⟨areaIndex (1,3,9),true,(121107/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(8529/62500)⟩, ⟨areaIndex (1,2,3),true,(23613/200000)⟩, ⟨areaIndex (4,5,9),true,(92363/250000)⟩,
   ⟨areaIndex (3,4,5),true,(34863/100000)⟩, ⟨areaIndex (2,4,9),true,(399347/1000000)⟩, ⟨areaIndex (2,4,5),true,(8693/25000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 52,[1, 536, 547, 13, 28],⟨areaIndex (4,7,8),true,(114167/1000000)⟩⟩, .regular ⟨.polynomial 79,[548, 34, 17, 537, 29],⟨areaIndex (7,8,9),true,(70239/500000)⟩⟩,
   .regular ⟨.polynomial 77,[20, 520, 3, 522, 25],⟨areaIndex (3,4,8),true,(117387/1000000)⟩⟩, .regular ⟨.polynomial 12,[56, 13, 20, 547, 509],⟨areaIndex (0,2,9),true,(173763/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 551, 1, 6, 17, 556, 26],⟨areaIndex (0,4,7),true,(248569/1000000)⟩⟩, .regular ⟨.polynomial 80,[525, 7, 38, 557, 10, 552, 27],⟨areaIndex (0,7,9),true,(3219/25000)⟩⟩,
   .regular ⟨.polynomial 66,[522, 24, 44, 30, 10, 553, 29],⟨areaIndex (3,5,7),true,(25187/200000)⟩⟩, .regular ⟨.polynomial 19,[530, 19, 527, 10, 11, 20, 514],⟨areaIndex (5,8,9),true,(69231/500000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 10, 558, 67, 27, 548, 519],⟨areaIndex (1,5,7),true,(64651/500000)⟩⟩, .regular ⟨.polynomial 20,[29, 545, 6, 11, 27, 549, 43],⟨areaIndex (1,3,7),true,(33329/125000)⟩⟩,
   .regular ⟨.polynomial 21,[528, 12, 26, 550, 27, 546, 44],⟨areaIndex (1,7,9),true,(272443/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 551, 529, 2, 19, 547, 51],⟨areaIndex (4,5,8),true,(141849/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(141849/1000000)⟩, ⟨areaIndex (1,7,9),true,(272443/1000000)⟩, ⟨areaIndex (1,3,7),true,(33329/125000)⟩,
   ⟨areaIndex (1,5,7),true,(64651/500000)⟩, ⟨areaIndex (5,8,9),true,(69231/500000)⟩, ⟨areaIndex (3,5,7),true,(25187/200000)⟩,
   ⟨areaIndex (0,7,9),true,(3219/25000)⟩, ⟨areaIndex (0,4,7),true,(248569/1000000)⟩, ⟨areaIndex (0,2,9),true,(173763/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(117387/1000000)⟩, ⟨areaIndex (7,8,9),true,(70239/500000)⟩, ⟨areaIndex (4,7,8),true,(114167/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 55,[67, 530, 30, 24, 66, 536, 522],⟨areaIndex (1,3,8),true,(65053/200000)⟩⟩, .regular ⟨.polynomial 69,[67, 38, 0],⟨areaIndex (0,1,3),true,(256961/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[68, 15, 41],⟨areaIndex (0,1,4),true,(207103/1000000)⟩⟩, .regular ⟨.polynomial 74,[17, 562, 551],⟨areaIndex (0,1,8),true,(340899/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 39, 49],⟨areaIndex (0,1,9),true,(231001/1000000)⟩⟩, .regular ⟨.polynomial 70,[569, 564, 17],⟨areaIndex (0,3,8),true,(154417/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 34, 536],⟨areaIndex (0,4,9),true,(736413/1000000)⟩⟩, .regular ⟨.polynomial 26,[45, 13, 535],⟨areaIndex (0,5,9),true,(340239/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[567, 14, 18],⟨areaIndex (0,8,9),true,(181119/500000)⟩⟩, .regular ⟨.polynomial 71,[11, 12, 14],⟨areaIndex (1,3,5),true,(521869/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[562, 558, 21],⟨areaIndex (1,4,8),true,(300167/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 529, 541],⟨areaIndex (1,8,9),false,(99679/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(99679/200000)⟩, ⟨areaIndex (1,4,8),true,(300167/1000000)⟩, ⟨areaIndex (1,3,5),true,(521869/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(181119/500000)⟩, ⟨areaIndex (0,5,9),true,(340239/1000000)⟩, ⟨areaIndex (0,4,9),true,(736413/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(154417/500000)⟩, ⟨areaIndex (0,1,9),true,(231001/1000000)⟩, ⟨areaIndex (0,1,8),true,(340899/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(207103/1000000)⟩, ⟨areaIndex (0,1,3),true,(256961/1000000)⟩, ⟨areaIndex (1,3,8),true,(65053/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 28,[1, 57, 542],⟨areaIndex (1,4,9),true,(753663/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 548, 13],⟨areaIndex (3,4,5),true,(88059/250000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 544, 18],⟨areaIndex (4,5,9),true,(373311/1000000)⟩⟩, .regular ⟨.polynomial 36,[38],⟨areaIndex (2,3,4),false,(16307/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,9, true⟩,[56, 564, 575, 30, 540, 4],⟨areaIndex (1,7,9),false,(417001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[57, 565, 576, 31, 11, 16],⟨areaIndex (3,7,8),true,(4957/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[58, 566, 577, 32, 36, 35, 550],⟨areaIndex (3,7,9),true,(106987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[59, 567, 578, 33, 32, 8],⟨areaIndex (4,7,8),true,(57191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[60, 568, 579, 34, 13, 7, 550],⟨areaIndex (4,7,9),true,(347861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[61, 569, 580, 35, 12, 66],⟨areaIndex (7,8,9),true,(141247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[545, 31, 35, 16, 545],⟨areaIndex (0,4,8),false,(210681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[546, 32, 36, 17, 18, 40, 10],⟨areaIndex (1,8,9),true,(366811/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(366811/1000000)⟩, ⟨areaIndex (0,4,8),false,(210681/500000)⟩, ⟨areaIndex (7,8,9),true,(141247/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(347861/1000000)⟩, ⟨areaIndex (4,7,8),true,(57191/500000)⟩, ⟨areaIndex (3,7,9),true,(106987/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4957/40000)⟩, ⟨areaIndex (1,7,9),false,(417001/1000000)⟩, ⟨areaIndex (2,3,4),false,(16307/25000)⟩,
   ⟨areaIndex (4,5,9),true,(373311/1000000)⟩, ⟨areaIndex (3,4,5),true,(88059/250000)⟩, ⟨areaIndex (1,4,9),true,(753663/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[547, 33, 37, 18, 32, 570, 46],⟨areaIndex (2,8,9),true,(215809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[62, 7, 584, 589, 587, 11, 25],⟨areaIndex (4,5,7),true,(163897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,8,9, false⟩,[63, 8, 585, 590, 61, 558],⟨areaIndex (7,8,9),false,(46499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[549, 6, 33, 34, 603, 54, 583],⟨areaIndex (1,2,7),true,(62379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[550, 558, 19, 41, 554, 552],⟨areaIndex (0,1,8),false,(475859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[551, 559, 20, 42, 26, 547],⟨areaIndex (1,4,8),false,(204169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[548, 9, 31, 582, 603, 592, 22],⟨areaIndex (0,5,7),true,(118789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[549, 561, 7, 20, 29, 554, 49],⟨areaIndex (0,3,8),false,(401063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[550, 562, 8, 21, 605, 594, 24],⟨areaIndex (0,5,8),true,(176239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[551, 563, 9, 22, 28, 555],⟨areaIndex (0,8,9),false,(116929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[552, 564, 10, 23, 553, 51],⟨areaIndex (1,3,8),false,(228811/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[553, 565, 11, 24, 50, 20],⟨areaIndex (4,5,8),true,(35671/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(35671/250000)⟩, ⟨areaIndex (1,3,8),false,(228811/500000)⟩, ⟨areaIndex (0,8,9),false,(116929/250000)⟩,
   ⟨areaIndex (0,5,8),true,(176239/1000000)⟩, ⟨areaIndex (0,3,8),false,(401063/1000000)⟩, ⟨areaIndex (0,5,7),true,(118789/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(204169/500000)⟩, ⟨areaIndex (0,1,8),false,(475859/1000000)⟩, ⟨areaIndex (1,2,7),true,(62379/500000)⟩,
   ⟨areaIndex (7,8,9),false,(46499/200000)⟩, ⟨areaIndex (4,5,7),true,(163897/1000000)⟩, ⟨areaIndex (2,8,9),true,(215809/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 59,[595, 16],⟨areaIndex (0,3,4),true,(89279/125000)⟩⟩, .regular ⟨.polynomial 40,[601, 6, 42],⟨areaIndex (0,3,5),true,(84431/250000)⟩⟩,
   .regular ⟨.polynomial 41,[602, 597, 20],⟨areaIndex (0,3,8),true,(12397/40000)⟩⟩, .regular ⟨.polynomial 78,[52, 30, 569],⟨areaIndex (0,4,9),true,(148069/200000)⟩⟩,
   .regular ⟨.polynomial 82,[9, 46, 568],⟨areaIndex (0,5,9),true,(340549/1000000)⟩⟩, .regular ⟨.polynomial 42,[600, 47, 19],⟨areaIndex (0,8,9),true,(363007/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 594, 586],⟨areaIndex (1,2,4),true,(155379/500000)⟩⟩, .regular ⟨.polynomial 2,[42, 32, 52],⟨areaIndex (1,3,4),true,(742819/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[596, 592, 24],⟨areaIndex (1,4,8),true,(150191/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 21, 575],⟨areaIndex (1,4,9),true,(760193/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[590, 587, 20],⟨areaIndex (2,4,5),true,(349897/1000000)⟩⟩, .regular ⟨.polynomial 45,[590, 22, 577],⟨areaIndex (2,4,9),true,(401809/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(401809/1000000)⟩, ⟨areaIndex (2,4,5),true,(349897/1000000)⟩, ⟨areaIndex (1,4,9),true,(760193/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(150191/500000)⟩, ⟨areaIndex (1,3,4),true,(742819/1000000)⟩, ⟨areaIndex (1,2,4),true,(155379/500000)⟩,
   ⟨areaIndex (0,8,9),true,(363007/1000000)⟩, ⟨areaIndex (0,5,9),true,(340549/1000000)⟩, ⟨areaIndex (0,4,9),true,(148069/200000)⟩,
   ⟨areaIndex (0,3,8),true,(12397/40000)⟩, ⟨areaIndex (0,3,5),true,(84431/250000)⟩, ⟨areaIndex (0,3,4),true,(89279/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 46,[57, 583, 12],⟨areaIndex (3,4,5),true,(353071/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 579, 53],⟨areaIndex (4,5,9),true,(187073/500000)⟩⟩,
   .regular ⟨.polynomial 83,[12, 609, 614, 17, 18],⟨areaIndex (0,5,7),true,(119179/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 68, 607, 7, 569],⟨areaIndex (1,2,3),true,(7481/62500)⟩⟩,
   .regular ⟨.polynomial 5,[621, 588, 15, 598, 36],⟨areaIndex (0,3,9),true,(27421/200000)⟩⟩, .regular ⟨.polynomial 49,[1, 589, 9, 599, 37],⟨areaIndex (1,3,9),true,(61487/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 586, 0, 589, 19],⟨areaIndex (3,5,9),true,(131047/1000000)⟩⟩, .regular ⟨.polynomial 72,[52, 5, 617, 9, 577],⟨areaIndex (1,4,5),true,(168433/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[615, 57, 62, 604, 29],⟨areaIndex (0,1,7),true,(40121/250000)⟩⟩, .regular ⟨.polynomial 51,[53, 66, 18, 12, 22],⟨areaIndex (0,4,8),true,(290879/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 606, 617, 57, 29],⟨areaIndex (3,7,8),true,(124139/1000000)⟩⟩, .regular ⟨.polynomial 52,[1, 607, 618, 14, 30],⟨areaIndex (4,7,8),true,(115553/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(115553/1000000)⟩, ⟨areaIndex (3,7,8),true,(124139/1000000)⟩, ⟨areaIndex (0,4,8),true,(290879/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(40121/250000)⟩, ⟨areaIndex (1,4,5),true,(168433/1000000)⟩, ⟨areaIndex (3,5,9),true,(131047/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(61487/500000)⟩, ⟨areaIndex (0,3,9),true,(27421/200000)⟩, ⟨areaIndex (1,2,3),true,(7481/62500)⟩,
   ⟨areaIndex (0,5,7),true,(119179/1000000)⟩, ⟨areaIndex (4,5,9),true,(187073/500000)⟩, ⟨areaIndex (3,4,5),true,(353071/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 79,[619, 36, 18, 608, 31],⟨areaIndex (7,8,9),true,(17829/125000)⟩⟩, .regular ⟨.polynomial 77,[22, 591, 3, 593, 27],⟨areaIndex (3,4,8),true,(119463/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[57, 14, 22, 618, 580],⟨areaIndex (0,2,9),true,(181333/1000000)⟩⟩, .regular ⟨.polynomial 16,[19, 622, 1, 6, 18, 627, 28],⟨areaIndex (0,4,7),true,(126949/500000)⟩⟩,
   .regular ⟨.polynomial 80,[596, 7, 40, 628, 10, 623, 29],⟨areaIndex (0,7,9),true,(2643/20000)⟩⟩, .regular ⟨.polynomial 66,[593, 26, 46, 32, 10, 624, 31],⟨areaIndex (3,5,7),true,(25599/200000)⟩⟩,
   .regular ⟨.polynomial 19,[601, 20, 598, 10, 11, 21, 585],⟨areaIndex (5,8,9),true,(70509/500000)⟩⟩, .regular ⟨.polynomial 53,[18, 10, 629, 69, 29, 619, 590],⟨areaIndex (1,5,7),true,(133163/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 616, 6, 11, 29, 620, 45],⟨areaIndex (1,3,7),true,(33943/125000)⟩⟩, .regular ⟨.polynomial 21,[599, 12, 27, 621, 29, 617, 46],⟨areaIndex (1,7,9),true,(8717/31250)⟩⟩,
   .regular ⟨.polynomial 54,[3, 622, 600, 2, 20, 618, 53],⟨areaIndex (4,5,8),true,(14459/100000)⟩⟩, .regular ⟨.polynomial 55,[69, 601, 32, 25, 67, 607, 593],⟨areaIndex (1,3,8),true,(165497/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(165497/500000)⟩, ⟨areaIndex (4,5,8),true,(14459/100000)⟩, ⟨areaIndex (1,7,9),true,(8717/31250)⟩,
   ⟨areaIndex (1,3,7),true,(33943/125000)⟩, ⟨areaIndex (1,5,7),true,(133163/1000000)⟩, ⟨areaIndex (5,8,9),true,(70509/500000)⟩,
   ⟨areaIndex (3,5,7),true,(25599/200000)⟩, ⟨areaIndex (0,7,9),true,(2643/20000)⟩, ⟨areaIndex (0,4,7),true,(126949/500000)⟩,
   ⟨areaIndex (0,2,9),true,(181333/1000000)⟩, ⟨areaIndex (3,4,8),true,(119463/1000000)⟩, ⟨areaIndex (7,8,9),true,(17829/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 84,[634, 11, 22, 631, 31, 12, 594],⟨areaIndex (5,7,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 69,[69, 41, 1],⟨areaIndex (0,1,3),true,(27083/100000)⟩⟩,
   .regular ⟨.polynomial 81,[70, 16, 44],⟨areaIndex (0,1,4),true,(2793/12500)⟩⟩, .regular ⟨.polynomial 74,[18, 634, 623],⟨areaIndex (0,1,8),true,(86621/250000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 42, 52],⟨areaIndex (0,1,9),true,(245579/1000000)⟩⟩, .regular ⟨.polynomial 85,[641, 26, 11],⟨areaIndex (0,3,5),true,(170087/500000)⟩⟩,
   .regular ⟨.polynomial 70,[642, 637, 19],⟨areaIndex (0,3,8),true,(310139/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 37, 609],⟨areaIndex (0,4,9),true,(373443/500000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 15, 608],⟨areaIndex (0,5,9),true,(344329/1000000)⟩⟩, .regular ⟨.polynomial 27,[640, 16, 20],⟨areaIndex (0,8,9),true,(183891/500000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 14, 16],⟨areaIndex (1,3,5),true,(266351/500000)⟩⟩, .regular ⟨.polynomial 57,[635, 631, 23],⟨areaIndex (1,4,8),true,(301553/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(301553/1000000)⟩, ⟨areaIndex (1,3,5),true,(266351/500000)⟩, ⟨areaIndex (0,8,9),true,(183891/500000)⟩,
   ⟨areaIndex (0,5,9),true,(344329/1000000)⟩, ⟨areaIndex (0,4,9),true,(373443/500000)⟩, ⟨areaIndex (0,3,8),true,(310139/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(170087/500000)⟩, ⟨areaIndex (0,1,9),true,(245579/1000000)⟩, ⟨areaIndex (0,1,8),true,(86621/250000)⟩,
   ⟨areaIndex (0,1,4),true,(2793/12500)⟩, ⟨areaIndex (0,1,3),true,(27083/100000)⟩, ⟨areaIndex (5,7,8),true,(19871/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 28,[0, 60, 614],⟨areaIndex (1,4,9),true,(190341/250000)⟩⟩, .regular ⟨.polynomial 86,[17, 633, 12],⟨areaIndex (1,5,8),true,(162759/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 616, 19],⟨areaIndex (4,5,9),true,(23663/62500)⟩⟩, .regular ⟨.polynomial 36,[40],⟨areaIndex (2,3,4),false,(650103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[59, 636, 647, 31, 9, 16],⟨areaIndex (3,7,8),true,(1253/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[60, 637, 648, 32, 31, 5],⟨areaIndex (4,7,8),true,(57891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[61, 638, 649, 33, 10, 5, 620],⟨areaIndex (4,7,9),true,(70283/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[62, 639, 650, 34, 9, 67],⟨areaIndex (7,8,9),true,(28713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[615, 30, 34, 13, 615],⟨areaIndex (0,4,8),false,(417981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[616, 31, 35, 14, 16, 39, 8],⟨areaIndex (1,8,9),true,(373847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[617, 32, 36, 15, 31, 640, 46],⟨areaIndex (2,8,9),true,(109223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[63, 6, 654, 659, 17, 62],⟨areaIndex (0,5,7),true,(119747/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(119747/1000000)⟩, ⟨areaIndex (2,8,9),true,(109223/500000)⟩, ⟨areaIndex (1,8,9),true,(373847/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(417981/1000000)⟩, ⟨areaIndex (7,8,9),true,(28713/200000)⟩, ⟨areaIndex (4,7,9),true,(70283/200000)⟩,
   ⟨areaIndex (4,7,8),true,(57891/500000)⟩, ⟨areaIndex (3,7,8),true,(1253/10000)⟩, ⟨areaIndex (2,3,4),false,(650103/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(23663/62500)⟩, ⟨areaIndex (1,5,8),true,(162759/500000)⟩, ⟨areaIndex (1,4,9),true,(190341/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,8,9, false⟩,[64, 7, 655, 660, 62, 628],⟨areaIndex (7,8,9),false,(5731/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[619, 6, 32, 33, 673, 54, 653],⟨areaIndex (1,2,7),true,(31427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[620, 628, 16, 40, 624, 622],⟨areaIndex (0,1,8),false,(29741/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[621, 629, 17, 41, 24, 617],⟨areaIndex (1,4,8),false,(400993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[618, 630, 6, 16, 26, 623, 47],⟨areaIndex (0,3,8),false,(397869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[619, 631, 7, 17, 674, 663, 20],⟨areaIndex (0,5,8),true,(178007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[620, 632, 8, 18, 25, 624],⟨areaIndex (0,8,9),false,(464827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[621, 633, 9, 19, 622, 49],⟨areaIndex (1,3,8),false,(56927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[622, 634, 10, 20, 48, 17],⟨areaIndex (4,5,8),true,(72813/500000)⟩⟩, .regular ⟨.polynomial 1,[26, 47, 43],⟨areaIndex (0,3,4),true,(720481/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[670, 10, 40],⟨areaIndex (0,3,5),true,(170371/500000)⟩⟩, .regular ⟨.polynomial 41,[671, 666, 18],⟨areaIndex (0,3,8),true,(3113/10000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3113/10000)⟩, ⟨areaIndex (0,3,5),true,(170371/500000)⟩, ⟨areaIndex (0,3,4),true,(720481/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(72813/500000)⟩, ⟨areaIndex (1,3,8),false,(56927/125000)⟩, ⟨areaIndex (0,8,9),false,(464827/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(178007/1000000)⟩, ⟨areaIndex (0,3,8),false,(397869/1000000)⟩, ⟨areaIndex (1,4,8),false,(400993/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(29741/62500)⟩, ⟨areaIndex (1,2,7),true,(31427/250000)⟩, ⟨areaIndex (7,8,9),false,(5731/25000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 78,[50, 26, 638],⟨areaIndex (0,4,9),true,(751661/1000000)⟩⟩, .regular ⟨.polynomial 42,[668, 44, 17],⟨areaIndex (0,8,9),true,(73743/200000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 662, 654],⟨areaIndex (1,2,4),true,(77927/250000)⟩⟩, .regular ⟨.polynomial 2,[39, 27, 49],⟨areaIndex (1,3,4),true,(75201/100000)⟩⟩,
   .regular ⟨.polynomial 62,[664, 660, 22],⟨areaIndex (1,4,8),true,(150891/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 19, 643],⟨areaIndex (1,4,9),true,(768629/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[657, 19, 644],⟨areaIndex (2,4,9),true,(202223/500000)⟩⟩, .regular ⟨.polynomial 47,[10, 645, 48],⟨areaIndex (4,5,9),true,(94911/250000)⟩⟩,
   .regular ⟨.polynomial 83,[9, 675, 680, 14, 15],⟨areaIndex (0,5,7),true,(24251/200000)⟩⟩, .regular ⟨.polynomial 4,[6, 63, 673, 5, 635],⟨areaIndex (1,2,3),true,(121437/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[44, 650, 10, 64, 14],⟨areaIndex (0,3,9),true,(34841/250000)⟩⟩, .regular ⟨.polynomial 49,[1, 655, 7, 665, 31],⟨areaIndex (1,3,9),true,(2499/20000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(2499/20000)⟩, ⟨areaIndex (0,3,9),true,(34841/250000)⟩, ⟨areaIndex (1,2,3),true,(121437/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(24251/200000)⟩, ⟨areaIndex (4,5,9),true,(94911/250000)⟩, ⟨areaIndex (2,4,9),true,(202223/500000)⟩,
   ⟨areaIndex (1,4,9),true,(768629/1000000)⟩, ⟨areaIndex (1,4,8),true,(150891/500000)⟩, ⟨areaIndex (1,3,4),true,(75201/100000)⟩,
   ⟨areaIndex (1,2,4),true,(77927/250000)⟩, ⟨areaIndex (0,8,9),true,(73743/200000)⟩, ⟨areaIndex (0,4,9),true,(751661/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 6,[37, 652, 0, 655, 16],⟨areaIndex (3,5,9),true,(67149/500000)⟩⟩, .regular ⟨.polynomial 72,[46, 5, 683, 7, 643],⟨areaIndex (1,4,5),true,(44417/250000)⟩⟩,
   .regular ⟨.polynomial 76,[681, 52, 57, 670, 25],⟨areaIndex (0,1,7),true,(20847/125000)⟩⟩, .regular ⟨.polynomial 51,[47, 61, 15, 10, 19],⟨areaIndex (0,4,8),true,(297171/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 672, 683, 52, 25],⟨areaIndex (3,7,8),true,(15691/125000)⟩⟩, .regular ⟨.polynomial 52,[1, 673, 684, 12, 26],⟨areaIndex (4,7,8),true,(117057/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[685, 32, 16, 674, 27],⟨areaIndex (7,8,9),true,(36281/250000)⟩⟩, .regular ⟨.polynomial 77,[19, 657, 3, 659, 24],⟨areaIndex (3,4,8),true,(121739/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 663, 42, 0, 24],⟨areaIndex (4,5,8),true,(74321/500000)⟩⟩, .regular ⟨.polynomial 12,[52, 14, 20, 685, 647],⟨areaIndex (0,2,9),true,(18981/100000)⟩⟩,
   .regular ⟨.polynomial 88,[19, 65, 15, 7, 686, 66, 648],⟨areaIndex (0,2,7),true,(74171/500000)⟩⟩, .regular ⟨.polynomial 16,[19, 690, 3, 8, 18, 695, 27],⟨areaIndex (0,4,7),true,(10391/40000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(10391/40000)⟩, ⟨areaIndex (0,2,7),true,(74171/500000)⟩, ⟨areaIndex (0,2,9),true,(18981/100000)⟩,
   ⟨areaIndex (4,5,8),true,(74321/500000)⟩, ⟨areaIndex (3,4,8),true,(121739/1000000)⟩, ⟨areaIndex (7,8,9),true,(36281/250000)⟩,
   ⟨areaIndex (4,7,8),true,(117057/1000000)⟩, ⟨areaIndex (3,7,8),true,(15691/125000)⟩, ⟨areaIndex (0,4,8),true,(297171/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(20847/125000)⟩, ⟨areaIndex (1,4,5),true,(44417/250000)⟩, ⟨areaIndex (3,5,9),true,(67149/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 80,[664, 9, 38, 696, 12, 691, 28],⟨areaIndex (0,7,9),true,(27183/200000)⟩⟩, .regular ⟨.polynomial 19,[668, 19, 665, 11, 12, 20, 652],⟨areaIndex (5,8,9),true,(144167/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 682, 6, 11, 26, 686, 41],⟨areaIndex (1,3,7),true,(278143/1000000)⟩⟩, .regular ⟨.polynomial 21,[665, 12, 25, 687, 26, 683, 42],⟨areaIndex (1,7,9),true,(71597/250000)⟩⟩,
   .regular ⟨.polynomial 55,[62, 666, 28, 22, 60, 672, 658],⟨areaIndex (1,3,8),true,(42153/125000)⟩⟩, .regular ⟨.polynomial 81,[61, 13, 37],⟨areaIndex (0,1,4),true,(121331/500000)⟩⟩,
   .regular ⟨.polynomial 74,[15, 697, 686],⟨areaIndex (0,1,8),true,(44097/125000)⟩⟩, .regular ⟨.polynomial 75,[0, 36, 45],⟨areaIndex (0,1,9),true,(65449/250000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 8, 684],⟨areaIndex (0,2,4),true,(501117/1000000)⟩⟩, .regular ⟨.polynomial 24,[33, 17, 13],⟨areaIndex (0,3,4),true,(73021/100000)⟩⟩,
   .regular ⟨.polynomial 70,[706, 701, 17],⟨areaIndex (0,3,8),true,(38941/125000)⟩⟩, .regular ⟨.polynomial 25,[19, 33, 673],⟨areaIndex (0,4,9),true,(379443/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(379443/500000)⟩, ⟨areaIndex (0,3,8),true,(38941/125000)⟩, ⟨areaIndex (0,3,4),true,(73021/100000)⟩,
   ⟨areaIndex (0,2,4),true,(501117/1000000)⟩, ⟨areaIndex (0,1,9),true,(65449/250000)⟩, ⟨areaIndex (0,1,8),true,(44097/125000)⟩,
   ⟨areaIndex (0,1,4),true,(121331/500000)⟩, ⟨areaIndex (1,3,8),true,(42153/125000)⟩, ⟨areaIndex (1,7,9),true,(71597/250000)⟩,
   ⟨areaIndex (1,3,7),true,(278143/1000000)⟩, ⟨areaIndex (5,8,9),true,(144167/1000000)⟩, ⟨areaIndex (0,7,9),true,(27183/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 26,[27, 11, 672],⟨areaIndex (0,5,9),true,(35017/100000)⟩⟩, .regular ⟨.polynomial 27,[704, 12, 18],⟨areaIndex (0,8,9),true,(374039/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[9, 33, 18],⟨areaIndex (1,3,4),true,(152149/200000)⟩⟩, .regular ⟨.polynomial 57,[699, 695, 21],⟨areaIndex (1,4,8),true,(303057/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 54, 678],⟨areaIndex (1,4,9),true,(48119/62500)⟩⟩, .regular ⟨.polynomial 31,[21, 684, 20],⟨areaIndex (3,4,5),true,(363381/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 680, 16],⟨areaIndex (4,5,9),true,(385809/1000000)⟩⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,3,5),false,(636619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[53, 700, 711, 29, 10, 5, 24],⟨areaIndex (3,4,7),true,(182771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[54, 701, 712, 30, 34, 33, 685],⟨areaIndex (3,7,9),true,(21661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[55, 702, 713, 31, 10, 5, 684],⟨areaIndex (4,7,9),true,(355431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[678, 27, 31, 12, 25, 701, 40],⟨areaIndex (2,8,9),true,(3459/15625)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(3459/15625)⟩, ⟨areaIndex (4,7,9),true,(355431/1000000)⟩, ⟨areaIndex (3,7,9),true,(21661/200000)⟩,
   ⟨areaIndex (3,4,7),true,(182771/500000)⟩, ⟨areaIndex (2,3,5),false,(636619/1000000)⟩, ⟨areaIndex (4,5,9),true,(385809/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(363381/1000000)⟩, ⟨areaIndex (1,4,9),true,(48119/62500)⟩, ⟨areaIndex (1,4,8),true,(303057/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(152149/200000)⟩, ⟨areaIndex (0,8,9),true,(374039/1000000)⟩, ⟨areaIndex (0,5,9),true,(35017/100000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[678, 686, 10, 32, 678],⟨areaIndex (0,4,8),false,(206373/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(206373/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(121331/500000)⟩, ⟨areaIndex (0,1,7),true,(20847/125000)⟩,
   ⟨areaIndex (0,1,8),true,(44097/125000)⟩, ⟨areaIndex (0,1,9),true,(65449/250000)⟩, ⟨areaIndex (0,2,4),true,(501117/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(73021/100000)⟩, ⟨areaIndex (0,3,8),true,(38941/125000)⟩, ⟨areaIndex (0,3,9),true,(34841/250000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(10391/40000)⟩, ⟨areaIndex (0,4,8),false,(206373/500000)⟩,
   ⟨areaIndex (0,4,9),true,(379443/500000)⟩, ⟨areaIndex (0,5,9),true,(35017/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(152149/200000)⟩, ⟨areaIndex (1,3,7),true,(278143/1000000)⟩, ⟨areaIndex (1,3,9),true,(2499/20000)⟩,
   ⟨areaIndex (1,4,8),true,(303057/1000000)⟩, ⟨areaIndex (1,4,9),true,(48119/62500)⟩, ⟨areaIndex (1,7,9),true,(71597/250000)⟩,
   ⟨areaIndex (2,3,5),false,(636619/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(3459/15625)⟩,
   ⟨areaIndex (3,4,5),true,(363381/1000000)⟩, ⟨areaIndex (3,4,7),true,(182771/500000)⟩, ⟨areaIndex (3,4,8),true,(121739/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(67149/500000)⟩, ⟨areaIndex (3,7,9),true,(21661/200000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(385809/1000000)⟩, ⟨areaIndex (4,7,9),true,(355431/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hsub : exported.all (state56.contains) = true := by decide +kernel
  intro e he
  exact hb57 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmppStage1
