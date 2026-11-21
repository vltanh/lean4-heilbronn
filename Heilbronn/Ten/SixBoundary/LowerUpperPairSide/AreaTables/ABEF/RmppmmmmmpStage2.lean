module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(699413/1000000)), ((21139/200000),(35621/62500)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(35621/62500)), ((8409/20000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(722241/1000000)), ((212863/1000000),(754143/1000000)), ((203741/500000),(907/1000)), ((254691/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(581949/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(46929084527/62500000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(7276327037/12500000000)⟩, ⟨areaIndex (2,3,9),false,(467032783347/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩, ⟨areaIndex (1,5,9),false,(191162819911/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(35621/62500)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(31351360077/62500000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(844222774817/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(882416924699/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(94084861929/125000000000)⟩,
   ⟨areaIndex (0,1,5),false,(31351360077/62500000000)⟩, ⟨areaIndex (0,1,4),false,(35621/62500)⟩, ⟨areaIndex (0,1,3),false,(51107769027/62500000000)⟩,
   ⟨areaIndex (0,1,2),false,(271330978633/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83299225431/200000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(5223672963/12500000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (46929084527/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (7276327037/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (467032783347/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (962179783/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (433157209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191162819911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (35621/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (31351360077/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (844222774817/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (882416924699/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (94084861929/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (31351360077/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (35621/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (51107769027/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (271330978633/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83299225431/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (5223672963/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 3 4 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1156/625),[(0,5,9)]), ((1156/625),[(0,3,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation26 : Relation := .fan (0,1,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,5,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 7 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 7 0 4 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 8 2 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,1,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .six 2 5 1 3 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 7 8 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 8 0 4 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,2,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,3,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 48],⟨areaIndex (3,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[13, 52, 35],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 36, 34],⟨areaIndex (4,5,8),false,(396107/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 56, 59, 58, 11],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 37, 59, 48, 10],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩, .regular ⟨.polynomial 5,[60, 37, 59, 39, 8],⟨areaIndex (1,3,8),true,(177641/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 38, 51, 40, 9],⟨areaIndex (2,3,8),true,(22223/200000)⟩⟩, .regular ⟨.polynomial 7,[52, 40, 51, 43, 13],⟨areaIndex (3,5,9),true,(32817/200000)⟩⟩,
   .regular ⟨.polynomial 8,[80, 44, 72, 63, 27],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 9,[73, 1, 70, 45, 9],⟨areaIndex (0,3,5),true,(123991/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 2, 49, 46, 15],⟨areaIndex (4,5,9),true,(128479/1000000)⟩⟩, .regular ⟨.polynomial 11,[62, 43, 60, 45, 9],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(128479/1000000)⟩, ⟨areaIndex (0,3,5),true,(123991/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(32817/200000)⟩, ⟨areaIndex (2,3,8),true,(22223/200000)⟩,
   ⟨areaIndex (1,3,8),true,(177641/1000000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(396107/1000000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (3,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 1, 51, 45, 13],⟨areaIndex (2,4,9),true,(27573/250000)⟩⟩, .regular ⟨.polynomial 13,[68, 76, 49, 83, 4, 79, 24],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 62, 46, 66, 48, 64, 11],⟨areaIndex (1,3,7),true,(4367/40000)⟩⟩, .regular ⟨.polynomial 15,[70, 52, 48, 72, 10, 57, 23],⟨areaIndex (2,3,7),true,(112319/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 58, 55, 51, 60, 46, 21],⟨areaIndex (4,7,9),true,(105749/1000000)⟩⟩, .regular ⟨.polynomial 17,[84, 83, 1],⟨areaIndex (0,2,3),true,(298319/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[30, 12, 52],⟨areaIndex (1,4,8),false,(38979/62500)⟩⟩, .regular ⟨.polynomial 19,[12, 60, 53],⟨areaIndex (2,3,4),true,(59423/200000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 52, 8],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩, .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [90, 2] ⟨areaIndex (0,1,4),true,(108909/1000000)⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(140577/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(140577/200000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩, ⟨areaIndex (0,1,4),true,(108909/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(59423/200000)⟩, ⟨areaIndex (1,4,8),false,(38979/62500)⟩,
   ⟨areaIndex (0,2,3),true,(298319/1000000)⟩, ⟨areaIndex (4,7,9),true,(105749/1000000)⟩, ⟨areaIndex (2,3,7),true,(112319/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(4367/40000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩, ⟨areaIndex (2,4,9),true,(27573/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[67],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[51, 10, 91, 95, 87, 74, 57],⟨areaIndex (5,7,8),true,(114153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[49, 74, 86, 96, 8, 22, 19],⟨areaIndex (2,3,7),true,(7923/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[49, 0, 93, 94, 91, 70, 6],⟨areaIndex (4,5,7),true,(1063/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[49, 70, 14, 95, 93, 72, 61],⟨areaIndex (3,7,9),true,(133979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[45, 12, 88, 15, 102, 87, 85],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[42, 64, 81, 24, 56, 55],⟨areaIndex (0,1,8),false,(683469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, false⟩,[43, 65, 82, 25, 42, 40],⟨areaIndex (1,5,8),false,(50233/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[44, 66, 83, 26, 88, 76, 19],⟨areaIndex (2,8,9),true,(48217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[45, 67, 84, 27, 24, 12],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[42, 17, 81, 86, 105, 98, 95],⟨areaIndex (0,5,7),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[3, 9, 83, 85, 91, 74, 2],⟨areaIndex (2,7,9),true,(114919/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(114919/1000000)⟩, ⟨areaIndex (0,5,7),true,(56171/500000)⟩, ⟨areaIndex (4,5,8),true,(100543/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(48217/500000)⟩, ⟨areaIndex (1,5,8),false,(50233/62500)⟩, ⟨areaIndex (0,1,8),false,(683469/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,9),true,(133979/1000000)⟩, ⟨areaIndex (4,5,7),true,(1063/8000)⟩,
   ⟨areaIndex (2,3,7),true,(7923/62500)⟩, ⟨areaIndex (5,7,8),true,(114153/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[43, 64, 83, 86, 91, 15, 69],⟨areaIndex (3,4,7),true,(319997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[44, 65, 84, 87, 31, 69, 68],⟨areaIndex (3,7,8),true,(20247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[45, 66, 85, 88, 89, 4, 67],⟨areaIndex (4,7,8),true,(111831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[14, 73, 80, 32, 16, 15],⟨areaIndex (2,5,8),false,(620653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 14, 78, 80, 113, 111, 109],⟨areaIndex (0,1,7),true,(12087/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,4, false⟩,[44, 7, 73, 75, 60, 105],⟨areaIndex (0,4,8),false,(562753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[45, 8, 74, 76, 108, 28, 7],⟨areaIndex (0,7,8),true,(48747/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[46, 9, 75, 77, 55, 34],⟨areaIndex (1,4,8),false,(590851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[47, 10, 76, 78, 55, 53],⟨areaIndex (1,5,8),false,(382419/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[48, 11, 77, 79, 25, 90],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[49, 12, 78, 80, 90, 33, 85],⟨areaIndex (2,8,9),true,(62739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[49, 76, 78, 81, 37, 111, 108],⟨areaIndex (0,5,8),true,(61039/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(61039/500000)⟩, ⟨areaIndex (2,8,9),true,(62739/500000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(382419/500000)⟩, ⟨areaIndex (1,4,8),false,(590851/1000000)⟩, ⟨areaIndex (0,7,8),true,(48747/500000)⟩,
   ⟨areaIndex (0,4,8),false,(562753/1000000)⟩, ⟨areaIndex (0,1,7),true,(12087/100000)⟩, ⟨areaIndex (2,5,8),false,(620653/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(111831/1000000)⟩, ⟨areaIndex (3,7,8),true,(20247/200000)⟩, ⟨areaIndex (3,4,7),true,(319997/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 24 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [109, 66] ⟨areaIndex (0,3,5),true,(32053/200000)⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [88, 25] ⟨areaIndex (2,4,9),true,(86487/500000)⟩,
   .regular ⟨.polynomial 0,[98, 12],⟨areaIndex (1,3,4),true,(140217/200000)⟩⟩, .regular ⟨.polynomial 26,[10, 8, 99],⟨areaIndex (0,1,8),true,(77841/250000)⟩⟩,
   .regular ⟨.polynomial 27,[118, 111, 23],⟨areaIndex (0,3,9),true,(319979/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 112, 81],⟨areaIndex (0,5,9),true,(149171/500000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 106, 96],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 30,[107, 103, 16],⟨areaIndex (1,4,8),true,(297831/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[106, 104, 30],⟨areaIndex (1,5,8),true,(300153/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 98, 91],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[100, 98, 30],⟨areaIndex (2,4,5),true,(2551/8000)⟩⟩, .regular ⟨.polynomial 34,[99, 23, 87],⟨areaIndex (2,5,9),true,(300919/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(300919/1000000)⟩, ⟨areaIndex (2,4,5),true,(2551/8000)⟩, ⟨areaIndex (2,3,4),true,(300009/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(300153/1000000)⟩, ⟨areaIndex (1,4,8),true,(297831/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(149171/500000)⟩, ⟨areaIndex (0,3,9),true,(319979/1000000)⟩, ⟨areaIndex (0,1,8),true,(77841/250000)⟩,
   ⟨areaIndex (1,3,4),true,(140217/200000)⟩, ⟨areaIndex (2,4,9),true,(86487/500000)⟩, ⟨areaIndex (0,3,5),true,(32053/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[94, 92, 26],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 56, 117, 10, 69],⟨areaIndex (1,2,3),true,(27167/250000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 110, 56, 114, 18],⟨areaIndex (1,3,7),true,(138311/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 96, 12, 107, 38],⟨areaIndex (1,3,9),true,(132481/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 96, 118, 98, 67],⟨areaIndex (1,3,8),true,(178773/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 97, 110, 99, 68],⟨areaIndex (2,3,8),true,(14309/125000)⟩⟩,
   .regular ⟨.polynomial 7,[111, 99, 110, 5, 41],⟨areaIndex (3,5,9),true,(12383/62500)⟩⟩, .regular ⟨.polynomial 8,[45, 6, 131, 16, 86],⟨areaIndex (1,4,5),true,(14197/125000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 102, 12, 7, 80],⟨areaIndex (4,5,8),true,(53619/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 2, 9, 8, 46],⟨areaIndex (4,5,9),true,(10453/50000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 35, 9, 137, 11, 136, 47],⟨areaIndex (0,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 41, 11, 8, 115, 121, 48],⟨areaIndex (1,7,9),true,(101573/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101573/1000000)⟩, ⟨areaIndex (0,4,7),true,(125947/1000000)⟩, ⟨areaIndex (4,5,9),true,(10453/50000)⟩,
   ⟨areaIndex (4,5,8),true,(53619/500000)⟩, ⟨areaIndex (1,4,5),true,(14197/125000)⟩, ⟨areaIndex (3,5,9),true,(12383/62500)⟩,
   ⟨areaIndex (2,3,8),true,(14309/125000)⟩, ⟨areaIndex (1,3,8),true,(178773/1000000)⟩, ⟨areaIndex (1,3,9),true,(132481/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(138311/1000000)⟩, ⟨areaIndex (1,2,3),true,(27167/250000)⟩, ⟨areaIndex (3,4,5),true,(286543/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[21, 36, 105, 42, 8, 114, 80],⟨areaIndex (2,3,7),true,(139011/1000000)⟩⟩, .regular ⟨.polynomial 39,[137, 44, 3, 139, 19, 36, 89],⟨areaIndex (3,5,7),true,(144717/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 116, 14, 37, 118, 46, 51],⟨areaIndex (4,7,9),true,(177817/1000000)⟩⟩, .regular ⟨.polynomial 40,[120, 104, 15, 109, 119, 6, 76],⟨areaIndex (2,4,8),true,(23551/250000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 142, 13],⟨areaIndex (0,1,3),true,(352181/1000000)⟩⟩, .regular ⟨.polynomial 17,[144, 143, 4],⟨areaIndex (0,2,3),true,(325011/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[90, 22, 112],⟨areaIndex (1,3,8),false,(251737/500000)⟩⟩, .regular ⟨.polynomial 19,[13, 3, 113],⟨areaIndex (2,3,4),true,(75419/250000)⟩⟩,
   .regular ⟨.polynomial 20,[114, 112, 11],⟨areaIndex (3,4,5),true,(146619/500000)⟩⟩, .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [29, 37] ⟨areaIndex (0,1,4),true,(13153/100000)⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(353381/500000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(174581/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(174581/250000)⟩, ⟨areaIndex (2,3,5),false,(353381/500000)⟩, ⟨areaIndex (0,1,4),true,(13153/100000)⟩,
   ⟨areaIndex (3,4,5),true,(146619/500000)⟩, ⟨areaIndex (2,3,4),true,(75419/250000)⟩, ⟨areaIndex (1,3,8),false,(251737/500000)⟩,
   ⟨areaIndex (0,2,3),true,(325011/1000000)⟩, ⟨areaIndex (0,1,3),true,(352181/1000000)⟩, ⟨areaIndex (2,4,8),true,(23551/250000)⟩,
   ⟨areaIndex (4,7,9),true,(177817/1000000)⟩, ⟨areaIndex (3,5,7),true,(144717/1000000)⟩, ⟨areaIndex (2,3,7),true,(139011/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[25],⟨areaIndex (2,3,4),false,(5449/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[111, 22, 151, 44, 37, 28, 117],⟨areaIndex (5,7,8),true,(121477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[55, 134, 43, 45, 8, 24, 20],⟨areaIndex (2,3,7),true,(34783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[109, 0, 153, 154, 151, 28, 6],⟨areaIndex (4,5,7),true,(137909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[109, 130, 17, 155, 35, 132, 121],⟨areaIndex (3,7,9),true,(138493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[105, 14, 148, 18, 162, 34, 145],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[102, 124, 34, 25, 22, 9],⟨areaIndex (4,5,8),true,(27367/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[99, 16, 19, 143, 162, 155, 37],⟨areaIndex (0,5,7),true,(114353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[47, 6, 140, 142, 30, 137, 26],⟨areaIndex (2,3,7),true,(146803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[48, 7, 141, 143, 149, 33, 46],⟨areaIndex (2,7,9),true,(12223/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[101, 122, 22, 144, 43, 13, 127],⟨areaIndex (3,4,7),true,(321581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[102, 123, 23, 145, 30, 127, 126],⟨areaIndex (3,7,8),true,(20269/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20269/200000)⟩, ⟨areaIndex (3,4,7),true,(321581/1000000)⟩, ⟨areaIndex (2,7,9),true,(12223/100000)⟩,
   ⟨areaIndex (2,3,7),true,(146803/1000000)⟩, ⟨areaIndex (0,5,7),true,(114353/1000000)⟩, ⟨areaIndex (4,5,8),true,(27367/250000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,9),true,(138493/1000000)⟩, ⟨areaIndex (4,5,7),true,(137909/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34783/250000)⟩, ⟨areaIndex (5,7,8),true,(121477/1000000)⟩, ⟨areaIndex (2,3,4),false,(5449/8000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[103, 124, 24, 146, 40, 5, 125],⟨areaIndex (4,7,8),true,(114679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 23, 137, 4, 170, 20, 168],⟨areaIndex (0,1,7),true,(1986/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[101, 7, 130, 132, 164, 27, 6],⟨areaIndex (0,7,8),true,(4067/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[102, 8, 131, 133, 111, 31],⟨areaIndex (1,4,8),false,(590403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[103, 9, 132, 134, 20, 145],⟨areaIndex (2,3,8),true,(57369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[104, 10, 133, 135, 18, 17],⟨areaIndex (2,5,8),false,(592499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[105, 11, 134, 136, 146, 52, 42],⟨areaIndex (2,8,9),true,(27799/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[105, 132, 134, 137, 54, 167, 49],⟨areaIndex (0,5,8),true,(12953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[106, 133, 135, 138, 11, 146, 10],⟨areaIndex (2,7,8),true,(52063/500000)⟩⟩, .support 24 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [51, 123] ⟨areaIndex (0,3,5),true,(10711/62500)⟩,
   .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 22] ⟨areaIndex (2,4,9),true,(37461/200000)⟩, .regular ⟨.polynomial 0,[155, 11],⟨areaIndex (1,3,4),true,(140239/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(140239/200000)⟩, ⟨areaIndex (2,4,9),true,(37461/200000)⟩, ⟨areaIndex (0,3,5),true,(10711/62500)⟩,
   ⟨areaIndex (2,7,8),true,(52063/500000)⟩, ⟨areaIndex (0,5,8),true,(12953/100000)⟩, ⟨areaIndex (2,8,9),true,(27799/200000)⟩,
   ⟨areaIndex (2,5,8),false,(592499/1000000)⟩, ⟨areaIndex (2,3,8),true,(57369/500000)⟩, ⟨areaIndex (1,4,8),false,(590403/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4067/40000)⟩, ⟨areaIndex (0,1,7),true,(1986/15625)⟩, ⟨areaIndex (4,7,8),true,(114679/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[10, 9, 156],⟨areaIndex (0,1,8),true,(321779/1000000)⟩⟩, .regular ⟨.polynomial 27,[175, 168, 20],⟨areaIndex (0,3,9),true,(324493/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 169, 138],⟨areaIndex (0,5,9),true,(300353/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 163, 153],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 30,[164, 160, 15],⟨areaIndex (1,4,8),true,(300679/1000000)⟩⟩, .regular ⟨.polynomial 31,[163, 161, 27],⟨areaIndex (1,5,8),true,(307477/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 38, 148],⟨areaIndex (2,3,4),true,(150971/500000)⟩⟩, .regular ⟨.polynomial 33,[157, 155, 27],⟨areaIndex (2,4,5),true,(323909/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[156, 22, 144],⟨areaIndex (2,5,9),true,(30823/100000)⟩⟩, .regular ⟨.polynomial 2,[151, 149, 26],⟨areaIndex (3,4,5),true,(73867/250000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 54, 174, 10, 126],⟨areaIndex (1,2,3),true,(117467/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 167, 54, 171, 19],⟨areaIndex (1,3,7),true,(34653/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(34653/250000)⟩, ⟨areaIndex (1,2,3),true,(117467/1000000)⟩, ⟨areaIndex (3,4,5),true,(73867/250000)⟩,
   ⟨areaIndex (2,5,9),true,(30823/100000)⟩, ⟨areaIndex (2,4,5),true,(323909/1000000)⟩, ⟨areaIndex (2,3,4),true,(150971/500000)⟩,
   ⟨areaIndex (1,5,8),true,(307477/1000000)⟩, ⟨areaIndex (1,4,8),true,(300679/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,5,9),true,(300353/1000000)⟩, ⟨areaIndex (0,3,9),true,(324493/1000000)⟩, ⟨areaIndex (0,1,8),true,(321779/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[1, 153, 12, 164, 35],⟨areaIndex (1,3,9),true,(8991/62500)⟩⟩, .regular ⟨.polynomial 5,[13, 153, 175, 155, 124],⟨areaIndex (1,3,8),true,(17879/100000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 154, 167, 156, 125],⟨areaIndex (2,3,8),true,(114781/1000000)⟩⟩, .regular ⟨.polynomial 7,[168, 156, 167, 5, 38],⟨areaIndex (3,5,9),true,(105473/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 6, 188, 16, 143],⟨areaIndex (1,4,5),true,(122607/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 157, 11, 159, 46],⟨areaIndex (4,5,8),true,(7021/62500)⟩⟩,
   .regular ⟨.polynomial 13,[18, 34, 8, 28, 1, 192, 137],⟨areaIndex (0,4,7),true,(130423/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 37, 10, 7, 171, 177, 44],⟨areaIndex (1,7,9),true,(106931/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 170, 11, 33, 172, 40, 45],⟨areaIndex (4,7,9),true,(3723/20000)⟩⟩, .regular ⟨.polynomial 40,[174, 158, 12, 163, 173, 3, 130],⟨areaIndex (2,4,8),true,(47811/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 189, 1],⟨areaIndex (0,4,9),true,(409573/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 1, 165],⟨areaIndex (2,3,4),true,(303403/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(303403/1000000)⟩, ⟨areaIndex (0,4,9),true,(409573/1000000)⟩, ⟨areaIndex (2,4,8),true,(47811/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3723/20000)⟩, ⟨areaIndex (1,7,9),true,(106931/1000000)⟩, ⟨areaIndex (0,4,7),true,(130423/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(7021/62500)⟩, ⟨areaIndex (1,4,5),true,(122607/1000000)⟩, ⟨areaIndex (3,5,9),true,(105473/500000)⟩,
   ⟨areaIndex (2,3,8),true,(114781/1000000)⟩, ⟨areaIndex (1,3,8),true,(17879/100000)⟩, ⟨areaIndex (1,3,9),true,(8991/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[166, 164, 6],⟨areaIndex (3,4,5),true,(9323/31250)⟩⟩, .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 33] ⟨areaIndex (0,1,4),true,(13607/100000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(117467/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(21927/31250)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(696597/1000000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (2,3,4),false,(676091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[164, 18, 204, 40, 34, 24, 170],⟨areaIndex (5,7,8),true,(1931/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[161, 46, 205, 206, 203, 23, 6],⟨areaIndex (4,5,7),true,(4343/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[161, 182, 13, 207, 30, 184, 173],⟨areaIndex (3,7,9),true,(138991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[157, 12, 200, 14, 214, 29, 197],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[154, 176, 29, 20, 17, 9],⟨areaIndex (4,5,8),true,(22611/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[151, 14, 15, 195, 214, 207, 32],⟨areaIndex (0,5,7),true,(57281/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(57281/500000)⟩, ⟨areaIndex (4,5,8),true,(22611/200000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(138991/1000000)⟩, ⟨areaIndex (4,5,7),true,(4343/31250)⟩, ⟨areaIndex (5,7,8),true,(1931/15625)⟩,
   ⟨areaIndex (2,3,4),false,(676091/1000000)⟩, ⟨areaIndex (2,4,5),false,(696597/1000000)⟩, ⟨areaIndex (2,3,5),false,(21927/31250)⟩,
   ⟨areaIndex (1,2,5),true,(117467/1000000)⟩, ⟨areaIndex (0,1,4),true,(13607/100000)⟩, ⟨areaIndex (3,4,5),true,(9323/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[99, 5, 192, 194, 25, 189, 21],⟨areaIndex (2,3,7),true,(151901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[100, 6, 193, 195, 201, 28, 42],⟨areaIndex (2,7,9),true,(124763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[153, 174, 18, 196, 38, 13, 179],⟨areaIndex (3,4,7),true,(161121/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[154, 175, 19, 197, 25, 179, 178],⟨areaIndex (3,7,8),true,(101347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[155, 176, 20, 198, 35, 5, 177],⟨areaIndex (4,7,8),true,(2309/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[47, 10, 44, 189, 222, 220, 40],⟨areaIndex (0,1,7),true,(128909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[153, 7, 182, 184, 216, 23, 6],⟨areaIndex (0,7,8),true,(102423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[154, 8, 183, 185, 41, 20, 40],⟨areaIndex (0,8,9),true,(32249/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[155, 9, 184, 186, 164, 27],⟨areaIndex (1,4,8),false,(588961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[156, 10, 185, 187, 21, 198],⟨areaIndex (2,3,8),true,(57507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[157, 11, 186, 188, 18, 17],⟨areaIndex (2,5,8),false,(294377/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[158, 12, 187, 189, 199, 48, 38],⟨areaIndex (2,8,9),true,(35613/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(35613/250000)⟩, ⟨areaIndex (2,5,8),false,(294377/500000)⟩, ⟨areaIndex (2,3,8),true,(57507/500000)⟩,
   ⟨areaIndex (1,4,8),false,(588961/1000000)⟩, ⟨areaIndex (0,8,9),true,(32249/100000)⟩, ⟨areaIndex (0,7,8),true,(102423/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(128909/1000000)⟩, ⟨areaIndex (4,7,8),true,(2309/20000)⟩, ⟨areaIndex (3,7,8),true,(101347/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(161121/500000)⟩, ⟨areaIndex (2,7,9),true,(124763/1000000)⟩, ⟨areaIndex (2,3,7),true,(151901/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[158, 185, 187, 190, 50, 220, 45],⟨areaIndex (0,5,8),true,(131289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[159, 186, 188, 191, 12, 199, 11],⟨areaIndex (2,7,8),true,(105149/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [47, 176] ⟨areaIndex (0,3,5),true,(172531/1000000)⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(12009/62500)⟩,
   .regular ⟨.polynomial 0,[208, 12],⟨areaIndex (1,3,4),true,(701197/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 10, 209],⟨areaIndex (0,1,8),true,(81083/250000)⟩⟩,
   .regular ⟨.polynomial 27,[228, 221, 21],⟨areaIndex (0,3,9),true,(324991/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 222, 191],⟨areaIndex (0,5,9),true,(150281/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 216, 206],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 30,[217, 213, 16],⟨areaIndex (1,4,8),true,(6029/20000)⟩⟩,
   .regular ⟨.polynomial 31,[216, 214, 27],⟨areaIndex (1,5,8),true,(19349/62500)⟩⟩, .regular ⟨.polynomial 32,[13, 37, 201],⟨areaIndex (2,3,4),true,(75909/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(75909/250000)⟩, ⟨areaIndex (1,5,8),true,(19349/62500)⟩, ⟨areaIndex (1,4,8),true,(6029/20000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,5,9),true,(150281/500000)⟩, ⟨areaIndex (0,3,9),true,(324991/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(81083/250000)⟩, ⟨areaIndex (1,3,4),true,(701197/1000000)⟩, ⟨areaIndex (2,4,9),true,(12009/62500)⟩,
   ⟨areaIndex (0,3,5),true,(172531/1000000)⟩, ⟨areaIndex (2,7,8),true,(105149/1000000)⟩, ⟨areaIndex (0,5,8),true,(131289/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[210, 208, 28],⟨areaIndex (2,4,5),true,(20311/62500)⟩⟩, .regular ⟨.polynomial 34,[209, 23, 197],⟨areaIndex (2,5,9),true,(310763/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[204, 202, 27],⟨areaIndex (3,4,5),true,(59811/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 50, 227, 10, 179],⟨areaIndex (1,2,3),true,(7583/62500)⟩⟩,
   .regular ⟨.polynomial 35,[11, 220, 50, 224, 19],⟨areaIndex (1,3,7),true,(69477/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 206, 12, 217, 35],⟨areaIndex (1,3,9),true,(146521/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 206, 228, 208, 177],⟨areaIndex (1,3,8),true,(178791/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 207, 220, 209, 178],⟨areaIndex (2,3,8),true,(115051/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[221, 209, 220, 5, 38],⟨areaIndex (3,5,9),true,(21301/100000)⟩⟩, .regular ⟨.polynomial 8,[43, 6, 241, 16, 196],⟨areaIndex (1,4,5),true,(62381/500000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 212, 12, 7, 190],⟨areaIndex (4,5,8),true,(56889/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 35, 8, 246, 10, 245, 43],⟨areaIndex (0,4,7),true,(26457/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(26457/200000)⟩, ⟨areaIndex (4,5,8),true,(56889/500000)⟩, ⟨areaIndex (1,4,5),true,(62381/500000)⟩,
   ⟨areaIndex (3,5,9),true,(21301/100000)⟩, ⟨areaIndex (2,3,8),true,(115051/1000000)⟩, ⟨areaIndex (1,3,8),true,(178791/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146521/1000000)⟩, ⟨areaIndex (1,3,7),true,(69477/500000)⟩, ⟨areaIndex (1,2,3),true,(7583/62500)⟩,
   ⟨areaIndex (3,4,5),true,(59811/200000)⟩, ⟨areaIndex (2,5,9),true,(310763/1000000)⟩, ⟨areaIndex (2,4,5),true,(20311/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[3, 38, 10, 7, 224, 230, 44],⟨areaIndex (1,7,9),true,(27191/250000)⟩⟩, .regular ⟨.polynomial 44,[20, 11, 214, 46, 7, 12, 45],⟨areaIndex (1,4,9),true,(3401/8000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 224, 12, 35, 226, 42, 46],⟨areaIndex (4,7,9),true,(47343/250000)⟩⟩, .regular ⟨.polynomial 40,[228, 212, 13, 217, 227, 4, 184],⟨areaIndex (2,4,8),true,(24019/250000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 243, 1],⟨areaIndex (0,4,9),true,(414657/1000000)⟩⟩, .regular ⟨.polynomial 45,[235, 4, 213],⟨areaIndex (1,5,9),true,(73691/250000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 2, 220],⟨areaIndex (2,3,4),true,(304127/1000000)⟩⟩, .regular ⟨.polynomial 20,[221, 219, 8],⟨areaIndex (3,4,5),true,(149889/500000)⟩⟩,
   .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [26, 35] ⟨areaIndex (0,1,4),true,(137607/1000000)⟩, .regular ⟨.polynomial 43,[17],⟨areaIndex (1,2,5),true,(7583/62500)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(350111/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(695873/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(695873/1000000)⟩, ⟨areaIndex (2,3,5),false,(350111/500000)⟩, ⟨areaIndex (1,2,5),true,(7583/62500)⟩,
   ⟨areaIndex (0,1,4),true,(137607/1000000)⟩, ⟨areaIndex (3,4,5),true,(149889/500000)⟩, ⟨areaIndex (2,3,4),true,(304127/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(73691/250000)⟩, ⟨areaIndex (0,4,9),true,(414657/1000000)⟩, ⟨areaIndex (2,4,8),true,(24019/250000)⟩,
   ⟨areaIndex (4,7,9),true,(47343/250000)⟩, ⟨areaIndex (1,4,9),true,(3401/8000)⟩, ⟨areaIndex (1,7,9),true,(27191/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[23],⟨areaIndex (2,3,4),false,(42189/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[219, 20, 259, 43, 36, 26, 225],⟨areaIndex (5,7,8),true,(62069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[216, 49, 260, 261, 258, 25, 6],⟨areaIndex (4,5,7),true,(139241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[216, 237, 15, 262, 32, 239, 228],⟨areaIndex (3,7,9),true,(69523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[217, 238, 16, 263, 44, 40, 225],⟨areaIndex (7,8,9),true,(126029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[213, 14, 256, 17, 270, 32, 253],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[210, 232, 32, 23, 224, 223],⟨areaIndex (0,1,8),false,(13663/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[211, 233, 33, 24, 21, 11],⟨areaIndex (4,5,8),true,(57011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[208, 17, 19, 252, 271, 264, 36],⟨areaIndex (0,5,7),true,(14323/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[156, 7, 249, 251, 29, 246, 25],⟨areaIndex (2,3,7),true,(152723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[157, 8, 250, 252, 258, 32, 46],⟨areaIndex (2,7,9),true,(125491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[210, 231, 22, 253, 42, 15, 236],⟨areaIndex (3,4,7),true,(322443/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(322443/1000000)⟩, ⟨areaIndex (2,7,9),true,(125491/1000000)⟩, ⟨areaIndex (2,3,7),true,(152723/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(14323/125000)⟩, ⟨areaIndex (4,5,8),true,(57011/500000)⟩, ⟨areaIndex (0,1,8),false,(13663/20000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (7,8,9),true,(126029/1000000)⟩, ⟨areaIndex (3,7,9),true,(69523/500000)⟩,
   ⟨areaIndex (4,5,7),true,(139241/1000000)⟩, ⟨areaIndex (5,7,8),true,(62069/500000)⟩, ⟨areaIndex (2,3,4),false,(42189/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[211, 232, 23, 254, 38, 4, 233],⟨areaIndex (4,7,8),true,(57837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[50, 11, 47, 245, 278, 276, 43],⟨areaIndex (0,1,7),true,(129541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[209, 6, 238, 240, 272, 26, 5],⟨areaIndex (0,7,8),true,(25681/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[210, 7, 239, 241, 44, 22, 43],⟨areaIndex (0,8,9),true,(12943/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[211, 8, 240, 242, 220, 30],⟨areaIndex (1,4,8),false,(73577/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[212, 9, 241, 243, 35, 27, 23],⟨areaIndex (1,8,9),true,(53679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[213, 10, 242, 244, 23, 255],⟨areaIndex (2,3,8),true,(11513/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[214, 11, 243, 245, 20, 19],⟨areaIndex (2,5,8),false,(587657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[215, 12, 244, 246, 256, 52, 42],⟨areaIndex (2,8,9),true,(14363/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[215, 242, 244, 247, 54, 277, 49],⟨areaIndex (0,5,8),true,(8217/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[216, 243, 245, 248, 259, 45, 44],⟨areaIndex (2,5,8),true,(81709/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[217, 244, 246, 249, 13, 257, 12],⟨areaIndex (2,7,8),true,(105357/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(105357/1000000)⟩, ⟨areaIndex (2,5,8),true,(81709/250000)⟩, ⟨areaIndex (0,5,8),true,(8217/62500)⟩,
   ⟨areaIndex (2,8,9),true,(14363/100000)⟩, ⟨areaIndex (2,5,8),false,(587657/1000000)⟩, ⟨areaIndex (2,3,8),true,(11513/100000)⟩,
   ⟨areaIndex (1,8,9),true,(53679/250000)⟩, ⟨areaIndex (1,4,8),false,(73577/125000)⟩, ⟨areaIndex (0,8,9),true,(12943/40000)⟩,
   ⟨areaIndex (0,7,8),true,(25681/250000)⟩, ⟨areaIndex (0,1,7),true,(129541/1000000)⟩, ⟨areaIndex (4,7,8),true,(57837/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 24 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [52, 234] ⟨areaIndex (0,3,5),true,(172651/1000000)⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [47, 25] ⟨areaIndex (2,4,9),true,(48461/250000)⟩,
   .regular ⟨.polynomial 26,[12, 11, 266],⟨areaIndex (0,1,8),true,(65053/200000)⟩⟩, .regular ⟨.polynomial 27,[285, 278, 23],⟨areaIndex (0,3,9),true,(162523/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 279, 248],⟨areaIndex (0,5,9),true,(37573/125000)⟩⟩, .regular ⟨.polynomial 29,[23, 273, 263],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[274, 270, 17],⟨areaIndex (1,4,8),true,(150837/500000)⟩⟩, .regular ⟨.polynomial 32,[12, 39, 257],⟨areaIndex (2,3,4),true,(152103/500000)⟩⟩,
   .regular ⟨.polynomial 33,[266, 264, 29],⟨areaIndex (2,4,5),true,(325241/1000000)⟩⟩, .regular ⟨.polynomial 34,[265, 22, 253],⟨areaIndex (2,5,9),true,(311491/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[260, 258, 26],⟨areaIndex (3,4,5),true,(150011/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 53, 283, 66, 235],⟨areaIndex (1,2,3),true,(122229/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(122229/1000000)⟩, ⟨areaIndex (3,4,5),true,(150011/500000)⟩, ⟨areaIndex (2,5,9),true,(311491/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(325241/1000000)⟩, ⟨areaIndex (2,3,4),true,(152103/500000)⟩, ⟨areaIndex (1,4,8),true,(150837/500000)⟩,
   ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,5,9),true,(37573/125000)⟩, ⟨areaIndex (0,3,9),true,(162523/500000)⟩,
   ⟨areaIndex (0,1,8),true,(65053/200000)⟩, ⟨areaIndex (2,4,9),true,(48461/250000)⟩, ⟨areaIndex (0,3,5),true,(172651/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 4,[0, 261, 67, 272, 35],⟨areaIndex (1,3,9),true,(1177/8000)⟩⟩, .regular ⟨.polynomial 6,[5, 261, 274, 263, 232],⟨areaIndex (2,3,8),true,(57571/500000)⟩⟩,
   .regular ⟨.polynomial 7,[275, 263, 274, 3, 37],⟨areaIndex (3,5,9),true,(5337/25000)⟩⟩, .regular ⟨.polynomial 8,[42, 4, 295, 70, 250],⟨areaIndex (1,4,5),true,(125461/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 261, 9, 14, 240],⟨areaIndex (2,4,8),true,(96687/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 267, 10, 6, 245],⟨areaIndex (4,5,8),true,(28563/250000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 33, 7, 301, 9, 300, 43],⟨areaIndex (0,4,7),true,(16603/125000)⟩⟩, .regular ⟨.polynomial 44,[74, 9, 268, 45, 6, 10, 44],⟨areaIndex (1,4,9),true,(107151/250000)⟩⟩,
   .regular ⟨.polynomial 47,[284, 10, 39, 46, 26, 276, 24],⟨areaIndex (1,7,9),true,(21859/200000)⟩⟩, .regular ⟨.polynomial 16,[6, 279, 11, 33, 281, 42, 46],⟨areaIndex (4,7,9),true,(47571/250000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 297, 0],⟨areaIndex (0,4,9),true,(104027/250000)⟩⟩, .regular ⟨.polynomial 45,[289, 2, 267],⟨areaIndex (1,5,9),true,(59059/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(59059/200000)⟩, ⟨areaIndex (0,4,9),true,(104027/250000)⟩, ⟨areaIndex (4,7,9),true,(47571/250000)⟩,
   ⟨areaIndex (1,7,9),true,(21859/200000)⟩, ⟨areaIndex (1,4,9),true,(107151/250000)⟩, ⟨areaIndex (0,4,7),true,(16603/125000)⟩,
   ⟨areaIndex (4,5,8),true,(28563/250000)⟩, ⟨areaIndex (2,4,8),true,(96687/1000000)⟩, ⟨areaIndex (1,4,5),true,(125461/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(5337/25000)⟩, ⟨areaIndex (2,3,8),true,(57571/500000)⟩, ⟨areaIndex (1,3,9),true,(1177/8000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[10, 7, 274],⟨areaIndex (2,3,4),true,(304829/1000000)⟩⟩, .regular ⟨.polynomial 20,[275, 273, 7],⟨areaIndex (3,4,5),true,(75063/250000)⟩⟩,
   .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (0,1,4),true,(138113/1000000)⟩, .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(122229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(174937/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(695171/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (2,3,4),false,(674759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[269, 45, 313, 314, 311, 22, 5],⟨areaIndex (4,5,7),true,(139319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[270, 46, 314, 315, 34, 33, 280],⟨areaIndex (5,7,8),true,(124303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[270, 291, 14, 316, 29, 293, 282],⟨areaIndex (3,7,9),true,(34763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[271, 292, 15, 317, 42, 37, 279],⟨areaIndex (7,8,9),true,(63183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[267, 13, 310, 16, 324, 29, 307],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (7,8,9),true,(63183/500000)⟩, ⟨areaIndex (3,7,9),true,(34763/250000)⟩,
   ⟨areaIndex (5,7,8),true,(124303/1000000)⟩, ⟨areaIndex (4,5,7),true,(139319/1000000)⟩, ⟨areaIndex (2,3,4),false,(674759/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(695171/1000000)⟩, ⟨areaIndex (2,3,5),false,(174937/250000)⟩, ⟨areaIndex (1,2,5),true,(122229/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(138113/1000000)⟩, ⟨areaIndex (3,4,5),true,(75063/250000)⟩, ⟨areaIndex (2,3,4),true,(304829/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[264, 286, 29, 77, 20, 10],⟨areaIndex (4,5,8),true,(11433/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[261, 15, 16, 305, 324, 317, 32],⟨areaIndex (0,5,7),true,(57293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[209, 5, 302, 304, 26, 299, 24],⟨areaIndex (2,3,7),true,(19117/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[210, 6, 303, 305, 311, 29, 42],⟨areaIndex (2,7,9),true,(125723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[263, 284, 19, 306, 95, 14, 289],⟨areaIndex (3,4,7),true,(322509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[264, 285, 20, 307, 34, 4, 286],⟨areaIndex (4,7,8),true,(57871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[46, 9, 42, 298, 331, 329, 39],⟨areaIndex (0,1,7),true,(129757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[262, 6, 291, 293, 325, 24, 5],⟨areaIndex (0,7,8),true,(102811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[263, 7, 292, 294, 40, 21, 39],⟨areaIndex (0,8,9),true,(64769/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[264, 8, 293, 295, 273, 29],⟨areaIndex (1,4,8),false,(117701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[265, 9, 294, 296, 33, 26, 22],⟨areaIndex (1,8,9),true,(215767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[266, 10, 295, 297, 22, 308],⟨areaIndex (2,3,8),true,(57621/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(57621/500000)⟩, ⟨areaIndex (1,8,9),true,(215767/1000000)⟩, ⟨areaIndex (1,4,8),false,(117701/200000)⟩,
   ⟨areaIndex (0,8,9),true,(64769/200000)⟩, ⟨areaIndex (0,7,8),true,(102811/1000000)⟩, ⟨areaIndex (0,1,7),true,(129757/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(57871/500000)⟩, ⟨areaIndex (3,4,7),true,(322509/1000000)⟩, ⟨areaIndex (2,7,9),true,(125723/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(19117/125000)⟩, ⟨areaIndex (0,5,7),true,(57293/500000)⟩, ⟨areaIndex (4,5,8),true,(11433/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[267, 11, 296, 298, 19, 18],⟨areaIndex (2,5,8),false,(293611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[268, 12, 297, 299, 309, 47, 39],⟨areaIndex (2,8,9),true,(72009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[268, 295, 297, 300, 49, 330, 45],⟨areaIndex (0,5,8),true,(131491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[269, 296, 298, 301, 312, 42, 41],⟨areaIndex (2,5,8),true,(81851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[270, 297, 299, 302, 13, 310, 12],⟨areaIndex (2,7,8),true,(13177/125000)⟩⟩, .support 24 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [48, 287] ⟨areaIndex (0,3,5),true,(21583/125000)⟩,
   .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [44, 24] ⟨areaIndex (2,4,9),true,(194417/1000000)⟩, .regular ⟨.polynomial 26,[12, 11, 319],⟨areaIndex (0,1,8),true,(5087/15625)⟩⟩,
   .regular ⟨.polynomial 27,[338, 331, 22],⟨areaIndex (0,3,9),true,(81263/250000)⟩⟩, .regular ⟨.polynomial 28,[19, 332, 301],⟨areaIndex (0,5,9),true,(150293/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 326, 316],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 30,[327, 323, 17],⟨areaIndex (1,4,8),true,(150871/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(150871/500000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(150293/500000)⟩,
   ⟨areaIndex (0,3,9),true,(81263/250000)⟩, ⟨areaIndex (0,1,8),true,(5087/15625)⟩, ⟨areaIndex (2,4,9),true,(194417/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(21583/125000)⟩, ⟨areaIndex (2,7,8),true,(13177/125000)⟩, ⟨areaIndex (2,5,8),true,(81851/250000)⟩,
   ⟨areaIndex (0,5,8),true,(131491/1000000)⟩, ⟨areaIndex (2,8,9),true,(72009/500000)⟩, ⟨areaIndex (2,5,8),false,(293611/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[12, 43, 310],⟨areaIndex (2,3,4),true,(304929/1000000)⟩⟩, .regular ⟨.polynomial 33,[319, 317, 29],⟨areaIndex (2,4,5),true,(325319/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[318, 22, 306],⟨areaIndex (2,5,9),true,(311723/1000000)⟩⟩, .regular ⟨.polynomial 2,[313, 311, 26],⟨areaIndex (3,4,5),true,(30033/100000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 51, 336, 119, 288],⟨areaIndex (1,2,3),true,(1913/15625)⟩⟩, .regular ⟨.polynomial 4,[0, 314, 120, 325, 34],⟨areaIndex (1,3,9),true,(147267/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 314, 327, 316, 285],⟨areaIndex (2,3,8),true,(57629/500000)⟩⟩, .regular ⟨.polynomial 7,[328, 316, 327, 3, 36],⟨areaIndex (3,5,9),true,(106803/500000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 4, 348, 123, 303],⟨areaIndex (1,4,5),true,(12569/100000)⟩⟩, .regular ⟨.polynomial 46,[10, 314, 9, 14, 293],⟨areaIndex (2,4,8),true,(19379/200000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 320, 10, 6, 298],⟨areaIndex (4,5,8),true,(114403/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 7, 354, 9, 353, 42],⟨areaIndex (0,4,7),true,(33271/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(33271/250000)⟩, ⟨areaIndex (4,5,8),true,(114403/1000000)⟩, ⟨areaIndex (2,4,8),true,(19379/200000)⟩,
   ⟨areaIndex (1,4,5),true,(12569/100000)⟩, ⟨areaIndex (3,5,9),true,(106803/500000)⟩, ⟨areaIndex (2,3,8),true,(57629/500000)⟩,
   ⟨areaIndex (1,3,9),true,(147267/1000000)⟩, ⟨areaIndex (1,2,3),true,(1913/15625)⟩, ⟨areaIndex (3,4,5),true,(30033/100000)⟩,
   ⟨areaIndex (2,5,9),true,(311723/1000000)⟩, ⟨areaIndex (2,4,5),true,(325319/1000000)⟩, ⟨areaIndex (2,3,4),true,(304929/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[127, 9, 321, 44, 6, 10, 43],⟨areaIndex (1,4,9),true,(6712/15625)⟩⟩, .regular ⟨.polynomial 47,[337, 10, 38, 45, 26, 329, 24],⟨areaIndex (1,7,9),true,(54921/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 332, 11, 33, 334, 42, 45],⟨areaIndex (4,7,9),true,(11911/62500)⟩⟩, .regular ⟨.polynomial 42,[3, 350, 0],⟨areaIndex (0,4,9),true,(20833/50000)⟩⟩,
   .regular ⟨.polynomial 45,[342, 2, 320],⟨areaIndex (1,5,9),true,(147921/500000)⟩⟩, .regular ⟨.polynomial 19,[10, 7, 327],⟨areaIndex (2,3,4),true,(305153/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[328, 326, 7],⟨areaIndex (3,4,5),true,(300403/1000000)⟩⟩, .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (0,1,4),true,(138277/1000000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(1913/15625)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(699597/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(694847/1000000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (2,3,4),false,(674681/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(674681/1000000)⟩, ⟨areaIndex (2,4,5),false,(694847/1000000)⟩, ⟨areaIndex (2,3,5),false,(699597/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(1913/15625)⟩, ⟨areaIndex (0,1,4),true,(138277/1000000)⟩, ⟨areaIndex (3,4,5),true,(300403/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(305153/1000000)⟩, ⟨areaIndex (1,5,9),true,(147921/500000)⟩, ⟨areaIndex (0,4,9),true,(20833/50000)⟩,
   ⟨areaIndex (4,7,9),true,(11911/62500)⟩, ⟨areaIndex (1,7,9),true,(54921/500000)⟩, ⟨areaIndex (1,4,9),true,(6712/15625)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[322, 45, 366, 367, 364, 22, 5],⟨areaIndex (4,5,7),true,(139343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[323, 46, 367, 368, 34, 33, 333],⟨areaIndex (5,7,8),true,(199/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[323, 344, 14, 369, 41, 36, 331],⟨areaIndex (7,8,9),true,(15809/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[315, 337, 27, 128, 18, 8],⟨areaIndex (4,5,8),true,(114427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[312, 13, 14, 356, 375, 368, 30],⟨areaIndex (0,5,7),true,(114587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[260, 3, 353, 355, 24, 350, 22],⟨areaIndex (2,3,7),true,(153053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[261, 4, 354, 356, 362, 27, 40],⟨areaIndex (2,7,9),true,(62899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[314, 335, 17, 357, 146, 12, 340],⟨areaIndex (3,4,7),true,(322539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[315, 336, 18, 358, 32, 4, 337],⟨areaIndex (4,7,8),true,(28943/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[44, 7, 40, 349, 382, 380, 37],⟨areaIndex (0,1,7),true,(16229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[313, 6, 342, 344, 376, 22, 5],⟨areaIndex (0,7,8),true,(25713/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[314, 7, 343, 345, 38, 19, 37],⟨areaIndex (0,8,9),true,(323939/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(323939/1000000)⟩, ⟨areaIndex (0,7,8),true,(25713/250000)⟩, ⟨areaIndex (0,1,7),true,(16229/125000)⟩,
   ⟨areaIndex (4,7,8),true,(28943/250000)⟩, ⟨areaIndex (3,4,7),true,(322539/1000000)⟩, ⟨areaIndex (2,7,9),true,(62899/500000)⟩,
   ⟨areaIndex (2,3,7),true,(153053/1000000)⟩, ⟨areaIndex (0,5,7),true,(114587/1000000)⟩, ⟨areaIndex (4,5,8),true,(114427/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(15809/125000)⟩, ⟨areaIndex (5,7,8),true,(199/1600)⟩, ⟨areaIndex (4,5,7),true,(139343/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[315, 8, 344, 346, 324, 27],⟨areaIndex (1,4,8),false,(147117/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[316, 9, 345, 347, 31, 24, 20],⟨areaIndex (1,8,9),true,(43221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[317, 10, 346, 348, 20, 359],⟨areaIndex (2,3,8),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[318, 11, 347, 349, 17, 16],⟨areaIndex (2,5,8),false,(146767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[319, 12, 348, 350, 360, 45, 37],⟨areaIndex (2,8,9),true,(144147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[319, 346, 348, 351, 47, 381, 43],⟨areaIndex (0,5,8),true,(131493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[320, 347, 349, 352, 363, 40, 39],⟨areaIndex (2,5,8),true,(65517/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[321, 348, 350, 353, 13, 361, 12],⟨areaIndex (2,7,8),true,(52721/500000)⟩⟩,
   .support 24 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [46, 338] ⟨areaIndex (0,3,5),true,(34533/200000)⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(24327/125000)⟩,
   .regular ⟨.polynomial 26,[12, 11, 370],⟨areaIndex (0,1,8),true,(81421/250000)⟩⟩, .regular ⟨.polynomial 28,[18, 382, 351],⟨areaIndex (0,5,9),true,(300587/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(300587/1000000)⟩, ⟨areaIndex (0,1,8),true,(81421/250000)⟩, ⟨areaIndex (2,4,9),true,(24327/125000)⟩,
   ⟨areaIndex (0,3,5),true,(34533/200000)⟩, ⟨areaIndex (2,7,8),true,(52721/500000)⟩, ⟨areaIndex (2,5,8),true,(65517/200000)⟩,
   ⟨areaIndex (0,5,8),true,(131493/1000000)⟩, ⟨areaIndex (2,8,9),true,(144147/1000000)⟩, ⟨areaIndex (2,5,8),false,(146767/250000)⟩,
   ⟨areaIndex (2,3,8),true,(57647/500000)⟩, ⟨areaIndex (1,8,9),true,(43221/200000)⟩, ⟨areaIndex (1,4,8),false,(147117/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[376, 372, 15],⟨areaIndex (1,4,8),true,(75443/250000)⟩⟩, .regular ⟨.polynomial 32,[10, 39, 359],⟨areaIndex (2,3,4),true,(305189/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[368, 366, 25],⟨areaIndex (2,4,5),true,(325343/1000000)⟩⟩, .regular ⟨.polynomial 34,[367, 20, 355],⟨areaIndex (2,5,9),true,(155899/500000)⟩⟩,
   .regular ⟨.polynomial 2,[362, 360, 24],⟨areaIndex (3,4,5),true,(300427/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 47, 385, 168, 337],⟨areaIndex (1,2,3),true,(1531/12500)⟩⟩,
   .regular ⟨.polynomial 4,[0, 363, 169, 374, 30],⟨areaIndex (1,3,9),true,(18413/125000)⟩⟩, .regular ⟨.polynomial 6,[5, 363, 376, 365, 334],⟨areaIndex (2,3,8),true,(115299/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[377, 365, 376, 3, 32],⟨areaIndex (3,5,9),true,(53411/250000)⟩⟩, .regular ⟨.polynomial 8,[37, 4, 397, 172, 352],⟨areaIndex (1,4,5),true,(125763/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[59, 363, 9, 12, 342],⟨areaIndex (2,4,8),true,(96969/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 369, 10, 6, 347],⟨areaIndex (4,5,8),true,(114453/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(114453/1000000)⟩, ⟨areaIndex (2,4,8),true,(96969/1000000)⟩, ⟨areaIndex (1,4,5),true,(125763/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(53411/250000)⟩, ⟨areaIndex (2,3,8),true,(115299/1000000)⟩, ⟨areaIndex (1,3,9),true,(18413/125000)⟩,
   ⟨areaIndex (1,2,3),true,(1531/12500)⟩, ⟨areaIndex (3,4,5),true,(300427/1000000)⟩, ⟨areaIndex (2,5,9),true,(155899/500000)⟩,
   ⟨areaIndex (2,4,5),true,(325343/1000000)⟩, ⟨areaIndex (2,3,4),true,(305189/1000000)⟩, ⟨areaIndex (1,4,8),true,(75443/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[10, 31, 7, 403, 9, 402, 38],⟨areaIndex (0,4,7),true,(33293/250000)⟩⟩, .regular ⟨.polynomial 44,[176, 9, 370, 40, 6, 10, 39],⟨areaIndex (1,4,9),true,(429839/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[386, 10, 35, 41, 24, 378, 22],⟨areaIndex (1,7,9),true,(55001/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 381, 11, 31, 383, 38, 41],⟨areaIndex (4,7,9),true,(190673/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 399, 0],⟨areaIndex (0,4,9),true,(83369/200000)⟩⟩, .regular ⟨.polynomial 45,[391, 2, 369],⟨areaIndex (1,5,9),true,(148001/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 7, 376],⟨areaIndex (2,3,4),true,(76317/250000)⟩⟩, .regular ⟨.polynomial 20,[377, 375, 7],⟨areaIndex (3,4,5),true,(300453/1000000)⟩⟩,
   .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 31] ⟨areaIndex (0,1,4),true,(69169/500000)⟩, .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(1531/12500)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(699547/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(173683/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(173683/250000)⟩, ⟨areaIndex (2,3,5),false,(699547/1000000)⟩, ⟨areaIndex (1,2,5),true,(1531/12500)⟩,
   ⟨areaIndex (0,1,4),true,(69169/500000)⟩, ⟨areaIndex (3,4,5),true,(300453/1000000)⟩, ⟨areaIndex (2,3,4),true,(76317/250000)⟩,
   ⟨areaIndex (1,5,9),true,(148001/500000)⟩, ⟨areaIndex (0,4,9),true,(83369/200000)⟩, ⟨areaIndex (4,7,9),true,(190673/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(55001/500000)⟩, ⟨areaIndex (1,4,9),true,(429839/1000000)⟩, ⟨areaIndex (0,4,7),true,(33293/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[21],⟨areaIndex (2,3,4),false,(674657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[371, 43, 415, 416, 413, 22, 5],⟨areaIndex (4,5,7),true,(139351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[372, 44, 416, 417, 32, 31, 382],⟨areaIndex (5,7,8),true,(124399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[372, 393, 14, 418, 39, 34, 380],⟨areaIndex (7,8,9),true,(31627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[364, 386, 27, 177, 18, 8],⟨areaIndex (4,5,8),true,(57231/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[308, 2, 401, 403, 23, 398, 21],⟨areaIndex (2,3,7),true,(15309/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[309, 3, 402, 404, 410, 26, 37],⟨areaIndex (2,7,9),true,(125823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[362, 383, 16, 405, 194, 11, 388],⟨areaIndex (3,4,7),true,(80637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[363, 384, 17, 406, 31, 3, 385],⟨areaIndex (4,7,8),true,(115783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[41, 6, 37, 397, 430, 428, 34],⟨areaIndex (0,1,7),true,(6493/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[361, 5, 390, 392, 424, 21, 53],⟨areaIndex (0,7,8),true,(51433/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[362, 6, 391, 393, 86, 18, 35],⟨areaIndex (0,8,9),true,(323971/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(323971/1000000)⟩, ⟨areaIndex (0,7,8),true,(51433/500000)⟩, ⟨areaIndex (0,1,7),true,(6493/50000)⟩,
   ⟨areaIndex (4,7,8),true,(115783/1000000)⟩, ⟨areaIndex (3,4,7),true,(80637/250000)⟩, ⟨areaIndex (2,7,9),true,(125823/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(15309/100000)⟩, ⟨areaIndex (4,5,8),true,(57231/500000)⟩, ⟨areaIndex (7,8,9),true,(31627/250000)⟩,
   ⟨areaIndex (5,7,8),true,(124399/1000000)⟩, ⟨areaIndex (4,5,7),true,(139351/1000000)⟩, ⟨areaIndex (2,3,4),false,(674657/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[363, 7, 392, 394, 372, 26],⟨areaIndex (1,4,8),false,(73557/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[364, 8, 393, 395, 30, 23, 19],⟨areaIndex (1,8,9),true,(216199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[365, 9, 394, 396, 19, 407],⟨areaIndex (2,3,8),true,(7207/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[366, 10, 395, 397, 16, 15],⟨areaIndex (2,5,8),false,(117403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[367, 11, 396, 398, 408, 42, 36],⟨areaIndex (2,8,9),true,(14419/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[367, 394, 396, 399, 410, 38, 37],⟨areaIndex (2,5,8),true,(327643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[368, 395, 397, 400, 12, 408, 11],⟨areaIndex (2,7,8),true,(2109/20000)⟩⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [39, 19] ⟨areaIndex (2,4,9),true,(97341/500000)⟩,
   .regular ⟨.polynomial 26,[10, 9, 416],⟨areaIndex (0,1,8),true,(162863/500000)⟩⟩, .regular ⟨.polynomial 30,[421, 417, 12],⟨areaIndex (1,4,8),true,(301783/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 35, 404],⟨areaIndex (2,3,4),true,(305281/1000000)⟩⟩, .regular ⟨.polynomial 33,[413, 411, 21],⟨areaIndex (2,4,5),true,(325351/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(325351/1000000)⟩, ⟨areaIndex (2,3,4),true,(305281/1000000)⟩, ⟨areaIndex (1,4,8),true,(301783/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(162863/500000)⟩, ⟨areaIndex (2,4,9),true,(97341/500000)⟩, ⟨areaIndex (2,7,8),true,(2109/20000)⟩,
   ⟨areaIndex (2,5,8),true,(327643/1000000)⟩, ⟨areaIndex (2,8,9),true,(14419/100000)⟩, ⟨areaIndex (2,5,8),false,(117403/200000)⟩,
   ⟨areaIndex (2,3,8),true,(7207/62500)⟩, ⟨areaIndex (1,8,9),true,(216199/1000000)⟩, ⟨areaIndex (1,4,8),false,(73557/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[412, 17, 400],⟨areaIndex (2,5,9),true,(311823/1000000)⟩⟩, .regular ⟨.polynomial 2,[407, 405, 20],⟨areaIndex (3,4,5),true,(150231/500000)⟩⟩,
   .regular ⟨.polynomial 3,[99, 43, 430, 213, 382],⟨areaIndex (1,2,3),true,(122493/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 408, 214, 419, 26],⟨areaIndex (1,3,9),true,(73657/500000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 408, 421, 410, 379],⟨areaIndex (2,3,8),true,(57657/500000)⟩⟩, .regular ⟨.polynomial 7,[422, 410, 421, 3, 28],⟨areaIndex (3,5,9),true,(213657/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 4, 442, 217, 397],⟨areaIndex (1,4,5),true,(125791/1000000)⟩⟩, .regular ⟨.polynomial 46,[104, 408, 9, 11, 387],⟨areaIndex (2,4,8),true,(48497/500000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 414, 10, 6, 392],⟨areaIndex (4,5,8),true,(14309/125000)⟩⟩, .regular ⟨.polynomial 37,[10, 76, 7, 448, 9, 447, 34],⟨areaIndex (0,4,7),true,(133203/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[221, 9, 415, 36, 6, 10, 35],⟨areaIndex (1,4,9),true,(429921/1000000)⟩⟩, .regular ⟨.polynomial 47,[431, 10, 31, 37, 21, 423, 19],⟨areaIndex (1,7,9),true,(110049/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(110049/1000000)⟩, ⟨areaIndex (1,4,9),true,(429921/1000000)⟩, ⟨areaIndex (0,4,7),true,(133203/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(14309/125000)⟩, ⟨areaIndex (2,4,8),true,(48497/500000)⟩, ⟨areaIndex (1,4,5),true,(125791/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(213657/1000000)⟩, ⟨areaIndex (2,3,8),true,(57657/500000)⟩, ⟨areaIndex (1,3,9),true,(73657/500000)⟩,
   ⟨areaIndex (1,2,3),true,(122493/1000000)⟩, ⟨areaIndex (3,4,5),true,(150231/500000)⟩, ⟨areaIndex (2,5,9),true,(311823/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 16,[6, 426, 11, 28, 428, 34, 37],⟨areaIndex (4,7,9),true,(38141/200000)⟩⟩, .regular ⟨.polynomial 42,[3, 444, 0],⟨areaIndex (0,4,9),true,(104227/250000)⟩⟩,
   .regular ⟨.polynomial 45,[436, 2, 414],⟨areaIndex (1,5,9),true,(296049/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 7, 421],⟨areaIndex (2,3,4),true,(76327/250000)⟩⟩,
   .regular ⟨.polynomial 20,[422, 420, 7],⟨areaIndex (3,4,5),true,(37559/125000)⟩⟩, .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 28] ⟨areaIndex (0,1,4),true,(138359/1000000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(122493/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(87441/125000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(173673/250000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (2,3,4),false,(674649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[416, 40, 460, 461, 458, 22, 5],⟨areaIndex (4,5,7),true,(139353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[417, 41, 461, 462, 77, 29, 427],⟨areaIndex (5,7,8),true,(124407/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(124407/1000000)⟩, ⟨areaIndex (4,5,7),true,(139353/1000000)⟩, ⟨areaIndex (2,3,4),false,(674649/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(173673/250000)⟩, ⟨areaIndex (2,3,5),false,(87441/125000)⟩, ⟨areaIndex (1,2,5),true,(122493/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(138359/1000000)⟩, ⟨areaIndex (3,4,5),true,(37559/125000)⟩, ⟨areaIndex (2,3,4),true,(76327/250000)⟩,
   ⟨areaIndex (1,5,9),true,(296049/1000000)⟩, ⟨areaIndex (0,4,9),true,(104227/250000)⟩, ⟨areaIndex (4,7,9),true,(38141/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[417, 438, 14, 463, 36, 31, 425],⟨areaIndex (7,8,9),true,(3163/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[409, 431, 27, 222, 18, 8],⟨areaIndex (4,5,8),true,(4579/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[353, 2, 446, 448, 23, 443, 21],⟨areaIndex (2,3,7),true,(153103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[354, 3, 447, 449, 455, 26, 34],⟨areaIndex (2,7,9),true,(15729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[407, 428, 16, 450, 239, 11, 433],⟨areaIndex (3,4,7),true,(322551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[408, 429, 17, 451, 31, 3, 430],⟨areaIndex (4,7,8),true,(57893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 436, 22, 25, 424, 423],⟨areaIndex (0,2,8),false,(94281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 7, 36, 443, 476, 474, 34],⟨areaIndex (0,1,7),true,(12987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[407, 6, 436, 438, 470, 22, 99],⟨areaIndex (0,7,8),true,(102871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[408, 7, 437, 439, 132, 19, 81],⟨areaIndex (0,8,9),true,(161991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[409, 8, 438, 440, 418, 27],⟨areaIndex (1,4,8),false,(147113/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[410, 9, 439, 441, 31, 24, 20],⟨areaIndex (1,8,9),true,(216227/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(216227/1000000)⟩, ⟨areaIndex (1,4,8),false,(147113/250000)⟩, ⟨areaIndex (0,8,9),true,(161991/500000)⟩,
   ⟨areaIndex (0,7,8),true,(102871/1000000)⟩, ⟨areaIndex (0,1,7),true,(12987/100000)⟩, ⟨areaIndex (0,2,8),false,(94281/125000)⟩,
   ⟨areaIndex (4,7,8),true,(57893/500000)⟩, ⟨areaIndex (3,4,7),true,(322551/1000000)⟩, ⟨areaIndex (2,7,9),true,(15729/125000)⟩,
   ⟨areaIndex (2,3,7),true,(153103/1000000)⟩, ⟨areaIndex (4,5,8),true,(4579/40000)⟩, ⟨areaIndex (7,8,9),true,(3163/25000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[411, 10, 440, 442, 20, 453],⟨areaIndex (2,3,8),true,(57659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[412, 11, 441, 443, 17, 16],⟨areaIndex (2,5,8),false,(146749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[413, 12, 442, 444, 454, 42, 37],⟨areaIndex (2,8,9),true,(28841/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[413, 440, 442, 445, 456, 39, 38],⟨areaIndex (2,5,8),true,(163831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[414, 441, 443, 446, 13, 454, 12],⟨areaIndex (2,7,8),true,(105453/1000000)⟩⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [40, 20] ⟨areaIndex (2,4,9),true,(38941/200000)⟩,
   .regular ⟨.polynomial 26,[10, 9, 462],⟨areaIndex (0,1,8),true,(325741/1000000)⟩⟩, .regular ⟨.polynomial 30,[467, 463, 13],⟨areaIndex (1,4,8),true,(150893/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 36, 450],⟨areaIndex (2,3,4),true,(9541/31250)⟩⟩, .regular ⟨.polynomial 33,[459, 457, 22],⟨areaIndex (2,4,5),true,(325353/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[458, 18, 446],⟨areaIndex (2,5,9),true,(38979/125000)⟩⟩, .regular ⟨.polynomial 2,[453, 451, 21],⟨areaIndex (3,4,5),true,(12019/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(12019/40000)⟩, ⟨areaIndex (2,5,9),true,(38979/125000)⟩, ⟨areaIndex (2,4,5),true,(325353/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(9541/31250)⟩, ⟨areaIndex (1,4,8),true,(150893/500000)⟩, ⟨areaIndex (0,1,8),true,(325741/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(38941/200000)⟩, ⟨areaIndex (2,7,8),true,(105453/1000000)⟩, ⟨areaIndex (2,5,8),true,(163831/500000)⟩,
   ⟨areaIndex (2,8,9),true,(28841/200000)⟩, ⟨areaIndex (2,5,8),false,(146749/250000)⟩, ⟨areaIndex (2,3,8),true,(57659/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 3,[145, 44, 476, 259, 428],⟨areaIndex (1,2,3),true,(1914/15625)⟩⟩, .regular ⟨.polynomial 35,[260, 469, 246, 473, 14],⟨areaIndex (1,3,7),true,(69537/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 455, 261, 466, 28],⟨areaIndex (1,3,9),true,(147317/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 455, 468, 457, 426],⟨areaIndex (2,3,8),true,(115319/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[469, 457, 468, 4, 30],⟨areaIndex (3,5,9),true,(213661/1000000)⟩⟩, .regular ⟨.polynomial 8,[35, 5, 489, 264, 444],⟨areaIndex (1,4,5),true,(629/5000)⟩⟩,
   .regular ⟨.polynomial 46,[151, 455, 10, 12, 434],⟨areaIndex (2,4,8),true,(48501/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 461, 11, 7, 439],⟨areaIndex (4,5,8),true,(57239/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 3, 9, 8, 36],⟨areaIndex (4,5,9),true,(116659/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 124, 9, 496, 11, 495, 37],⟨areaIndex (0,4,7),true,(133213/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[269, 11, 463, 39, 7, 12, 38],⟨areaIndex (1,4,9),true,(107487/250000)⟩⟩, .regular ⟨.polynomial 47,[479, 12, 34, 40, 23, 471, 21],⟨areaIndex (1,7,9),true,(6879/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6879/62500)⟩, ⟨areaIndex (1,4,9),true,(107487/250000)⟩, ⟨areaIndex (0,4,7),true,(133213/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(116659/500000)⟩, ⟨areaIndex (4,5,8),true,(57239/500000)⟩, ⟨areaIndex (2,4,8),true,(48501/500000)⟩,
   ⟨areaIndex (1,4,5),true,(629/5000)⟩, ⟨areaIndex (3,5,9),true,(213661/1000000)⟩, ⟨areaIndex (2,3,8),true,(115319/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(147317/1000000)⟩, ⟨areaIndex (1,3,7),true,(69537/500000)⟩, ⟨areaIndex (1,2,3),true,(1914/15625)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 39,[496, 182, 3, 498, 108, 31, 448],⟨areaIndex (3,5,7),true,(29901/200000)⟩⟩, .regular ⟨.polynomial 48,[497, 464, 109, 467, 47, 465, 433],⟨areaIndex (0,3,8),true,(20077/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 476, 15, 33, 478, 39, 42],⟨areaIndex (4,7,9),true,(190717/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 494, 0],⟨areaIndex (0,4,9),true,(41693/100000)⟩⟩,
   .regular ⟨.polynomial 18,[448, 20, 470],⟨areaIndex (1,3,8),false,(499519/1000000)⟩⟩, .regular ⟨.polynomial 45,[487, 5, 465],⟨areaIndex (1,5,9),true,(4626/15625)⟩⟩,
   .regular ⟨.polynomial 19,[14, 11, 472],⟨areaIndex (2,3,4),true,(305321/1000000)⟩⟩, .regular ⟨.polynomial 20,[473, 471, 11],⟨areaIndex (3,4,5),true,(150239/500000)⟩⟩,
   .support 21 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 33] ⟨areaIndex (0,1,4),true,(138367/1000000)⟩, .regular ⟨.polynomial 43,[20],⟨areaIndex (1,2,5),true,(1914/15625)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(349761/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(694679/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(694679/1000000)⟩, ⟨areaIndex (2,3,5),false,(349761/500000)⟩, ⟨areaIndex (1,2,5),true,(1914/15625)⟩,
   ⟨areaIndex (0,1,4),true,(138367/1000000)⟩, ⟨areaIndex (3,4,5),true,(150239/500000)⟩, ⟨areaIndex (2,3,4),true,(305321/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(4626/15625)⟩, ⟨areaIndex (1,3,8),false,(499519/1000000)⟩, ⟨areaIndex (0,4,9),true,(41693/100000)⟩,
   ⟨areaIndex (4,7,9),true,(190717/1000000)⟩, ⟨areaIndex (0,3,8),true,(20077/200000)⟩, ⟨areaIndex (3,5,7),true,(29901/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 23,[26],⟨areaIndex (2,3,4),false,(674647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[467, 46, 511, 512, 509, 27, 5],⟨areaIndex (4,5,7),true,(69677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[468, 47, 512, 513, 128, 34, 478],⟨areaIndex (5,7,8),true,(12441/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[468, 489, 17, 514, 41, 36, 476],⟨areaIndex (7,8,9),true,(31631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, true⟩,[460, 47, 500, 26, 462, 461],⟨areaIndex (1,2,7),false,(60941/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[461, 483, 33, 274, 23, 9],⟨areaIndex (4,5,8),true,(114479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[405, 3, 498, 500, 29, 495, 26],⟨areaIndex (2,3,7),true,(153107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[406, 4, 499, 501, 507, 32, 40],⟨areaIndex (2,7,9),true,(62917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[459, 480, 20, 502, 291, 12, 485],⟨areaIndex (3,4,7),true,(40319/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[460, 481, 21, 503, 37, 3, 482],⟨areaIndex (4,7,8),true,(28947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[11, 21, 494, 3, 11],⟨areaIndex (2,3,7),false,(457017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[45, 8, 42, 495, 528, 526, 40],⟨areaIndex (0,1,7),true,(64937/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64937/500000)⟩, ⟨areaIndex (2,3,7),false,(457017/1000000)⟩, ⟨areaIndex (4,7,8),true,(28947/250000)⟩,
   ⟨areaIndex (3,4,7),true,(40319/125000)⟩, ⟨areaIndex (2,7,9),true,(62917/500000)⟩, ⟨areaIndex (2,3,7),true,(153107/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(114479/1000000)⟩, ⟨areaIndex (1,2,7),false,(60941/125000)⟩, ⟨areaIndex (7,8,9),true,(31631/250000)⟩,
   ⟨areaIndex (5,7,8),true,(12441/100000)⟩, ⟨areaIndex (4,5,7),true,(69677/500000)⟩, ⟨areaIndex (2,3,4),false,(674647/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[459, 6, 488, 490, 522, 26, 151],⟨areaIndex (0,7,8),true,(102873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[460, 7, 489, 491, 469, 31],⟨areaIndex (1,4,8),false,(11769/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[461, 8, 490, 492, 35, 27, 20],⟨areaIndex (1,8,9),true,(43247/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[462, 9, 491, 493, 20, 504],⟨areaIndex (2,3,8),true,(2883/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[463, 10, 492, 494, 15, 42],⟨areaIndex (2,4,8),false,(203549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[464, 11, 493, 495, 18, 17],⟨areaIndex (2,5,8),false,(58699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[465, 12, 494, 496, 506, 48, 43],⟨areaIndex (2,8,9),true,(14421/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[465, 492, 494, 497, 508, 45, 44],⟨areaIndex (2,5,8),true,(327669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[466, 493, 495, 498, 13, 506, 12],⟨areaIndex (2,7,8),true,(52727/500000)⟩⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 21] ⟨areaIndex (2,4,9),true,(194713/1000000)⟩,
   .regular ⟨.polynomial 26,[10, 9, 514],⟨areaIndex (0,1,8),true,(325747/1000000)⟩⟩, .regular ⟨.polynomial 49,[534, 533, 16],⟨areaIndex (0,2,3),true,(339107/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(339107/1000000)⟩, ⟨areaIndex (0,1,8),true,(325747/1000000)⟩, ⟨areaIndex (2,4,9),true,(194713/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52727/500000)⟩, ⟨areaIndex (2,5,8),true,(327669/1000000)⟩, ⟨areaIndex (2,8,9),true,(14421/100000)⟩,
   ⟨areaIndex (2,5,8),false,(58699/100000)⟩, ⟨areaIndex (2,4,8),false,(203549/500000)⟩, ⟨areaIndex (2,3,8),true,(2883/25000)⟩,
   ⟨areaIndex (1,8,9),true,(43247/200000)⟩, ⟨areaIndex (1,4,8),false,(11769/20000)⟩, ⟨areaIndex (0,7,8),true,(102873/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 50,[480, 520, 15],⟨areaIndex (1,3,7),false,(478753/1000000)⟩⟩, .regular ⟨.polynomial 30,[521, 517, 15],⟨areaIndex (1,4,8),true,(75447/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 518, 16],⟨areaIndex (1,4,7),false,(189831/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 44, 505],⟨areaIndex (2,3,4),true,(152661/500000)⟩⟩,
   .regular ⟨.polynomial 33,[514, 512, 26],⟨areaIndex (2,4,5),true,(162677/500000)⟩⟩, .regular ⟨.polynomial 34,[513, 21, 501],⟨areaIndex (2,5,9),true,(155917/500000)⟩⟩,
   .regular ⟨.polynomial 2,[508, 506, 24],⟨areaIndex (3,4,5),true,(300479/1000000)⟩⟩, .regular ⟨.polynomial 3,[200, 52, 531, 314, 483],⟨areaIndex (1,2,3),true,(122497/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[315, 524, 301, 528, 18],⟨areaIndex (1,3,7),true,(5563/40000)⟩⟩, .regular ⟨.polynomial 4,[1, 510, 316, 521, 32],⟨areaIndex (1,3,9),true,(73659/500000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 510, 523, 512, 481],⟨areaIndex (2,3,8),true,(115321/1000000)⟩⟩, .regular ⟨.polynomial 7,[524, 512, 523, 4, 34],⟨areaIndex (3,5,9),true,(106831/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(106831/500000)⟩, ⟨areaIndex (2,3,8),true,(115321/1000000)⟩, ⟨areaIndex (1,3,9),true,(73659/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5563/40000)⟩, ⟨areaIndex (1,2,3),true,(122497/1000000)⟩, ⟨areaIndex (3,4,5),true,(300479/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(155917/500000)⟩, ⟨areaIndex (2,4,5),true,(162677/500000)⟩, ⟨areaIndex (2,3,4),true,(152661/500000)⟩,
   ⟨areaIndex (1,4,7),false,(189831/500000)⟩, ⟨areaIndex (1,4,8),true,(75447/250000)⟩, ⟨areaIndex (1,3,7),false,(478753/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 8,[39, 5, 544, 319, 499],⟨areaIndex (1,4,5),true,(31451/250000)⟩⟩, .regular ⟨.polynomial 46,[206, 510, 11, 15, 489],⟨areaIndex (2,4,8),true,(19401/200000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 516, 12, 7, 494],⟨areaIndex (4,5,8),true,(1431/12500)⟩⟩, .regular ⟨.polynomial 10,[10, 3, 9, 8, 40],⟨areaIndex (4,5,9),true,(58331/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 518, 50, 14, 47],⟨areaIndex (0,4,8),true,(24259/200000)⟩⟩, .regular ⟨.polynomial 37,[13, 180, 10, 552, 12, 551, 42],⟨areaIndex (0,4,7),true,(133217/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[494, 43, 519, 44, 8, 13, 325],⟨areaIndex (2,5,9),false,(387537/500000)⟩⟩, .regular ⟨.polynomial 44,[326, 13, 520, 45, 9, 14, 44],⟨areaIndex (1,4,9),true,(107489/250000)⟩⟩,
   .regular ⟨.polynomial 47,[536, 14, 40, 46, 29, 528, 26],⟨areaIndex (1,7,9),true,(27517/250000)⟩⟩, .regular ⟨.polynomial 15,[497, 34, 522, 237, 11, 531, 328],⟨areaIndex (2,7,9),false,(517593/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[554, 240, 6, 556, 166, 37, 506],⟨areaIndex (3,5,7),true,(74753/500000)⟩⟩, .regular ⟨.polynomial 48,[555, 522, 167, 525, 55, 523, 491],⟨areaIndex (0,3,8),true,(25097/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(25097/250000)⟩, ⟨areaIndex (3,5,7),true,(74753/500000)⟩, ⟨areaIndex (2,7,9),false,(517593/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(27517/250000)⟩, ⟨areaIndex (1,4,9),true,(107489/250000)⟩, ⟨areaIndex (2,5,9),false,(387537/500000)⟩,
   ⟨areaIndex (0,4,7),true,(133217/1000000)⟩, ⟨areaIndex (0,4,8),true,(24259/200000)⟩, ⟨areaIndex (4,5,9),true,(58331/250000)⟩,
   ⟨areaIndex (4,5,8),true,(1431/12500)⟩, ⟨areaIndex (2,4,8),true,(19401/200000)⟩, ⟨areaIndex (1,4,5),true,(31451/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 16,[12, 534, 18, 39, 536, 46, 49],⟨areaIndex (4,7,9),true,(596/3125)⟩⟩, .regular ⟨.polynomial 41,[37, 559, 16],⟨areaIndex (0,1,3),true,(361949/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 9, 528],⟨areaIndex (0,3,4),true,(314683/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 554, 2],⟨areaIndex (0,4,9),true,(416937/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[508, 26, 530],⟨areaIndex (1,3,8),false,(499517/1000000)⟩⟩, .regular ⟨.polynomial 45,[547, 8, 525],⟨areaIndex (1,5,9),true,(74017/250000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 16, 532],⟨areaIndex (2,3,4),true,(152663/500000)⟩⟩, .regular ⟨.polynomial 20,[533, 531, 16],⟨areaIndex (3,4,5),true,(939/3125)⟩⟩,
   .regular ⟨.polynomial 43,[24],⟨areaIndex (1,2,5),true,(122497/1000000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,5),false,(2186/3125)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(347337/500000)⟩⟩, .regular ⟨.polynomial 23,[30],⟨areaIndex (2,3,4),false,(337323/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(337323/500000)⟩, ⟨areaIndex (2,4,5),false,(347337/500000)⟩, ⟨areaIndex (2,3,5),false,(2186/3125)⟩,
   ⟨areaIndex (1,2,5),true,(122497/1000000)⟩, ⟨areaIndex (3,4,5),true,(939/3125)⟩, ⟨areaIndex (2,3,4),true,(152663/500000)⟩,
   ⟨areaIndex (1,5,9),true,(74017/250000)⟩, ⟨areaIndex (1,3,8),false,(499517/1000000)⟩, ⟨areaIndex (0,4,9),true,(416937/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(314683/1000000)⟩, ⟨areaIndex (0,1,3),true,(361949/1000000)⟩, ⟨areaIndex (4,7,9),true,(596/3125)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[305, 552, 47, 48, 577, 101],⟨areaIndex (0,2,7),false,(261993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[527, 54, 571, 572, 569, 32, 5],⟨areaIndex (4,5,7),true,(27871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[528, 55, 572, 573, 188, 42, 538],⟨areaIndex (5,7,8),true,(124411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[519, 541, 37, 332, 26, 7],⟨areaIndex (4,5,8),true,(114481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,3, false⟩,[50, 54, 556, 560, 534, 13, 16],⟨areaIndex (0,3,7),false,(61707/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[51, 55, 557, 561, 534, 467],⟨areaIndex (0,4,7),false,(478727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[52, 56, 558, 562, 519, 507],⟨areaIndex (4,5,7),false,(45239/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[466, 4, 559, 561, 35, 556, 32],⟨areaIndex (2,3,7),true,(153109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[467, 5, 560, 562, 568, 38, 49],⟨areaIndex (2,7,9),true,(25167/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[520, 541, 24, 563, 352, 13, 546],⟨areaIndex (3,4,7),true,(322553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[12, 23, 554, 2, 12],⟨areaIndex (2,3,7),false,(228507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[13, 24, 555, 3, 16, 12],⟨areaIndex (2,4,7),false,(51657/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(51657/125000)⟩, ⟨areaIndex (2,3,7),false,(228507/500000)⟩, ⟨areaIndex (3,4,7),true,(322553/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25167/200000)⟩, ⟨areaIndex (2,3,7),true,(153109/1000000)⟩, ⟨areaIndex (4,5,7),false,(45239/100000)⟩,
   ⟨areaIndex (0,4,7),false,(478727/1000000)⟩, ⟨areaIndex (0,3,7),false,(61707/125000)⟩, ⟨areaIndex (4,5,8),true,(114481/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(124411/1000000)⟩, ⟨areaIndex (4,5,7),true,(27871/200000)⟩, ⟨areaIndex (0,2,7),false,(261993/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 25, 556, 4, 12, 519],⟨areaIndex (3,4,7),false,(564699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,8, false⟩,[15, 26, 557, 5, 56, 551, 514],⟨areaIndex (4,7,8),false,(169103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[56, 11, 53, 558, 591, 589, 51],⟨areaIndex (0,1,7),true,(1039/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[57, 12, 54, 559, 17, 551],⟨areaIndex (3,5,7),false,(448287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[523, 12, 552, 554, 586, 34, 215],⟨areaIndex (0,7,8),true,(51437/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[524, 13, 553, 555, 45, 246, 20],⟨areaIndex (1,2,8),true,(151011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[525, 14, 554, 556, 44, 34, 24],⟨areaIndex (1,8,9),true,(108119/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[526, 15, 555, 557, 21, 20],⟨areaIndex (2,5,8),false,(146747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,7, false⟩,[527, 16, 556, 558, 9, 8, 564],⟨areaIndex (2,7,8),false,(362151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, true⟩,[8, 71, 377, 559, 16, 15],⟨areaIndex (0,7,8),false,(409677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[528, 555, 557, 560, 571, 53, 52],⟨areaIndex (2,5,8),true,(327671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[529, 556, 558, 561, 15, 569, 14],⟨areaIndex (2,7,8),true,(21091/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(21091/200000)⟩, ⟨areaIndex (2,5,8),true,(327671/1000000)⟩, ⟨areaIndex (0,7,8),false,(409677/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(362151/1000000)⟩, ⟨areaIndex (2,5,8),false,(146747/250000)⟩, ⟨areaIndex (1,8,9),true,(108119/500000)⟩,
   ⟨areaIndex (1,2,8),true,(151011/1000000)⟩, ⟨areaIndex (0,7,8),true,(51437/500000)⟩, ⟨areaIndex (3,5,7),false,(448287/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1039/8000)⟩, ⟨areaIndex (4,7,8),false,(169103/500000)⟩, ⟨areaIndex (3,4,7),false,(564699/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(271330978633/500000000000)⟩, ⟨areaIndex (0,1,3),true,(361949/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(51107769027/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(31351360077/62500000000)⟩,
   ⟨areaIndex (0,1,7),true,(1039/8000)⟩, ⟨areaIndex (0,1,8),true,(325747/1000000)⟩, ⟨areaIndex (0,1,8),false,(13663/20000)⟩,
   ⟨areaIndex (0,2,3),true,(339107/1000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),false,(261993/500000)⟩, ⟨areaIndex (0,3,4),true,(314683/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(34533/200000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(25097/250000)⟩, ⟨areaIndex (0,4,5),false,(31351360077/62500000000)⟩, ⟨areaIndex (0,4,7),true,(133217/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(24259/200000)⟩, ⟨areaIndex (0,4,8),false,(562753/1000000)⟩, ⟨areaIndex (0,4,9),true,(416937/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(114587/1000000)⟩, ⟨areaIndex (0,5,9),true,(300587/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(51437/500000)⟩, ⟨areaIndex (0,7,8),false,(409677/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(122497/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(122497/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,2,7),false,(60941/125000)⟩, ⟨areaIndex (1,2,8),true,(151011/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(701197/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),true,(5223672963/12500000000)⟩, ⟨areaIndex (1,3,7),false,(478753/1000000)⟩, ⟨areaIndex (1,3,8),false,(499517/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(73659/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(31451/250000)⟩,
   ⟨areaIndex (1,4,5),false,(35621/62500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(189831/500000)⟩,
   ⟨areaIndex (1,4,8),true,(75447/250000)⟩, ⟨areaIndex (1,4,8),false,(11769/20000)⟩, ⟨areaIndex (1,4,9),true,(107489/250000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,8),false,(382419/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(108119/500000)⟩, ⟨areaIndex (2,3,4),true,(152663/500000)⟩, ⟨areaIndex (2,3,4),false,(337323/500000)⟩,
   ⟨areaIndex (2,3,5),true,(83299225431/200000000000)⟩, ⟨areaIndex (2,3,5),false,(2186/3125)⟩, ⟨areaIndex (2,3,7),true,(153109/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(228507/500000)⟩, ⟨areaIndex (2,3,8),true,(115321/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(467032783347/1000000000000)⟩, ⟨areaIndex (2,4,5),true,(162677/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(51657/125000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(327671/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(146747/250000)⟩, ⟨areaIndex (2,5,9),true,(155917/500000)⟩, ⟨areaIndex (2,5,9),false,(387537/500000)⟩,
   ⟨areaIndex (2,7,8),true,(21091/200000)⟩, ⟨areaIndex (2,7,8),false,(362151/1000000)⟩, ⟨areaIndex (2,7,9),true,(25167/200000)⟩,
   ⟨areaIndex (2,7,9),false,(517593/1000000)⟩, ⟨areaIndex (3,4,5),true,(939/3125)⟩, ⟨areaIndex (3,4,7),true,(322553/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(564699/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(74753/500000)⟩, ⟨areaIndex (3,5,7),false,(448287/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(106831/500000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,7,8),true,(101347/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(58891/200000)⟩, ⟨areaIndex (4,5,7),true,(27871/200000)⟩, ⟨areaIndex (4,5,7),false,(45239/100000)⟩,
   ⟨areaIndex (4,5,8),true,(114481/1000000)⟩, ⟨areaIndex (4,5,8),false,(396107/1000000)⟩, ⟨areaIndex (4,7,8),true,(28947/250000)⟩,
   ⟨areaIndex (4,7,8),false,(169103/500000)⟩, ⟨areaIndex (4,7,9),true,(596/3125)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmpStage2
