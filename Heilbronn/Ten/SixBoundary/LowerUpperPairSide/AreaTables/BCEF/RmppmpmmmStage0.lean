module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(313791/500000)), ((21139/200000),(292259/1000000)), ((110019/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(292259/1000000)), ((303021/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((325701/1000000),(761339/1000000)), ((151047/1000000),(24807/40000)), ((431539/1000000),(32503/40000)), ((463523/1000000),(429951/500000)), ((308297/500000),(1)), ((119863/1000000),(740911/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(536048188361/1000000000000)⟩, ⟨areaIndex (3,8,9),false,(447456686157/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(411396879/500000000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(449509713943/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(807670561091/1000000000000)⟩,
   ⟨areaIndex (2,3,9),false,(110184224397/250000000000)⟩, ⟨areaIndex (2,3,5),false,(239768233/250000000)⟩, ⟨areaIndex (2,3,4),false,(863207567/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(364979009369/500000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(292259/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(292259/1000000)⟩, ⟨areaIndex (0,1,3),false,(354622212631/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(231591672587/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(707741/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(147817/1000000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(115112251629/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (536048188361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (447456686157/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (411396879/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (449509713943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (807670561091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (110184224397/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239768233/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (863207567/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (364979009369/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (292259/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (292259/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (354622212631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (231591672587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (707741/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (147817/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (115112251629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 2 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 3 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 1 3 5 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 1 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (4,5,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 7 1 3 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 8 3 5 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 5 1 2 4 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 2 3 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,4,5,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,4,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (5,7,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (0,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 8 0 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 3 4 5 7 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (3,4,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 4 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27],⟨areaIndex (7,8,9),false,(6967/31250)⟩⟩, .regular ⟨.polynomial 1,[9, 39, 32],⟨areaIndex (2,3,8),false,(61401/125000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 32, 24],⟨areaIndex (3,7,9),false,(225397/500000)⟩⟩, .regular ⟨.polynomial 3,[68, 60, 67, 66, 21],⟨areaIndex (0,2,5),true,(102853/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 53, 68, 59, 23],⟨areaIndex (1,2,5),true,(20639/200000)⟩⟩, .regular ⟨.polynomial 5,[59, 46, 56, 48, 10],⟨areaIndex (1,2,3),true,(96931/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 47, 57, 48, 22],⟨areaIndex (2,5,9),true,(26707/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 35, 56, 48, 14],⟨areaIndex (1,3,9),true,(137437/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 36, 0, 37, 21],⟨areaIndex (3,8,9),true,(26057/125000)⟩⟩, .regular ⟨.polynomial 9,[52, 37, 15, 13, 16],⟨areaIndex (3,4,9),true,(295619/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 41, 60, 48, 18],⟨areaIndex (1,4,8),true,(61169/250000)⟩⟩, .regular ⟨.polynomial 11,[53, 33, 4, 41, 13],⟨areaIndex (2,5,7),true,(57333/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(57333/500000)⟩, ⟨areaIndex (1,4,8),true,(61169/250000)⟩, ⟨areaIndex (3,4,9),true,(295619/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(26057/125000)⟩, ⟨areaIndex (1,3,9),true,(137437/1000000)⟩, ⟨areaIndex (2,5,9),true,(26707/250000)⟩,
   ⟨areaIndex (1,2,3),true,(96931/1000000)⟩, ⟨areaIndex (1,2,5),true,(20639/200000)⟩, ⟨areaIndex (0,2,5),true,(102853/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(225397/500000)⟩, ⟨areaIndex (2,3,8),false,(61401/125000)⟩, ⟨areaIndex (7,8,9),false,(6967/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 34, 42, 36, 9],⟨areaIndex (4,5,7),true,(28779/250000)⟩⟩, .regular ⟨.polynomial 13,[64, 41, 58, 54, 25],⟨areaIndex (2,5,9),true,(122283/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 36, 42, 38, 14],⟨areaIndex (3,7,9),true,(17169/100000)⟩⟩, .regular ⟨.polynomial 15,[58, 59, 46, 68, 53, 63, 13],⟨areaIndex (1,4,7),true,(6307/31250)⟩⟩,
   .regular ⟨.polynomial 16,[58, 60, 45, 69, 52, 64, 14],⟨areaIndex (1,5,7),true,(6307/31250)⟩⟩, .regular ⟨.polynomial 17,[45, 70, 3, 65, 58, 0, 24],⟨areaIndex (1,7,9),true,(24681/250000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 0, 39, 66, 46, 62, 19],⟨areaIndex (1,5,7),true,(55687/250000)⟩⟩, .regular ⟨.polynomial 19,[79, 57, 48, 82, 77, 59, 27],⟨areaIndex (0,5,8),true,(126367/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 58, 49, 74, 67, 60, 28],⟨areaIndex (1,5,8),true,(274397/1000000)⟩⟩, .regular ⟨.polynomial 21,[62, 65, 13, 56, 72, 48, 20],⟨areaIndex (1,2,3),true,(3373/25000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 44, 71, 56, 17, 7, 29],⟨areaIndex (1,7,9),true,(24713/250000)⟩⟩, .regular ⟨.polynomial 23,[81, 3, 52],⟨areaIndex (0,3,5),true,(312367/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(312367/1000000)⟩, ⟨areaIndex (1,7,9),true,(24713/250000)⟩, ⟨areaIndex (1,2,3),true,(3373/25000)⟩,
   ⟨areaIndex (1,5,8),true,(274397/1000000)⟩, ⟨areaIndex (0,5,8),true,(126367/1000000)⟩, ⟨areaIndex (1,5,7),true,(55687/250000)⟩,
   ⟨areaIndex (1,7,9),true,(24681/250000)⟩, ⟨areaIndex (1,5,7),true,(6307/31250)⟩, ⟨areaIndex (1,4,7),true,(6307/31250)⟩,
   ⟨areaIndex (3,7,9),true,(17169/100000)⟩, ⟨areaIndex (2,5,9),true,(122283/1000000)⟩, ⟨areaIndex (4,5,7),true,(28779/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[12, 59, 47],⟨areaIndex (2,5,8),true,(150333/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 49, 47],⟨areaIndex (4,5,9),true,(75279/250000)⟩⟩,
   .support 26 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [63, 26] ⟨areaIndex (2,5,9),true,(26561/200000)⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(3373/25000)⟩⟩,
   .regular ⟨.polynomial 28,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[71],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[73],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[45, 63, 15, 79, 82, 72, 68],⟨areaIndex (2,7,9),true,(56171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[46, 63, 21, 79, 10, 75],⟨areaIndex (2,3,8),true,(11527/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[47, 64, 22, 80, 87, 41],⟨areaIndex (2,4,8),false,(122193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[48, 65, 23, 81, 85, 75, 71],⟨areaIndex (2,8,9),true,(151027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[49, 66, 24, 82, 46, 5],⟨areaIndex (4,5,8),false,(209107/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(209107/1000000)⟩, ⟨areaIndex (2,8,9),true,(151027/1000000)⟩, ⟨areaIndex (2,4,8),false,(122193/250000)⟩,
   ⟨areaIndex (2,3,8),true,(11527/50000)⟩, ⟨areaIndex (2,7,9),true,(56171/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(3373/25000)⟩,
   ⟨areaIndex (2,5,9),true,(26561/200000)⟩, ⟨areaIndex (4,5,9),true,(75279/250000)⟩, ⟨areaIndex (2,5,8),true,(150333/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[49, 65, 15, 83, 8, 7],⟨areaIndex (2,5,8),false,(22143/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[50, 66, 16, 84, 82, 39],⟨areaIndex (5,8,9),false,(19677/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[47, 58, 15, 82, 84, 64, 12],⟨areaIndex (4,5,7),true,(30283/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[47, 70, 77, 6, 35, 15, 96],⟨areaIndex (0,5,8),true,(164963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[48, 71, 78, 7, 18, 54],⟨areaIndex (1,3,8),false,(15449/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[49, 72, 79, 8, 13, 90, 87],⟨areaIndex (1,5,8),true,(298991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[50, 73, 80, 9, 93, 54, 52],⟨areaIndex (1,8,9),false,(726407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[51, 74, 81, 10, 49, 46],⟨areaIndex (3,8,9),false,(88481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[15, 73, 19, 11, 87, 77],⟨areaIndex (3,4,8),true,(47399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[11, 70, 80, 84, 14, 9],⟨areaIndex (4,5,7),false,(229341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 69, 81, 34, 87, 74, 37],⟨areaIndex (3,7,9),true,(108941/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[49, 69, 0, 77, 89, 20],⟨areaIndex (2,5,7),true,(4939/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4939/40000)⟩, ⟨areaIndex (3,7,9),true,(108941/500000)⟩, ⟨areaIndex (4,5,7),false,(229341/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(47399/500000)⟩, ⟨areaIndex (3,8,9),false,(88481/200000)⟩, ⟨areaIndex (1,8,9),false,(726407/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(298991/1000000)⟩, ⟨areaIndex (1,3,8),false,(15449/31250)⟩, ⟨areaIndex (0,5,8),true,(164963/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30283/250000)⟩, ⟨areaIndex (5,8,9),false,(19677/40000)⟩, ⟨areaIndex (2,5,8),false,(22143/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[50, 69, 39, 77, 19, 89],⟨areaIndex (2,3,8),false,(243209/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[11, 69, 71, 72, 45, 111, 110],⟨areaIndex (0,2,7),true,(65013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[12, 70, 72, 73, 22, 102, 101],⟨areaIndex (1,2,7),true,(136089/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 107, 86],⟨areaIndex (0,2,8),true,(158013/500000)⟩⟩,
   .regular ⟨.polynomial 31,[110, 12, 81],⟨areaIndex (0,3,5),true,(350963/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 97, 88],⟨areaIndex (1,2,8),true,(322089/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[68, 101, 9],⟨areaIndex (1,4,8),false,(520507/1000000)⟩⟩, .regular ⟨.polynomial 34,[94, 23, 79],⟨areaIndex (2,4,9),true,(149171/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 91, 79],⟨areaIndex (2,5,8),true,(12379/40000)⟩⟩, .regular ⟨.polynomial 36,[18, 81, 79],⟨areaIndex (4,5,9),true,(76783/250000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 13, 105, 101, 72],⟨areaIndex (2,3,8),true,(230811/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 87, 108, 100, 30],⟨areaIndex (1,3,9),true,(34879/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(34879/200000)⟩, ⟨areaIndex (2,3,8),true,(230811/1000000)⟩, ⟨areaIndex (4,5,9),true,(76783/250000)⟩,
   ⟨areaIndex (2,5,8),true,(12379/40000)⟩, ⟨areaIndex (2,4,9),true,(149171/500000)⟩, ⟨areaIndex (1,4,8),false,(520507/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(322089/1000000)⟩, ⟨areaIndex (0,3,5),true,(350963/1000000)⟩, ⟨areaIndex (0,2,8),true,(158013/500000)⟩,
   ⟨areaIndex (1,2,7),true,(136089/1000000)⟩, ⟨areaIndex (0,2,7),true,(65013/500000)⟩, ⟨areaIndex (2,3,8),false,(243209/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[107, 88, 0, 89, 73],⟨areaIndex (3,8,9),true,(211927/1000000)⟩⟩, .regular ⟨.polynomial 38,[104, 90, 2, 94, 32],⟨areaIndex (3,4,8),true,(47413/500000)⟩⟩,
   .regular ⟨.polynomial 39,[126, 104, 9, 34, 75],⟨areaIndex (0,2,5),true,(28251/250000)⟩⟩, .regular ⟨.polynomial 40,[47, 85, 44, 87, 17],⟨areaIndex (1,7,9),true,(21521/125000)⟩⟩,
   .regular ⟨.polynomial 15,[107, 108, 2, 13, 102, 112, 15],⟨areaIndex (1,4,7),true,(212561/1000000)⟩⟩, .regular ⟨.polynomial 18,[94, 1, 86, 113, 93, 109, 21],⟨areaIndex (1,5,7),true,(240731/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[116, 101, 4, 15, 113, 105, 11],⟨areaIndex (2,3,7),true,(40219/200000)⟩⟩, .regular ⟨.polynomial 42,[97, 32, 89, 8, 95, 102, 30],⟨areaIndex (3,7,9),true,(57871/250000)⟩⟩,
   .regular ⟨.polynomial 43,[122, 97, 106, 117, 14, 101, 39],⟨areaIndex (1,4,8),true,(261661/1000000)⟩⟩, .regular ⟨.polynomial 44,[97, 104, 42, 96, 110, 92, 40],⟨areaIndex (7,8,9),true,(11789/125000)⟩⟩,
   .regular ⟨.polynomial 45,[81, 80, 12],⟨areaIndex (1,5,9),false,(109929/125000)⟩⟩, .regular ⟨.polynomial 46,[9, 98, 96],⟨areaIndex (3,4,7),true,(140413/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(140413/500000)⟩, ⟨areaIndex (1,5,9),false,(109929/125000)⟩, ⟨areaIndex (7,8,9),true,(11789/125000)⟩,
   ⟨areaIndex (1,4,8),true,(261661/1000000)⟩, ⟨areaIndex (3,7,9),true,(57871/250000)⟩, ⟨areaIndex (2,3,7),true,(40219/200000)⟩,
   ⟨areaIndex (1,5,7),true,(240731/1000000)⟩, ⟨areaIndex (1,4,7),true,(212561/1000000)⟩, ⟨areaIndex (1,7,9),true,(21521/125000)⟩,
   ⟨areaIndex (0,2,5),true,(28251/250000)⟩, ⟨areaIndex (3,4,8),true,(47413/500000)⟩, ⟨areaIndex (3,8,9),true,(211927/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[95, 94, 2],⟨areaIndex (5,8,9),true,(35039/125000)⟩⟩, .support 48 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [19, 39] ⟨areaIndex (1,2,4),true,(841/5000)⟩,
   .support 26 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [18, 74] ⟨areaIndex (2,5,9),true,(142011/1000000)⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [21, 34] ⟨areaIndex (1,2,3),true,(83219/500000)⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(83219/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[91, 5, 12, 125, 128, 118, 21],⟨areaIndex (2,7,9),true,(114353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[92, 16, 9, 125, 2, 121],⟨areaIndex (2,3,8),true,(234157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[93, 17, 10, 126, 5, 87],⟨areaIndex (2,4,8),false,(242273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[94, 18, 11, 127, 131, 121, 24],⟨areaIndex (2,8,9),true,(157061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[95, 19, 12, 128, 92, 51],⟨areaIndex (4,5,8),false,(209079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[95, 111, 40, 129, 5, 53],⟨areaIndex (2,5,8),false,(110123/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[40, 13, 19, 127, 129, 109, 25],⟨areaIndex (4,5,7),true,(122063/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(122063/1000000)⟩, ⟨areaIndex (2,5,8),false,(110123/200000)⟩, ⟨areaIndex (4,5,8),false,(209079/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(157061/1000000)⟩, ⟨areaIndex (2,4,8),false,(242273/500000)⟩, ⟨areaIndex (2,3,8),true,(234157/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(114353/1000000)⟩, ⟨areaIndex (1,2,5),true,(83219/500000)⟩, ⟨areaIndex (1,2,3),true,(83219/500000)⟩,
   ⟨areaIndex (2,5,9),true,(142011/1000000)⟩, ⟨areaIndex (1,2,4),true,(841/5000)⟩, ⟨areaIndex (5,8,9),true,(35039/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[92, 22, 122, 5, 21, 31, 141],⟨areaIndex (0,5,8),true,(89287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[93, 23, 123, 6, 9, 99],⟨areaIndex (1,3,8),false,(488729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[94, 24, 124, 7, 9, 135, 132],⟨areaIndex (1,5,8),true,(60503/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[95, 25, 125, 8, 93, 90],⟨areaIndex (3,8,9),false,(441869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[59, 117, 31, 9, 139, 100, 17],⟨areaIndex (1,8,9),false,(179961/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[60, 118, 32, 10, 132, 122],⟨areaIndex (3,4,8),true,(95169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[10, 115, 125, 129, 59, 8],⟨areaIndex (4,5,7),false,(228667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[93, 113, 23, 121, 133, 16],⟨areaIndex (2,5,7),true,(31649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[94, 19, 31, 121, 63, 133],⟨areaIndex (2,3,8),false,(484971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[55, 23, 115, 116, 30, 41, 154],⟨areaIndex (0,2,7),true,(69499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[56, 24, 116, 117, 17, 40, 145],⟨areaIndex (1,2,7),true,(150389/1000000)⟩⟩, .regular ⟨.polynomial 0,[122, 25],⟨areaIndex (3,5,9),true,(347081/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(347081/500000)⟩, ⟨areaIndex (1,2,7),true,(150389/1000000)⟩, ⟨areaIndex (0,2,7),true,(69499/500000)⟩,
   ⟨areaIndex (2,3,8),false,(484971/1000000)⟩, ⟨areaIndex (2,5,7),true,(31649/250000)⟩, ⟨areaIndex (4,5,7),false,(228667/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(95169/1000000)⟩, ⟨areaIndex (1,8,9),false,(179961/250000)⟩, ⟨areaIndex (3,8,9),false,(441869/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(60503/200000)⟩, ⟨areaIndex (1,3,8),false,(488729/1000000)⟩, ⟨areaIndex (0,5,8),true,(89287/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 50,[2, 155, 29],⟨areaIndex (0,2,3),true,(433093/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 153, 132],⟨areaIndex (0,2,8),true,(162499/500000)⟩⟩,
   .regular ⟨.polynomial 31,[156, 13, 127],⟨areaIndex (0,3,5),true,(182287/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 143, 134],⟨areaIndex (1,2,8),true,(336389/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 147, 10],⟨areaIndex (1,4,8),false,(65017/125000)⟩⟩, .regular ⟨.polynomial 34,[140, 23, 125],⟨areaIndex (2,4,9),true,(300353/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 137, 125],⟨areaIndex (2,5,8),true,(78149/250000)⟩⟩, .regular ⟨.polynomial 36,[19, 127, 125],⟨areaIndex (4,5,9),true,(308063/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 14, 151, 147, 118],⟨areaIndex (2,3,8),true,(234221/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 9, 154, 146, 76],⟨areaIndex (1,3,9),true,(198541/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[153, 10, 0, 135, 119],⟨areaIndex (3,8,9),true,(214241/1000000)⟩⟩, .regular ⟨.polynomial 38,[150, 136, 2, 140, 78],⟨areaIndex (3,4,8),true,(3807/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(3807/40000)⟩, ⟨areaIndex (3,8,9),true,(214241/1000000)⟩, ⟨areaIndex (1,3,9),true,(198541/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(234221/1000000)⟩, ⟨areaIndex (4,5,9),true,(308063/1000000)⟩, ⟨areaIndex (2,5,8),true,(78149/250000)⟩,
   ⟨areaIndex (2,4,9),true,(300353/1000000)⟩, ⟨areaIndex (1,4,8),false,(65017/125000)⟩, ⟨areaIndex (1,2,8),true,(336389/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(182287/500000)⟩, ⟨areaIndex (0,2,8),true,(162499/500000)⟩, ⟨areaIndex (0,2,3),true,(433093/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[172, 150, 9, 31, 121],⟨areaIndex (0,2,5),true,(1976/15625)⟩⟩, .regular ⟨.polynomial 51,[32, 13, 158, 34, 80],⟨areaIndex (1,5,9),true,(118021/500000)⟩⟩,
   .regular ⟨.polynomial 40,[45, 132, 44, 134, 19],⟨areaIndex (1,7,9),true,(46089/250000)⟩⟩, .regular ⟨.polynomial 15,[154, 155, 3, 16, 149, 159, 18],⟨areaIndex (1,4,7),true,(2161/10000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 1, 39, 160, 16, 156, 24],⟨areaIndex (1,5,7),true,(121949/500000)⟩⟩, .regular ⟨.polynomial 41,[163, 148, 5, 18, 160, 152, 12],⟨areaIndex (2,3,7),true,(203947/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[144, 33, 136, 9, 18, 149, 31],⟨areaIndex (3,7,9),true,(236389/1000000)⟩⟩, .regular ⟨.polynomial 43,[41, 144, 153, 164, 15, 148, 86],⟨areaIndex (1,4,8),true,(132609/500000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 142, 17, 154, 7, 8, 87],⟨areaIndex (0,4,8),true,(169823/1000000)⟩⟩, .regular ⟨.polynomial 44,[21, 152, 42, 144, 158, 140, 88],⟨areaIndex (7,8,9),true,(95273/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[129, 128, 14],⟨areaIndex (1,5,9),false,(878501/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 146, 144],⟨areaIndex (3,4,7),true,(11247/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(11247/40000)⟩, ⟨areaIndex (1,5,9),false,(878501/1000000)⟩, ⟨areaIndex (7,8,9),true,(95273/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(169823/1000000)⟩, ⟨areaIndex (1,4,8),true,(132609/500000)⟩, ⟨areaIndex (3,7,9),true,(236389/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(203947/1000000)⟩, ⟨areaIndex (1,5,7),true,(121949/500000)⟩, ⟨areaIndex (1,4,7),true,(2161/10000)⟩,
   ⟨areaIndex (1,7,9),true,(46089/250000)⟩, ⟨areaIndex (1,5,9),true,(118021/500000)⟩, ⟨areaIndex (0,2,5),true,(1976/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[143, 142, 2],⟨areaIndex (5,8,9),true,(281273/1000000)⟩⟩, .support 48 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [21, 41] ⟨areaIndex (1,2,4),true,(177057/1000000)⟩,
   .support 26 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [20, 122] ⟨areaIndex (2,5,9),true,(142969/1000000)⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 37] ⟨areaIndex (1,2,3),true,(87841/500000)⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(87841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[139, 5, 13, 173, 176, 166, 23],⟨areaIndex (2,7,9),true,(57281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[140, 18, 10, 173, 2, 169],⟨areaIndex (2,3,8),true,(117603/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[141, 19, 11, 174, 5, 135],⟨areaIndex (2,4,8),false,(483201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[142, 20, 12, 175, 179, 169, 26],⟨areaIndex (2,8,9),true,(19711/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[143, 21, 13, 176, 140, 99],⟨areaIndex (4,5,8),false,(104537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[143, 159, 43, 177, 5, 101],⟨areaIndex (2,5,8),false,(274873/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[144, 160, 44, 178, 21, 133],⟨areaIndex (5,8,9),false,(491507/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(491507/1000000)⟩, ⟨areaIndex (2,5,8),false,(274873/500000)⟩, ⟨areaIndex (4,5,8),false,(104537/500000)⟩,
   ⟨areaIndex (2,8,9),true,(19711/125000)⟩, ⟨areaIndex (2,4,8),false,(483201/1000000)⟩, ⟨areaIndex (2,3,8),true,(117603/500000)⟩,
   ⟨areaIndex (2,7,9),true,(57281/500000)⟩, ⟨areaIndex (1,2,5),true,(87841/500000)⟩, ⟨areaIndex (1,2,3),true,(87841/500000)⟩,
   ⟨areaIndex (2,5,9),true,(142969/1000000)⟩, ⟨areaIndex (1,2,4),true,(177057/1000000)⟩, ⟨areaIndex (5,8,9),true,(281273/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[43, 14, 21, 176, 178, 158, 28],⟨areaIndex (4,5,7),true,(24493/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[141, 25, 171, 6, 24, 34, 190],⟨areaIndex (0,5,8),true,(36893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[142, 26, 172, 7, 10, 148],⟨areaIndex (1,3,8),false,(6091/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[143, 27, 173, 8, 10, 184, 181],⟨areaIndex (1,5,8),true,(303559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[144, 28, 174, 9, 142, 139],⟨areaIndex (3,8,9),false,(220883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[108, 166, 34, 10, 188, 149, 18],⟨areaIndex (1,8,9),false,(359363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[109, 167, 35, 11, 181, 171],⟨areaIndex (3,4,8),true,(23819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[11, 164, 174, 178, 108, 9],⟨areaIndex (4,5,7),false,(228451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[142, 162, 25, 170, 182, 17],⟨areaIndex (2,5,7),true,(126921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[143, 20, 34, 170, 112, 182],⟨areaIndex (2,3,8),false,(60489/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[10, 24, 164, 165, 33, 44, 203],⟨areaIndex (0,2,7),true,(143383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[11, 25, 165, 166, 18, 43, 194],⟨areaIndex (1,2,7),true,(155079/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(155079/1000000)⟩, ⟨areaIndex (0,2,7),true,(143383/1000000)⟩, ⟨areaIndex (2,3,8),false,(60489/125000)⟩,
   ⟨areaIndex (2,5,7),true,(126921/1000000)⟩, ⟨areaIndex (4,5,7),false,(228451/1000000)⟩, ⟨areaIndex (3,4,8),true,(23819/250000)⟩,
   ⟨areaIndex (1,8,9),false,(359363/500000)⟩, ⟨areaIndex (3,8,9),false,(220883/500000)⟩, ⟨areaIndex (1,5,8),true,(303559/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(6091/12500)⟩, ⟨areaIndex (0,5,8),true,(36893/200000)⟩, ⟨areaIndex (4,5,7),true,(24493/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[171, 26],⟨areaIndex (3,5,9),true,(695123/1000000)⟩⟩, .regular ⟨.polynomial 50,[2, 204, 31],⟨areaIndex (0,2,3),true,(44033/100000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 202, 181],⟨areaIndex (0,2,8),true,(329383/1000000)⟩⟩, .regular ⟨.polynomial 53,[205, 30, 8],⟨areaIndex (0,3,4),true,(358099/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[206, 14, 177],⟨areaIndex (0,3,5),true,(74093/200000)⟩⟩, .regular ⟨.polynomial 32,[5, 193, 184],⟨areaIndex (1,2,8),true,(341079/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[164, 197, 11],⟨areaIndex (1,4,8),false,(520029/1000000)⟩⟩, .regular ⟨.polynomial 34,[190, 25, 175],⟨areaIndex (2,4,9),true,(150281/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 187, 175],⟨areaIndex (2,5,8),true,(312921/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 177, 175],⟨areaIndex (4,5,9),true,(61693/200000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 15, 201, 197, 168],⟨areaIndex (2,3,8),true,(117613/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 10, 204, 196, 126],⟨areaIndex (1,3,9),true,(102901/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(102901/500000)⟩, ⟨areaIndex (2,3,8),true,(117613/500000)⟩, ⟨areaIndex (4,5,9),true,(61693/200000)⟩,
   ⟨areaIndex (2,5,8),true,(312921/1000000)⟩, ⟨areaIndex (2,4,9),true,(150281/500000)⟩, ⟨areaIndex (1,4,8),false,(520029/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(341079/1000000)⟩, ⟨areaIndex (0,3,5),true,(74093/200000)⟩, ⟨areaIndex (0,3,4),true,(358099/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(329383/1000000)⟩, ⟨areaIndex (0,2,3),true,(44033/100000)⟩, ⟨areaIndex (3,5,9),true,(695123/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[203, 11, 0, 185, 169],⟨areaIndex (3,8,9),true,(107597/500000)⟩⟩, .regular ⟨.polynomial 38,[200, 186, 2, 190, 128],⟨areaIndex (3,4,8),true,(47639/500000)⟩⟩,
   .regular ⟨.polynomial 39,[222, 200, 9, 33, 171],⟨areaIndex (0,2,5),true,(4091/31250)⟩⟩, .regular ⟨.polynomial 51,[34, 14, 208, 36, 130],⟨areaIndex (1,5,9),true,(61009/250000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 182, 47, 184, 20],⟨areaIndex (1,7,9),true,(9363/50000)⟩⟩, .regular ⟨.polynomial 54,[183, 13, 185, 12, 7, 220, 178],⟨areaIndex (4,5,7),true,(30631/250000)⟩⟩,
   .regular ⟨.polynomial 15,[205, 206, 4, 18, 200, 210, 20],⟨areaIndex (1,4,7),true,(27191/125000)⟩⟩, .regular ⟨.polynomial 18,[192, 2, 42, 211, 18, 207, 26],⟨areaIndex (1,5,7),true,(244971/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[214, 199, 6, 20, 211, 203, 13],⟨areaIndex (2,3,7),true,(102439/500000)⟩⟩, .regular ⟨.polynomial 42,[195, 36, 187, 10, 20, 200, 34],⟨areaIndex (3,7,9),true,(118707/500000)⟩⟩,
   .regular ⟨.polynomial 43,[44, 195, 204, 215, 16, 199, 137],⟨areaIndex (1,4,8),true,(266607/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 193, 18, 205, 8, 9, 138],⟨areaIndex (0,4,8),true,(172859/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(172859/1000000)⟩, ⟨areaIndex (1,4,8),true,(266607/1000000)⟩, ⟨areaIndex (3,7,9),true,(118707/500000)⟩,
   ⟨areaIndex (2,3,7),true,(102439/500000)⟩, ⟨areaIndex (1,5,7),true,(244971/1000000)⟩, ⟨areaIndex (1,4,7),true,(27191/125000)⟩,
   ⟨areaIndex (4,5,7),true,(30631/250000)⟩, ⟨areaIndex (1,7,9),true,(9363/50000)⟩, ⟨areaIndex (1,5,9),true,(61009/250000)⟩,
   ⟨areaIndex (0,2,5),true,(4091/31250)⟩, ⟨areaIndex (3,4,8),true,(47639/500000)⟩, ⟨areaIndex (3,8,9),true,(107597/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[23, 203, 45, 195, 209, 191, 139],⟨areaIndex (7,8,9),true,(9547/100000)⟩⟩, .regular ⟨.polynomial 46,[11, 196, 194],⟨areaIndex (3,4,7),true,(140639/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 194, 192],⟨areaIndex (4,5,9),true,(77131/250000)⟩⟩, .regular ⟨.polynomial 47,[194, 193, 2],⟨areaIndex (5,8,9),true,(28147/100000)⟩⟩,
   .support 48 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [22, 44] ⟨areaIndex (1,2,4),true,(89987/500000)⟩, .support 26 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [21, 173] ⟨areaIndex (2,5,9),true,(35767/250000)⟩,
   .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 39] ⟨areaIndex (1,2,3),true,(89307/500000)⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(89307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[190, 6, 13, 224, 227, 217, 24],⟨areaIndex (2,7,9),true,(14323/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[191, 19, 10, 224, 2, 220],⟨areaIndex (2,3,8),true,(235539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[192, 20, 11, 225, 5, 186],⟨areaIndex (2,4,8),false,(482771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[193, 21, 12, 226, 230, 220, 27],⟨areaIndex (2,8,9),true,(157753/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(157753/1000000)⟩, ⟨areaIndex (2,4,8),false,(482771/1000000)⟩, ⟨areaIndex (2,3,8),true,(235539/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14323/125000)⟩, ⟨areaIndex (1,2,5),true,(89307/500000)⟩, ⟨areaIndex (1,2,3),true,(89307/500000)⟩,
   ⟨areaIndex (2,5,9),true,(35767/250000)⟩, ⟨areaIndex (1,2,4),true,(89987/500000)⟩, ⟨areaIndex (5,8,9),true,(28147/100000)⟩,
   ⟨areaIndex (4,5,9),true,(77131/250000)⟩, ⟨areaIndex (3,4,7),true,(140639/500000)⟩, ⟨areaIndex (7,8,9),true,(9547/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[194, 22, 13, 227, 191, 150],⟨areaIndex (4,5,8),false,(13067/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[194, 210, 45, 228, 5, 152],⟨areaIndex (2,5,8),false,(549471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[195, 211, 46, 229, 22, 184],⟨areaIndex (5,8,9),false,(122689/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[45, 14, 22, 227, 229, 209, 12],⟨areaIndex (4,5,7),true,(61287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[192, 26, 222, 6, 25, 35, 241],⟨areaIndex (0,5,8),true,(11679/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[193, 27, 223, 7, 10, 199],⟨areaIndex (1,3,8),false,(486829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[194, 28, 224, 8, 10, 235, 232],⟨areaIndex (1,5,8),true,(303891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[195, 29, 225, 9, 193, 190],⟨areaIndex (3,8,9),false,(55217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[159, 217, 35, 10, 231, 221],⟨areaIndex (3,4,8),true,(95311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[10, 214, 224, 228, 158, 8],⟨areaIndex (4,5,7),false,(228381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[192, 212, 24, 220, 232, 16],⟨areaIndex (2,5,7),true,(25391/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[193, 19, 34, 220, 162, 232],⟨areaIndex (2,3,8),false,(96739/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(96739/200000)⟩, ⟨areaIndex (2,5,7),true,(25391/200000)⟩, ⟨areaIndex (4,5,7),false,(228381/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(95311/1000000)⟩, ⟨areaIndex (3,8,9),false,(55217/125000)⟩, ⟨areaIndex (1,5,8),true,(303891/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(486829/1000000)⟩, ⟨areaIndex (0,5,8),true,(11679/62500)⟩, ⟨areaIndex (4,5,7),true,(61287/500000)⟩,
   ⟨areaIndex (5,8,9),false,(122689/250000)⟩, ⟨areaIndex (2,5,8),false,(549471/1000000)⟩, ⟨areaIndex (4,5,8),false,(13067/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[9, 23, 214, 215, 33, 45, 253],⟨areaIndex (0,2,7),true,(14517/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[10, 24, 215, 216, 17, 43, 244],⟨areaIndex (1,2,7),true,(78333/500000)⟩⟩,
   .regular ⟨.polynomial 0,[221, 25],⟨areaIndex (3,5,9),true,(17383/25000)⟩⟩, .regular ⟨.polynomial 50,[2, 254, 30],⟨areaIndex (0,2,3),true,(55381/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 252, 231],⟨areaIndex (0,2,8),true,(33117/100000)⟩⟩, .regular ⟨.polynomial 53,[255, 29, 8],⟨areaIndex (0,3,4),true,(36117/100000)⟩⟩,
   .regular ⟨.polynomial 31,[256, 13, 227],⟨areaIndex (0,3,5),true,(5826/15625)⟩⟩, .regular ⟨.polynomial 32,[5, 243, 234],⟨areaIndex (1,2,8),true,(171333/500000)⟩⟩,
   .regular ⟨.polynomial 33,[214, 247, 11],⟨areaIndex (1,4,8),false,(259997/500000)⟩⟩, .regular ⟨.polynomial 34,[240, 24, 225],⟨areaIndex (2,4,9),true,(37573/125000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 237, 225],⟨areaIndex (2,5,8),true,(62591/200000)⟩⟩, .regular ⟨.polynomial 55,[14, 230, 228],⟨areaIndex (3,4,7),true,(281311/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(281311/1000000)⟩, ⟨areaIndex (2,5,8),true,(62591/200000)⟩, ⟨areaIndex (2,4,9),true,(37573/125000)⟩,
   ⟨areaIndex (1,4,8),false,(259997/500000)⟩, ⟨areaIndex (1,2,8),true,(171333/500000)⟩, ⟨areaIndex (0,3,5),true,(5826/15625)⟩,
   ⟨areaIndex (0,3,4),true,(36117/100000)⟩, ⟨areaIndex (0,2,8),true,(33117/100000)⟩, ⟨areaIndex (0,2,3),true,(55381/125000)⟩,
   ⟨areaIndex (3,5,9),true,(17383/25000)⟩, ⟨areaIndex (1,2,7),true,(78333/500000)⟩, ⟨areaIndex (0,2,7),true,(14517/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[20, 228, 226],⟨areaIndex (4,5,9),true,(154287/500000)⟩⟩, .regular ⟨.polynomial 37,[30, 16, 252, 248, 219],⟨areaIndex (2,3,8),true,(47109/200000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 11, 255, 247, 177],⟨areaIndex (1,3,9),true,(26011/125000)⟩⟩, .regular ⟨.polynomial 8,[254, 12, 0, 236, 220],⟨areaIndex (3,8,9),true,(26933/125000)⟩⟩,
   .regular ⟨.polynomial 39,[272, 250, 9, 32, 221],⟨areaIndex (0,2,5),true,(66221/500000)⟩⟩, .regular ⟨.polynomial 51,[33, 14, 258, 35, 180],⟨areaIndex (1,5,9),true,(123199/500000)⟩⟩,
   .regular ⟨.polynomial 40,[47, 232, 46, 234, 20],⟨areaIndex (1,7,9),true,(11771/62500)⟩⟩, .regular ⟨.polynomial 54,[233, 13, 235, 12, 6, 270, 228],⟨areaIndex (4,5,7),true,(123183/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[255, 256, 23, 18, 250, 260, 20],⟨areaIndex (1,4,7),true,(217949/1000000)⟩⟩, .regular ⟨.polynomial 18,[242, 2, 41, 261, 18, 257, 25],⟨areaIndex (1,5,7),true,(245297/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[264, 249, 25, 20, 261, 253, 13],⟨areaIndex (2,3,7),true,(25649/125000)⟩⟩, .regular ⟨.polynomial 42,[245, 35, 237, 9, 20, 250, 33],⟨areaIndex (3,7,9),true,(237653/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(237653/1000000)⟩, ⟨areaIndex (2,3,7),true,(25649/125000)⟩, ⟨areaIndex (1,5,7),true,(245297/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(217949/1000000)⟩, ⟨areaIndex (4,5,7),true,(123183/1000000)⟩, ⟨areaIndex (1,7,9),true,(11771/62500)⟩,
   ⟨areaIndex (1,5,9),true,(123199/500000)⟩, ⟨areaIndex (0,2,5),true,(66221/500000)⟩, ⟨areaIndex (3,8,9),true,(26933/125000)⟩,
   ⟨areaIndex (1,3,9),true,(26011/125000)⟩, ⟨areaIndex (2,3,8),true,(47109/200000)⟩, ⟨areaIndex (4,5,9),true,(154287/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[43, 245, 254, 265, 16, 249, 187],⟨areaIndex (1,4,8),true,(66767/250000)⟩⟩, .regular ⟨.polynomial 52,[21, 243, 18, 255, 8, 28, 188],⟨areaIndex (0,4,8),true,(174041/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 253, 44, 245, 259, 241, 189],⟨areaIndex (7,8,9),true,(191/2000)⟩⟩, .regular ⟨.polynomial 25,[7, 243, 241],⟨areaIndex (4,5,9),true,(309183/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[243, 242, 1],⟨areaIndex (5,8,9),true,(563/2000)⟩⟩, .support 48 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [21, 42] ⟨areaIndex (1,2,4),true,(45239/250000)⟩,
   .support 26 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [20, 222] ⟨areaIndex (2,5,9),true,(143079/1000000)⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 37] ⟨areaIndex (1,2,3),true,(44899/250000)⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(44899/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[239, 21, 12, 273, 276, 266, 23],⟨areaIndex (2,7,9),true,(57293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[240, 37, 9, 273, 2, 269],⟨areaIndex (2,3,8),true,(4713/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[241, 38, 10, 274, 5, 235],⟨areaIndex (2,4,8),false,(482627/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(482627/1000000)⟩, ⟨areaIndex (2,3,8),true,(4713/20000)⟩, ⟨areaIndex (2,7,9),true,(57293/500000)⟩,
   ⟨areaIndex (1,2,5),true,(44899/250000)⟩, ⟨areaIndex (1,2,3),true,(44899/250000)⟩, ⟨areaIndex (2,5,9),true,(143079/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(45239/250000)⟩, ⟨areaIndex (5,8,9),true,(563/2000)⟩, ⟨areaIndex (4,5,9),true,(309183/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(191/2000)⟩, ⟨areaIndex (0,4,8),true,(174041/1000000)⟩, ⟨areaIndex (1,4,8),true,(66767/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[242, 39, 11, 275, 279, 269, 26],⟨areaIndex (2,8,9),true,(493/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[242, 258, 42, 276, 4, 200],⟨areaIndex (2,5,8),false,(549379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[243, 259, 43, 277, 20, 232],⟨areaIndex (5,8,9),false,(245267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[239, 42, 269, 4, 22, 32, 288],⟨areaIndex (0,5,8),true,(18781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[240, 43, 270, 5, 8, 246],⟨areaIndex (1,3,8),false,(12167/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[241, 44, 271, 6, 8, 282, 279],⟨areaIndex (1,5,8),true,(152001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[242, 45, 272, 7, 240, 237],⟨areaIndex (3,8,9),false,(441727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[206, 264, 32, 8, 278, 268],⟨areaIndex (3,4,8),true,(47661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[8, 261, 271, 275, 205, 55],⟨areaIndex (4,5,7),false,(114179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[239, 259, 21, 267, 279, 14],⟨areaIndex (2,5,7),true,(63479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[240, 17, 30, 267, 209, 279],⟨areaIndex (2,3,8),false,(241831/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[8, 20, 261, 262, 30, 42, 300],⟨areaIndex (0,2,7),true,(145833/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(145833/1000000)⟩, ⟨areaIndex (2,3,8),false,(241831/500000)⟩, ⟨areaIndex (2,5,7),true,(63479/500000)⟩,
   ⟨areaIndex (4,5,7),false,(114179/500000)⟩, ⟨areaIndex (3,4,8),true,(47661/500000)⟩, ⟨areaIndex (3,8,9),false,(441727/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(152001/500000)⟩, ⟨areaIndex (1,3,8),false,(12167/25000)⟩, ⟨areaIndex (0,5,8),true,(18781/100000)⟩,
   ⟨areaIndex (5,8,9),false,(245267/500000)⟩, ⟨areaIndex (2,5,8),false,(549379/1000000)⟩, ⟨areaIndex (2,8,9),true,(493/3125)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[9, 21, 262, 263, 15, 40, 291],⟨areaIndex (1,2,7),true,(157193/1000000)⟩⟩, .regular ⟨.polynomial 0,[268, 22],⟨areaIndex (3,5,9),true,(13907/20000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 301, 27],⟨areaIndex (0,2,3),true,(17761/40000)⟩⟩, .regular ⟨.polynomial 30,[3, 299, 278],⟨areaIndex (0,2,8),true,(331833/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[302, 26, 8],⟨areaIndex (0,3,4),true,(362363/1000000)⟩⟩, .regular ⟨.polynomial 31,[303, 13, 274],⟨areaIndex (0,3,5),true,(37381/100000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 290, 281],⟨areaIndex (1,2,8),true,(343193/1000000)⟩⟩, .regular ⟨.polynomial 33,[261, 294, 11],⟨areaIndex (1,4,8),false,(519983/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[287, 22, 272],⟨areaIndex (2,4,9),true,(150293/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 284, 272],⟨areaIndex (2,5,8),true,(156479/500000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 277, 275],⟨areaIndex (3,4,7),true,(140661/500000)⟩⟩, .regular ⟨.polynomial 37,[27, 15, 298, 294, 265],⟨areaIndex (2,3,8),true,(58913/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(58913/250000)⟩, ⟨areaIndex (3,4,7),true,(140661/500000)⟩, ⟨areaIndex (2,5,8),true,(156479/500000)⟩,
   ⟨areaIndex (2,4,9),true,(150293/500000)⟩, ⟨areaIndex (1,4,8),false,(519983/1000000)⟩, ⟨areaIndex (1,2,8),true,(343193/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37381/100000)⟩, ⟨areaIndex (0,3,4),true,(362363/1000000)⟩, ⟨areaIndex (0,2,8),true,(331833/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(17761/40000)⟩, ⟨areaIndex (3,5,9),true,(13907/20000)⟩, ⟨areaIndex (1,2,7),true,(157193/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[28, 10, 301, 293, 223],⟨areaIndex (1,3,9),true,(104423/500000)⟩⟩, .regular ⟨.polynomial 8,[300, 11, 0, 282, 266],⟨areaIndex (3,8,9),true,(26943/125000)⟩⟩,
   .regular ⟨.polynomial 39,[318, 296, 8, 29, 267],⟨areaIndex (0,2,5),true,(132983/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 13, 304, 32, 226],⟨areaIndex (1,5,9),true,(49433/200000)⟩⟩,
   .regular ⟨.polynomial 40,[43, 278, 42, 280, 19],⟨areaIndex (1,7,9),true,(188659/1000000)⟩⟩, .regular ⟨.polynomial 54,[279, 12, 281, 11, 37, 316, 274],⟨areaIndex (4,5,7),true,(30877/250000)⟩⟩,
   .regular ⟨.polynomial 15,[301, 302, 22, 17, 296, 306, 19],⟨areaIndex (1,4,7),true,(218071/1000000)⟩⟩, .regular ⟨.polynomial 18,[288, 2, 38, 307, 17, 303, 24],⟨areaIndex (1,5,7),true,(245383/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[310, 295, 24, 19, 307, 299, 12],⟨areaIndex (2,3,7),true,(12831/62500)⟩⟩, .regular ⟨.polynomial 42,[291, 32, 283, 9, 19, 296, 31],⟨areaIndex (3,7,9),true,(237719/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[40, 291, 300, 311, 15, 295, 233],⟨areaIndex (1,4,8),true,(267223/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 289, 17, 301, 8, 27, 234],⟨areaIndex (0,4,8),true,(174491/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(174491/1000000)⟩, ⟨areaIndex (1,4,8),true,(267223/1000000)⟩, ⟨areaIndex (3,7,9),true,(237719/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(12831/62500)⟩, ⟨areaIndex (1,5,7),true,(245383/1000000)⟩, ⟨areaIndex (1,4,7),true,(218071/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30877/250000)⟩, ⟨areaIndex (1,7,9),true,(188659/1000000)⟩, ⟨areaIndex (1,5,9),true,(49433/200000)⟩,
   ⟨areaIndex (0,2,5),true,(132983/1000000)⟩, ⟨areaIndex (3,8,9),true,(26943/125000)⟩, ⟨areaIndex (1,3,9),true,(104423/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[22, 299, 41, 291, 305, 287, 235],⟨areaIndex (7,8,9),true,(5969/62500)⟩⟩, .regular ⟨.polynomial 25,[7, 289, 287],⟨areaIndex (4,5,9),true,(77377/250000)⟩⟩,
   .regular ⟨.polynomial 47,[289, 288, 1],⟨areaIndex (5,8,9),true,(8797/31250)⟩⟩, .support 48 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [20, 39] ⟨areaIndex (1,2,4),true,(90641/500000)⟩,
   .support 26 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [19, 268] ⟨areaIndex (2,5,9),true,(3577/25000)⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [22, 36] ⟨areaIndex (1,2,3),true,(179923/1000000)⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(179923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[285, 20, 12, 319, 322, 312, 22],⟨areaIndex (2,7,9),true,(114587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[286, 36, 9, 319, 2, 315],⟨areaIndex (2,3,8),true,(235687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[287, 37, 10, 320, 5, 281],⟨areaIndex (2,4,8),false,(24129/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[288, 38, 11, 321, 325, 315, 25],⟨areaIndex (2,8,9),true,(157761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[288, 304, 41, 322, 19, 277],⟨areaIndex (5,8,9),false,(245231/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(245231/500000)⟩, ⟨areaIndex (2,8,9),true,(157761/1000000)⟩, ⟨areaIndex (2,4,8),false,(24129/50000)⟩,
   ⟨areaIndex (2,3,8),true,(235687/1000000)⟩, ⟨areaIndex (2,7,9),true,(114587/1000000)⟩, ⟨areaIndex (1,2,5),true,(179923/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(179923/1000000)⟩, ⟨areaIndex (2,5,9),true,(3577/25000)⟩, ⟨areaIndex (1,2,4),true,(90641/500000)⟩,
   ⟨areaIndex (5,8,9),true,(8797/31250)⟩, ⟨areaIndex (4,5,9),true,(77377/250000)⟩, ⟨areaIndex (7,8,9),true,(5969/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[284, 40, 314, 3, 21, 30, 333],⟨areaIndex (0,5,8),true,(11761/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[285, 41, 315, 4, 7, 291],⟨areaIndex (1,3,8),false,(48663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[286, 42, 316, 5, 7, 327, 324],⟨areaIndex (1,5,8),true,(304039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[287, 43, 317, 6, 285, 282],⟨areaIndex (3,8,9),false,(441723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[251, 309, 30, 7, 323, 313],⟨areaIndex (3,4,8),true,(47663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 306, 316, 320, 250, 100],⟨areaIndex (4,5,7),false,(228351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[284, 304, 20, 312, 324, 13],⟨areaIndex (2,5,7),true,(126959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[285, 16, 29, 312, 254, 324],⟨areaIndex (2,3,8),false,(483657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[8, 19, 306, 307, 29, 40, 345],⟨areaIndex (0,2,7),true,(18259/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[9, 20, 307, 308, 14, 38, 336],⟨areaIndex (1,2,7),true,(78683/500000)⟩⟩,
   .regular ⟨.polynomial 0,[313, 21],⟨areaIndex (3,5,9),true,(347677/500000)⟩⟩, .regular ⟨.polynomial 50,[2, 346, 26],⟨areaIndex (0,2,3),true,(27773/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(27773/62500)⟩, ⟨areaIndex (3,5,9),true,(347677/500000)⟩, ⟨areaIndex (1,2,7),true,(78683/500000)⟩,
   ⟨areaIndex (0,2,7),true,(18259/125000)⟩, ⟨areaIndex (2,3,8),false,(483657/1000000)⟩, ⟨areaIndex (2,5,7),true,(126959/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(228351/1000000)⟩, ⟨areaIndex (3,4,8),true,(47663/500000)⟩, ⟨areaIndex (3,8,9),false,(441723/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(304039/1000000)⟩, ⟨areaIndex (1,3,8),false,(48663/100000)⟩, ⟨areaIndex (0,5,8),true,(11761/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[3, 344, 323],⟨areaIndex (0,2,8),true,(41509/125000)⟩⟩, .regular ⟨.polynomial 53,[347, 25, 8],⟨areaIndex (0,3,4),true,(362817/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[348, 13, 319],⟨areaIndex (0,3,5),true,(11693/31250)⟩⟩, .regular ⟨.polynomial 32,[5, 335, 326],⟨areaIndex (1,2,8),true,(171683/500000)⟩⟩,
   .regular ⟨.polynomial 33,[306, 339, 11],⟨areaIndex (1,4,8),false,(519979/1000000)⟩⟩, .regular ⟨.polynomial 34,[332, 21, 317],⟨areaIndex (2,4,9),true,(300587/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 329, 317],⟨areaIndex (2,5,8),true,(312959/1000000)⟩⟩, .regular ⟨.polynomial 7,[25, 8, 344, 336, 266],⟨areaIndex (1,3,9),true,(104549/500000)⟩⟩,
   .regular ⟨.polynomial 8,[343, 9, 0, 325, 309],⟨areaIndex (3,8,9),true,(13473/62500)⟩⟩, .regular ⟨.polynomial 39,[361, 339, 6, 26, 310],⟨areaIndex (0,2,5),true,(133173/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 11, 347, 29, 269],⟨areaIndex (1,5,9),true,(247417/1000000)⟩⟩, .regular ⟨.polynomial 40,[40, 321, 39, 323, 17],⟨areaIndex (1,7,9),true,(188749/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(188749/1000000)⟩, ⟨areaIndex (1,5,9),true,(247417/1000000)⟩, ⟨areaIndex (0,2,5),true,(133173/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(13473/62500)⟩, ⟨areaIndex (1,3,9),true,(104549/500000)⟩, ⟨areaIndex (2,5,8),true,(312959/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(300587/1000000)⟩, ⟨areaIndex (1,4,8),false,(519979/1000000)⟩, ⟨areaIndex (1,2,8),true,(171683/500000)⟩,
   ⟨areaIndex (0,3,5),true,(11693/31250)⟩, ⟨areaIndex (0,3,4),true,(362817/1000000)⟩, ⟨areaIndex (0,2,8),true,(41509/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 54,[322, 10, 324, 9, 34, 359, 317],⟨areaIndex (4,5,7),true,(123643/1000000)⟩⟩, .regular ⟨.polynomial 15,[344, 345, 20, 15, 339, 349, 17],⟨areaIndex (1,4,7),true,(218109/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[331, 2, 35, 350, 15, 346, 22],⟨areaIndex (1,5,7),true,(49081/200000)⟩⟩, .regular ⟨.polynomial 41,[353, 338, 22, 17, 350, 342, 10],⟨areaIndex (2,3,7),true,(205331/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 333, 342, 353, 12, 337, 275],⟨areaIndex (1,4,8),true,(133637/500000)⟩⟩, .regular ⟨.polynomial 52,[17, 331, 14, 343, 7, 24, 276],⟨areaIndex (0,4,8),true,(174659/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 341, 37, 333, 347, 329, 277],⟨areaIndex (7,8,9),true,(19101/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 331, 329],⟨areaIndex (4,5,9),true,(309643/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[331, 330, 1],⟨areaIndex (5,8,9),true,(56301/200000)⟩⟩, .support 48 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [17, 35] ⟨areaIndex (1,2,4),true,(181389/1000000)⟩,
   .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 32] ⟨areaIndex (1,2,3),true,(18003/100000)⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(18003/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(18003/100000)⟩, ⟨areaIndex (1,2,3),true,(18003/100000)⟩, ⟨areaIndex (1,2,4),true,(181389/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(56301/200000)⟩, ⟨areaIndex (4,5,9),true,(309643/1000000)⟩, ⟨areaIndex (7,8,9),true,(19101/200000)⟩,
   ⟨areaIndex (0,4,8),true,(174659/1000000)⟩, ⟨areaIndex (1,4,8),true,(133637/500000)⟩, ⟨areaIndex (2,3,7),true,(205331/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(49081/200000)⟩, ⟨areaIndex (1,4,7),true,(218109/1000000)⟩, ⟨areaIndex (4,5,7),true,(123643/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[326, 31, 7, 359, 1, 355],⟨areaIndex (2,3,8),true,(235699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[327, 32, 8, 360, 3, 321],⟨areaIndex (2,4,8),false,(120641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[327, 343, 35, 361, 15, 316],⟨areaIndex (5,8,9),false,(245219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[323, 34, 353, 2, 17, 24, 372],⟨areaIndex (0,5,8),true,(47079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[324, 35, 354, 3, 5, 330],⟨areaIndex (1,3,8),false,(486613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[325, 36, 355, 4, 5, 366, 363],⟨areaIndex (1,5,8),true,(304051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[326, 37, 356, 5, 324, 321],⟨areaIndex (3,8,9),false,(220861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[290, 348, 24, 6, 362, 352],⟨areaIndex (3,4,8),true,(95327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[6, 345, 355, 359, 289, 139],⟨areaIndex (4,5,7),false,(57087/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[323, 12, 24, 350, 292, 362],⟨areaIndex (2,3,8),false,(60457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[7, 15, 344, 345, 24, 33, 383],⟨areaIndex (0,2,7),true,(146157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[8, 16, 345, 346, 11, 31, 374],⟨areaIndex (1,2,7),true,(157423/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(157423/1000000)⟩, ⟨areaIndex (0,2,7),true,(146157/1000000)⟩, ⟨areaIndex (2,3,8),false,(60457/125000)⟩,
   ⟨areaIndex (4,5,7),false,(57087/250000)⟩, ⟨areaIndex (3,4,8),true,(95327/1000000)⟩, ⟨areaIndex (3,8,9),false,(220861/500000)⟩,
   ⟨areaIndex (1,5,8),true,(304051/1000000)⟩, ⟨areaIndex (1,3,8),false,(486613/1000000)⟩, ⟨areaIndex (0,5,8),true,(47079/250000)⟩,
   ⟨areaIndex (5,8,9),false,(245219/500000)⟩, ⟨areaIndex (2,4,8),false,(120641/250000)⟩, ⟨areaIndex (2,3,8),true,(235699/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 0,[351, 17],⟨areaIndex (3,5,9),true,(139071/200000)⟩⟩, .regular ⟨.polynomial 50,[2, 384, 21],⟨areaIndex (0,2,3),true,(55561/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 382, 361],⟨areaIndex (0,2,8),true,(332157/1000000)⟩⟩, .regular ⟨.polynomial 53,[385, 21, 7],⟨areaIndex (0,3,4),true,(181493/500000)⟩⟩,
   .regular ⟨.polynomial 31,[386, 12, 357],⟨areaIndex (0,3,5),true,(93579/250000)⟩⟩, .regular ⟨.polynomial 32,[5, 373, 364],⟨areaIndex (1,2,8),true,(343423/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[344, 377, 10],⟨areaIndex (1,4,8),false,(259989/500000)⟩⟩, .regular ⟨.polynomial 39,[395, 373, 2, 19, 344],⟨areaIndex (0,2,5),true,(133239/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 7, 381, 63, 303],⟨areaIndex (1,5,9),true,(247499/1000000)⟩⟩, .regular ⟨.polynomial 40,[31, 355, 30, 357, 12],⟨areaIndex (1,7,9),true,(23597/125000)⟩⟩,
   .regular ⟨.polynomial 54,[356, 6, 358, 5, 26, 393, 351],⟨areaIndex (4,5,7),true,(7731/62500)⟩⟩, .regular ⟨.polynomial 15,[378, 379, 15, 11, 373, 383, 13],⟨areaIndex (1,4,7),true,(218121/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(218121/1000000)⟩, ⟨areaIndex (4,5,7),true,(7731/62500)⟩, ⟨areaIndex (1,7,9),true,(23597/125000)⟩,
   ⟨areaIndex (1,5,9),true,(247499/1000000)⟩, ⟨areaIndex (0,2,5),true,(133239/1000000)⟩, ⟨areaIndex (1,4,8),false,(259989/500000)⟩,
   ⟨areaIndex (1,2,8),true,(343423/1000000)⟩, ⟨areaIndex (0,3,5),true,(93579/250000)⟩, ⟨areaIndex (0,3,4),true,(181493/500000)⟩,
   ⟨areaIndex (0,2,8),true,(332157/1000000)⟩, ⟨areaIndex (0,2,3),true,(55561/125000)⟩, ⟨areaIndex (3,5,9),true,(139071/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 18,[365, 2, 27, 384, 11, 380, 17],⟨areaIndex (1,5,7),true,(61353/250000)⟩⟩, .regular ⟨.polynomial 41,[387, 372, 17, 13, 384, 376, 6],⟨areaIndex (2,3,7),true,(102671/500000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 367, 376, 387, 8, 371, 309],⟨areaIndex (1,4,8),true,(267291/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 365, 10, 377, 7, 19, 310],⟨areaIndex (0,4,8),true,(174721/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[398, 0, 20],⟨areaIndex (0,3,4),true,(45381/125000)⟩⟩, .regular ⟨.polynomial 25,[6, 365, 363],⟨areaIndex (4,5,9),true,(4839/15625)⟩⟩,
   .support 48 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [12, 28] ⟨areaIndex (1,2,4),true,(7257/40000)⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 26] ⟨areaIndex (1,2,3),true,(90033/500000)⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(90033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[359, 25, 6, 392, 1, 388],⟨areaIndex (2,3,8),true,(235703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[360, 26, 7, 393, 3, 354],⟨areaIndex (2,4,8),false,(482559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[360, 376, 29, 394, 14, 349],⟨areaIndex (5,8,9),false,(490431/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(490431/1000000)⟩, ⟨areaIndex (2,4,8),false,(482559/1000000)⟩, ⟨areaIndex (2,3,8),true,(235703/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(90033/500000)⟩, ⟨areaIndex (1,2,3),true,(90033/500000)⟩, ⟨areaIndex (1,2,4),true,(7257/40000)⟩,
   ⟨areaIndex (4,5,9),true,(4839/15625)⟩, ⟨areaIndex (0,3,4),true,(45381/125000)⟩, ⟨areaIndex (0,4,8),true,(174721/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(267291/1000000)⟩, ⟨areaIndex (2,3,7),true,(102671/500000)⟩, ⟨areaIndex (1,5,7),true,(61353/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[356, 28, 386, 2, 16, 19, 405],⟨areaIndex (0,5,8),true,(11773/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[357, 29, 387, 3, 5, 363],⟨areaIndex (1,3,8),false,(30413/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[358, 30, 388, 4, 5, 399, 396],⟨areaIndex (1,5,8),true,(60811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[4, 376, 386, 390, 320, 170],⟨areaIndex (4,5,7),false,(228347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[4, 45, 374, 375, 20, 25, 413],⟨areaIndex (0,2,7),true,(146187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[5, 46, 375, 376, 8, 23, 404],⟨areaIndex (1,2,7),true,(78721/500000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 413, 16],⟨areaIndex (0,2,3),true,(444529/1000000)⟩⟩, .regular ⟨.polynomial 31,[413, 6, 384],⟨areaIndex (0,3,5),true,(11699/31250)⟩⟩,
   .regular ⟨.polynomial 32,[2, 400, 391],⟨areaIndex (1,2,8),true,(171721/500000)⟩⟩, .regular ⟨.polynomial 39,[421, 399, 1, 12, 370],⟨areaIndex (0,2,5),true,(66631/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 33, 407, 89, 329],⟨areaIndex (1,5,9),true,(247527/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 381, 22, 383, 7],⟨areaIndex (1,7,9),true,(37757/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(37757/200000)⟩, ⟨areaIndex (1,5,9),true,(247527/1000000)⟩, ⟨areaIndex (0,2,5),true,(66631/500000)⟩,
   ⟨areaIndex (1,2,8),true,(171721/500000)⟩, ⟨areaIndex (0,3,5),true,(11699/31250)⟩, ⟨areaIndex (0,2,3),true,(444529/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(78721/500000)⟩, ⟨areaIndex (0,2,7),true,(146187/1000000)⟩, ⟨areaIndex (4,5,7),false,(228347/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(60811/200000)⟩, ⟨areaIndex (1,3,8),false,(30413/62500)⟩, ⟨areaIndex (0,5,8),true,(11773/62500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[382, 19, 384, 4, 18, 419, 377],⟨areaIndex (4,5,7),true,(24743/200000)⟩⟩, .regular ⟨.polynomial 15,[404, 405, 41, 7, 399, 409, 39],⟨areaIndex (1,4,7),true,(349/1600)⟩⟩,
   .regular ⟨.polynomial 18,[391, 2, 53, 410, 37, 406, 43],⟨areaIndex (1,5,7),true,(122707/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 392, 401, 412, 6, 396, 334],⟨areaIndex (1,4,8),true,(267297/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 390, 8, 402, 6, 44, 335],⟨areaIndex (0,4,8),true,(21843/125000)⟩⟩, .regular ⟨.polynomial 25,[4, 389, 387],⟨areaIndex (4,5,9),true,(61943/200000)⟩⟩,
   .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 16] ⟨areaIndex (1,2,3),true,(180077/1000000)⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(180077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[382, 48, 4, 415, 1, 411],⟨areaIndex (2,3,8),true,(47141/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[382, 398, 18, 416, 1, 340],⟨areaIndex (2,5,8),false,(274667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[383, 399, 19, 417, 11, 372],⟨areaIndex (5,8,9),false,(122607/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[379, 51, 409, 2, 13, 15, 428],⟨areaIndex (0,5,8),true,(47097/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47097/250000)⟩, ⟨areaIndex (5,8,9),false,(122607/250000)⟩, ⟨areaIndex (2,5,8),false,(274667/500000)⟩,
   ⟨areaIndex (2,3,8),true,(47141/200000)⟩, ⟨areaIndex (1,2,5),true,(180077/1000000)⟩, ⟨areaIndex (1,2,3),true,(180077/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(61943/200000)⟩, ⟨areaIndex (0,4,8),true,(21843/125000)⟩, ⟨areaIndex (1,4,8),true,(267297/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(122707/500000)⟩, ⟨areaIndex (1,4,7),true,(349/1600)⟩, ⟨areaIndex (4,5,7),true,(24743/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[380, 52, 410, 3, 5, 386],⟨areaIndex (1,3,8),false,(486607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[381, 53, 411, 4, 5, 422, 419],⟨areaIndex (1,5,8),true,(304057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[345, 403, 79, 5, 417, 407],⟨areaIndex (3,4,8),true,(2979/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[4, 68, 397, 398, 7, 18, 426],⟨areaIndex (1,2,7),true,(19681/125000)⟩⟩,
   .regular ⟨.polynomial 53,[434, 11, 1],⟨areaIndex (0,3,4),true,(5673/15625)⟩⟩, .regular ⟨.polynomial 31,[435, 5, 406],⟨areaIndex (0,3,5),true,(93597/250000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 422, 413],⟨areaIndex (1,2,8),true,(42931/125000)⟩⟩, .regular ⟨.polynomial 7,[12, 54, 428, 420, 350],⟨areaIndex (1,3,9),true,(3269/15625)⟩⟩,
   .regular ⟨.polynomial 8,[427, 55, 0, 409, 393],⟨areaIndex (3,8,9),true,(10779/50000)⟩⟩, .regular ⟨.polynomial 39,[445, 423, 3, 13, 394],⟨areaIndex (0,2,5),true,(13327/100000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 57, 431, 113, 353],⟨areaIndex (1,5,9),true,(49507/200000)⟩⟩, .regular ⟨.polynomial 40,[21, 405, 20, 407, 31],⟨areaIndex (1,7,9),true,(188787/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(188787/1000000)⟩, ⟨areaIndex (1,5,9),true,(49507/200000)⟩, ⟨areaIndex (0,2,5),true,(13327/100000)⟩,
   ⟨areaIndex (3,8,9),true,(10779/50000)⟩, ⟨areaIndex (1,3,9),true,(3269/15625)⟩, ⟨areaIndex (1,2,8),true,(42931/125000)⟩,
   ⟨areaIndex (0,3,5),true,(93597/250000)⟩, ⟨areaIndex (0,3,4),true,(5673/15625)⟩, ⟨areaIndex (1,2,7),true,(19681/125000)⟩,
   ⟨areaIndex (3,4,8),true,(2979/31250)⟩, ⟨areaIndex (1,5,8),true,(304057/1000000)⟩, ⟨areaIndex (1,3,8),false,(486607/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 54,[406, 7, 408, 6, 18, 443, 401],⟨areaIndex (4,5,7),true,(123723/1000000)⟩⟩, .regular ⟨.polynomial 42,[415, 110, 407, 16, 60, 420, 15],⟨areaIndex (3,7,9),true,(237749/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[449, 408, 443, 114, 4, 410, 355],⟨areaIndex (0,7,9),true,(145299/1000000)⟩⟩, .regular ⟨.polynomial 58,[446, 0, 1],⟨areaIndex (0,3,9),true,(29753/62500)⟩⟩,
   .regular ⟨.polynomial 59,[432, 4, 81],⟨areaIndex (1,8,9),true,(94323/250000)⟩⟩, .regular ⟨.polynomial 25,[4, 413, 411],⟨areaIndex (4,5,9),true,(309723/1000000)⟩⟩,
   .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 17] ⟨areaIndex (1,2,3),true,(180081/1000000)⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(180081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[405, 421, 18, 439, 9, 394],⟨areaIndex (5,8,9),false,(490427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[0, 86, 415, 416, 1, 14, 444],⟨areaIndex (1,2,7),true,(3149/20000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3149/20000)⟩, ⟨areaIndex (5,8,9),false,(490427/1000000)⟩, ⟨areaIndex (1,2,5),true,(180081/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(180081/1000000)⟩, ⟨areaIndex (4,5,9),true,(309723/1000000)⟩, ⟨areaIndex (1,8,9),true,(94323/250000)⟩,
   ⟨areaIndex (0,3,9),true,(29753/62500)⟩, ⟨areaIndex (0,7,9),true,(145299/1000000)⟩, ⟨areaIndex (3,7,9),true,(237749/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(123723/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93597/250000)⟩,
   ⟨areaIndex (0,3,9),true,(29753/62500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(145299/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(3149/20000)⟩, ⟨areaIndex (1,2,8),true,(42931/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(94323/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(300587/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(157761/1000000)⟩, ⟨areaIndex (3,4,8),true,(2979/31250)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(139071/200000)⟩, ⟨areaIndex (3,7,9),true,(237749/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(10779/50000)⟩, ⟨areaIndex (4,5,9),true,(309723/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmmStage0
