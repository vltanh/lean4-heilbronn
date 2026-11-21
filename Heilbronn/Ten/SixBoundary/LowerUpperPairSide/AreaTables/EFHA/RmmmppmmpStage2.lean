module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(28191/100000)), ((21139/200000),(332739/1000000)), ((221999/500000),(881577/1000000)), ((85267/200000),(907/1000)), ((417/2500),(264259/500000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((469713/1000000),(907/1000)), ((430037/1000000),(863317/1000000)), ((44269/200000),(328839/500000)), ((370757/1000000),(667817/1000000)), ((71/100),(1)), ((119863/1000000),(294743/500000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(138232123/250000000)⟩, ⟨areaIndex (3,7,9),false,(417408518319/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(1707031371/2500000000)⟩,
   ⟨areaIndex (3,4,8),false,(2596062913/5000000000)⟩, ⟨areaIndex (2,7,9),false,(476923701589/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(204433151257/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(594235343083/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(218824873137/500000000000)⟩, ⟨areaIndex (2,3,5),false,(479354093/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(403710293/500000000)⟩, ⟨areaIndex (1,5,9),false,(95661072277/100000000000)⟩, ⟨areaIndex (1,4,9),false,(177396154277/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(264259/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(34730151993/40000000000)⟩, ⟨areaIndex (1,2,9),false,(114342894163/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(518135919/625000000)⟩, ⟨areaIndex (0,2,9),false,(69132740919/125000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(839258289083/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(83297496693/100000000000)⟩, ⟨areaIndex (0,1,5),false,(292855905243/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(10936444731/50000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(31085219723/200000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(118093034047/500000000000)⟩, ⟨areaIndex (0,2,4),true,(18292655591/50000000000)⟩, ⟨areaIndex (0,2,3),true,(15995997191/62500000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(22603845723/200000000000)⟩,
   ⟨areaIndex (0,1,3),true,(3806388951/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (138232123/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (417408518319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (1707031371/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (2596062913/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (476923701589/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (204433151257/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (594235343083/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (218824873137/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479354093/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (403710293/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95661072277/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (177396154277/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (264259/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (34730151993/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (114342894163/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (518135919/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (69132740919/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (839258289083/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (83297496693/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (292855905243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (10936444731/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (31085219723/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (118093034047/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (18292655591/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15995997191/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (22603845723/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3806388951/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 8 0 1 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (3,5,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,4,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,5,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 8 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 3 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 1 2 3 4

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 8 0 1 3 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 0 2 3 4

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,3,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 0 7 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,3,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,4,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,4,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .six 4 7 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,4,5)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,5,7) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,3,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 0 8 2 3 5 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 4 8 2 3 5 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,3,4,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,5,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,4,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,5,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,3,4,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,5,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 37],⟨areaIndex (1,7,8),false,(67101/250000)⟩⟩, .regular ⟨.polynomial 1,[25, 63, 43],⟨areaIndex (0,4,7),false,(321509/500000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 61, 64, 62, 0],⟨areaIndex (0,3,8),true,(3557/31250)⟩⟩, .regular ⟨.polynomial 3,[60, 56, 59, 58, 14],⟨areaIndex (1,2,3),true,(102019/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[76, 45, 1, 59, 28],⟨areaIndex (1,3,8),true,(73263/500000)⟩⟩, .regular ⟨.polynomial 5,[73, 45, 69, 54, 14],⟨areaIndex (0,3,9),true,(168373/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 43, 3, 48, 9],⟨areaIndex (0,3,7),true,(28939/200000)⟩⟩, .regular ⟨.polynomial 7,[62, 44, 2, 49, 10],⟨areaIndex (1,3,7),true,(18819/125000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 49, 72, 59, 23],⟨areaIndex (0,4,8),true,(27663/250000)⟩⟩, .regular ⟨.polynomial 9,[75, 47, 72, 55, 17],⟨areaIndex (0,5,8),true,(27211/200000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 44, 65, 69, 81, 47, 34],⟨areaIndex (1,7,8),true,(26903/250000)⟩⟩, .regular ⟨.polynomial 11,[79, 43, 61, 70, 77, 48, 34],⟨areaIndex (2,7,8),true,(31333/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(31333/250000)⟩, ⟨areaIndex (1,7,8),true,(26903/250000)⟩, ⟨areaIndex (0,5,8),true,(27211/200000)⟩,
   ⟨areaIndex (0,4,8),true,(27663/250000)⟩, ⟨areaIndex (1,3,7),true,(18819/125000)⟩, ⟨areaIndex (0,3,7),true,(28939/200000)⟩,
   ⟨areaIndex (0,3,9),true,(168373/1000000)⟩, ⟨areaIndex (1,3,8),true,(73263/500000)⟩, ⟨areaIndex (1,2,3),true,(102019/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(3557/31250)⟩, ⟨areaIndex (0,4,7),false,(321509/500000)⟩, ⟨areaIndex (1,7,8),false,(67101/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 56, 60, 48, 62, 45, 21],⟨areaIndex (5,7,9),true,(122783/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 6, 52],⟨areaIndex (0,5,7),false,(321221/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 73, 48],⟨areaIndex (0,4,7),true,(74163/250000)⟩⟩, .regular ⟨.polynomial 15,[5, 74, 47],⟨areaIndex (0,5,7),true,(64411/200000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 52, 3],⟨areaIndex (3,5,9),true,(308783/1000000)⟩⟩, .regular ⟨.polynomial 17,[81],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[61],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 19 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [13, 1] ⟨areaIndex (1,3,9),true,(118009/1000000)⟩,
   .regular ⟨.polynomial 20,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[69],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[46, 64, 7, 15, 95, 18, 79],⟨areaIndex (1,2,7),true,(128691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[46, 62, 7, 16, 47, 84],⟨areaIndex (0,4,7),false,(589839/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(589839/1000000)⟩, ⟨areaIndex (1,2,7),true,(128691/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(118009/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,5,9),true,(308783/1000000)⟩, ⟨areaIndex (0,5,7),true,(64411/200000)⟩,
   ⟨areaIndex (0,4,7),true,(74163/250000)⟩, ⟨areaIndex (0,5,7),false,(321221/500000)⟩, ⟨areaIndex (5,7,9),true,(122783/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[47, 63, 8, 17, 92, 74],⟨areaIndex (2,3,7),true,(141137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[48, 64, 9, 18, 91, 4],⟨areaIndex (2,5,7),false,(318547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[2, 60, 85, 17, 90, 19],⟨areaIndex (0,3,8),true,(136567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 61, 86, 18, 100, 84, 4],⟨areaIndex (1,2,8),true,(64511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[4, 62, 87, 19, 100, 83, 20],⟨areaIndex (1,3,8),true,(118253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[15, 61, 88, 19, 97, 79, 4],⟨areaIndex (2,3,8),true,(237787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[50, 61, 88, 20, 15, 65, 63],⟨areaIndex (4,7,8),true,(57259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[46, 72, 82, 2, 85, 83],⟨areaIndex (1,5,8),true,(1823/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 70, 0, 3, 88, 81, 77],⟨areaIndex (2,8,9),true,(68713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 71, 79, 3, 106, 105, 103],⟨areaIndex (0,1,8),true,(3963/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 72, 80, 4, 13],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[14, 73, 81, 5, 14],⟨areaIndex (3,5,8),false,(576213/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(576213/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (0,1,8),true,(3963/40000)⟩,
   ⟨areaIndex (2,8,9),true,(68713/500000)⟩, ⟨areaIndex (1,5,8),true,(1823/15625)⟩, ⟨areaIndex (4,7,8),true,(57259/500000)⟩,
   ⟨areaIndex (2,3,8),true,(237787/1000000)⟩, ⟨areaIndex (1,3,8),true,(118253/500000)⟩, ⟨areaIndex (1,2,8),true,(64511/500000)⟩,
   ⟨areaIndex (0,3,8),true,(136567/1000000)⟩, ⟨areaIndex (2,5,7),false,(318547/500000)⟩, ⟨areaIndex (2,3,7),true,(141137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 74, 82, 6, 84, 79],⟨areaIndex (4,5,8),true,(47679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[43, 0, 83, 84, 86, 77, 20],⟨areaIndex (3,8,9),true,(3897/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[41, 7, 75, 80, 102, 11],⟨areaIndex (0,3,7),true,(4649/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[41, 72, 75, 81, 77, 2, 70],⟨areaIndex (5,7,8),true,(59327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[4, 0, 77, 79, 89, 85, 7],⟨areaIndex (2,7,9),true,(13019/100000)⟩⟩, .regular ⟨.polynomial 0,[30, 78],⟨areaIndex (1,3,4),true,(353731/500000)⟩⟩,
   .regular ⟨.polynomial 22,[31, 79],⟨areaIndex (1,3,5),true,(353731/500000)⟩⟩, .regular ⟨.polynomial 23,[31, 80],⟨areaIndex (2,3,5),true,(362591/500000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 81],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩, .regular ⟨.polynomial 1,[69, 6, 87],⟨areaIndex (0,4,7),false,(2349/4000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 97, 93],⟨areaIndex (1,2,4),true,(157511/500000)⟩⟩, .regular ⟨.polynomial 25,[94, 93, 10],⟨areaIndex (2,4,5),true,(140679/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(140679/500000)⟩, ⟨areaIndex (1,2,4),true,(157511/500000)⟩, ⟨areaIndex (0,4,7),false,(2349/4000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(362591/500000)⟩, ⟨areaIndex (1,3,5),true,(353731/500000)⟩,
   ⟨areaIndex (1,3,4),true,(353731/500000)⟩, ⟨areaIndex (2,7,9),true,(13019/100000)⟩, ⟨areaIndex (5,7,8),true,(59327/500000)⟩,
   ⟨areaIndex (0,3,7),true,(4649/31250)⟩, ⟨areaIndex (3,8,9),true,(3897/25000)⟩, ⟨areaIndex (4,5,8),true,(47679/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[94, 15, 79],⟨areaIndex (2,5,9),true,(161713/500000)⟩⟩, .regular ⟨.polynomial 27,[91, 86, 18],⟨areaIndex (3,4,8),true,(150259/500000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 87, 10],⟨areaIndex (3,5,8),true,(152327/500000)⟩⟩, .regular ⟨.polynomial 29,[124, 114, 121, 119, 33],⟨areaIndex (0,2,5),true,(144353/500000)⟩⟩,
   .regular ⟨.polynomial 2,[116, 111, 13, 43, 6],⟨areaIndex (0,3,8),true,(8621/62500)⟩⟩, .regular ⟨.polynomial 30,[126, 10, 123, 49, 35],⟨areaIndex (1,2,5),true,(123009/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 34, 110, 12, 65],⟨areaIndex (1,2,3),true,(116089/1000000)⟩⟩, .regular ⟨.polynomial 5,[123, 95, 119, 104, 33],⟨areaIndex (0,3,9),true,(94277/500000)⟩⟩,
   .regular ⟨.polynomial 6,[120, 93, 3, 98, 59],⟨areaIndex (0,3,7),true,(74507/500000)⟩⟩, .regular ⟨.polynomial 31,[2, 97, 15, 106, 35],⟨areaIndex (1,3,9),true,(5447/40000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 95, 29, 100, 61],⟨areaIndex (1,3,7),true,(169081/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 96, 29, 98, 23],⟨areaIndex (2,3,7),true,(155421/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(155421/1000000)⟩, ⟨areaIndex (1,3,7),true,(169081/1000000)⟩, ⟨areaIndex (1,3,9),true,(5447/40000)⟩,
   ⟨areaIndex (0,3,7),true,(74507/500000)⟩, ⟨areaIndex (0,3,9),true,(94277/500000)⟩, ⟨areaIndex (1,2,3),true,(116089/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(123009/500000)⟩, ⟨areaIndex (0,3,8),true,(8621/62500)⟩, ⟨areaIndex (0,2,5),true,(144353/500000)⟩,
   ⟨areaIndex (3,5,8),true,(152327/500000)⟩, ⟨areaIndex (3,4,8),true,(150259/500000)⟩, ⟨areaIndex (2,5,9),true,(161713/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[131, 10, 124, 111, 75],⟨areaIndex (0,4,8),true,(113453/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 10, 124, 107, 40],⟨areaIndex (0,5,8),true,(168133/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 11, 19, 108, 41],⟨areaIndex (1,5,8),true,(6207/40000)⟩⟩, .regular ⟨.polynomial 34,[110, 12, 109, 13, 28],⟨areaIndex (4,5,8),true,(52599/500000)⟩⟩,
   .regular ⟨.polynomial 35,[47, 36, 15, 35, 113, 1, 43],⟨areaIndex (1,8,9),true,(144171/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 111, 102, 13, 124, 21, 39],⟨areaIndex (0,3,8),true,(84877/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 17, 28, 14, 10, 112, 45],⟨areaIndex (0,8,9),true,(129483/1000000)⟩⟩, .regular ⟨.polynomial 10,[139, 36, 25, 126, 138, 104, 91],⟨areaIndex (1,7,8),true,(56537/500000)⟩⟩,
   .regular ⟨.polynomial 11,[136, 28, 24, 127, 16, 105, 91],⟨areaIndex (2,7,8),true,(35409/250000)⟩⟩, .regular ⟨.polynomial 38,[14, 102, 27, 28, 22, 105, 47],⟨areaIndex (1,7,9),true,(183353/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[113, 29, 22, 106, 26, 103, 48],⟨areaIndex (5,7,9),true,(146623/1000000)⟩⟩, .regular ⟨.polynomial 13,[94, 14, 110],⟨areaIndex (0,5,7),false,(638123/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(638123/1000000)⟩, ⟨areaIndex (5,7,9),true,(146623/1000000)⟩, ⟨areaIndex (1,7,9),true,(183353/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(35409/250000)⟩, ⟨areaIndex (1,7,8),true,(56537/500000)⟩, ⟨areaIndex (0,8,9),true,(129483/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(84877/500000)⟩, ⟨areaIndex (1,8,9),true,(144171/1000000)⟩, ⟨areaIndex (4,5,8),true,(52599/500000)⟩,
   ⟨areaIndex (1,5,8),true,(6207/40000)⟩, ⟨areaIndex (0,5,8),true,(168133/1000000)⟩, ⟨areaIndex (0,4,8),true,(113453/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[95, 6, 10],⟨areaIndex (3,5,8),false,(2169/4000)⟩⟩, .regular ⟨.polynomial 14,[12, 132, 42],⟨areaIndex (0,4,7),true,(320971/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 133, 34],⟨areaIndex (0,5,7),true,(379787/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 10, 106],⟨areaIndex (1,5,9),true,(196173/500000)⟩⟩,
   .regular ⟨.polynomial 41,[55, 122, 25],⟨areaIndex (2,3,8),false,(254673/500000)⟩⟩, .regular ⟨.polynomial 42,[124, 123, 13],⟨areaIndex (2,4,5),true,(145599/500000)⟩⟩,
   .regular ⟨.polynomial 16,[117, 114, 7],⟨areaIndex (3,5,9),true,(332623/1000000)⟩⟩, .regular ⟨.polynomial 20,[35],⟨areaIndex (3,4,5),false,(137409/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(354401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[105, 31, 20, 15, 154, 26, 34],⟨areaIndex (1,2,8),true,(70811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[105, 121, 7, 25, 106, 143],⟨areaIndex (0,4,7),false,(117063/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[106, 122, 8, 26, 31, 62],⟨areaIndex (2,5,7),false,(313547/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(313547/500000)⟩, ⟨areaIndex (0,4,7),false,(117063/200000)⟩, ⟨areaIndex (1,2,8),true,(70811/500000)⟩,
   ⟨areaIndex (2,3,4),false,(354401/500000)⟩, ⟨areaIndex (3,4,5),false,(137409/500000)⟩, ⟨areaIndex (3,5,9),true,(332623/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(145599/500000)⟩, ⟨areaIndex (2,3,8),false,(254673/500000)⟩, ⟨areaIndex (1,5,9),true,(196173/500000)⟩,
   ⟨areaIndex (0,5,7),true,(379787/1000000)⟩, ⟨areaIndex (0,4,7),true,(320971/1000000)⟩, ⟨areaIndex (3,5,8),false,(2169/4000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 53, 143, 23, 156, 42, 25],⟨areaIndex (1,3,8),true,(60933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[13, 45, 144, 23, 154, 9, 15],⟨areaIndex (1,8,9),true,(10027/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 46, 145, 24, 154, 42, 26],⟨areaIndex (2,3,8),true,(257147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[107, 118, 20, 25, 13, 122, 120],⟨areaIndex (4,7,8),true,(3659/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[102, 37, 25, 3, 144, 137, 39],⟨areaIndex (2,8,9),true,(149719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[68, 38, 135, 2, 8, 9],⟨areaIndex (3,4,8),false,(128271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[69, 39, 136, 3, 12, 133],⟨areaIndex (4,5,8),true,(53673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[97, 0, 137, 138, 140, 131, 12],⟨areaIndex (3,8,9),true,(159611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 4, 129, 134, 156, 26],⟨areaIndex (0,3,7),true,(156561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[95, 126, 129, 135, 42, 2, 124],⟨areaIndex (5,7,8),true,(123781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 131, 133, 143, 45, 5],⟨areaIndex (2,7,9),true,(142247/1000000)⟩⟩, .regular ⟨.polynomial 0,[27, 132],⟨areaIndex (1,3,4),true,(178231/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(178231/250000)⟩, ⟨areaIndex (2,7,9),true,(142247/1000000)⟩, ⟨areaIndex (5,7,8),true,(123781/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(156561/1000000)⟩, ⟨areaIndex (3,8,9),true,(159611/1000000)⟩, ⟨areaIndex (4,5,8),true,(53673/500000)⟩,
   ⟨areaIndex (3,4,8),false,(128271/250000)⟩, ⟨areaIndex (2,8,9),true,(149719/1000000)⟩, ⟨areaIndex (4,7,8),true,(3659/31250)⟩,
   ⟨areaIndex (2,3,8),true,(257147/1000000)⟩, ⟨areaIndex (1,8,9),true,(10027/62500)⟩, ⟨areaIndex (1,3,8),true,(60933/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[28, 133],⟨areaIndex (1,3,5),true,(178231/250000)⟩⟩, .regular ⟨.polynomial 23,[28, 134],⟨areaIndex (2,3,5),true,(370743/500000)⟩⟩,
   .regular ⟨.polynomial 43,[121, 5, 137],⟨areaIndex (0,5,7),false,(39411/62500)⟩⟩, .regular ⟨.polynomial 24,[17, 150, 146],⟨areaIndex (1,2,4),true,(163811/500000)⟩⟩,
   .regular ⟨.polynomial 25,[147, 146, 9],⟨areaIndex (2,4,5),true,(146673/500000)⟩⟩, .regular ⟨.polynomial 26,[147, 12, 132],⟨areaIndex (2,5,9),true,(335719/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[144, 139, 14],⟨areaIndex (3,4,8),true,(18943/62500)⟩⟩, .regular ⟨.polynomial 28,[142, 140, 9],⟨areaIndex (3,5,8),true,(309781/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 7, 174, 49, 86],⟨areaIndex (1,2,5),true,(125977/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 47, 161, 9, 116],⟨areaIndex (1,2,3),true,(15631/125000)⟩⟩,
   .regular ⟨.polynomial 5,[174, 146, 170, 155, 25],⟨areaIndex (0,3,9),true,(191799/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 147, 11, 156, 26],⟨areaIndex (1,3,9),true,(71381/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(71381/500000)⟩, ⟨areaIndex (0,3,9),true,(191799/1000000)⟩, ⟨areaIndex (1,2,3),true,(15631/125000)⟩,
   ⟨areaIndex (1,2,5),true,(125977/500000)⟩, ⟨areaIndex (3,5,8),true,(309781/1000000)⟩, ⟨areaIndex (3,4,8),true,(18943/62500)⟩,
   ⟨areaIndex (2,5,9),true,(335719/1000000)⟩, ⟨areaIndex (2,4,5),true,(146673/500000)⟩, ⟨areaIndex (1,2,4),true,(163811/500000)⟩,
   ⟨areaIndex (0,5,7),false,(39411/62500)⟩, ⟨areaIndex (2,3,5),true,(370743/500000)⟩, ⟨areaIndex (1,3,5),true,(178231/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[12, 145, 23, 150, 18],⟨areaIndex (1,3,7),true,(867/5000)⟩⟩, .regular ⟨.polynomial 32,[11, 146, 22, 148, 36],⟨areaIndex (2,3,7),true,(171273/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[181, 7, 174, 161, 125],⟨areaIndex (0,4,8),true,(113787/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 7, 174, 157, 90],⟨areaIndex (0,5,8),true,(33953/200000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 8, 15, 158, 91],⟨areaIndex (1,5,8),true,(159153/1000000)⟩⟩, .regular ⟨.polynomial 34,[160, 9, 159, 10, 36],⟨areaIndex (4,5,8),true,(111901/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 160, 151, 62, 173, 16, 30],⟨areaIndex (0,3,8),true,(175999/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 13, 23, 63, 8, 161, 94],⟨areaIndex (0,8,9),true,(2119/15625)⟩⟩,
   .regular ⟨.polynomial 10,[188, 28, 20, 175, 187, 153, 140],⟨areaIndex (1,7,8),true,(114159/1000000)⟩⟩, .regular ⟨.polynomial 11,[185, 23, 19, 176, 65, 154, 140],⟨areaIndex (2,7,8),true,(2897/20000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 151, 22, 23, 18, 154, 37],⟨areaIndex (1,7,9),true,(202467/1000000)⟩⟩, .regular ⟨.polynomial 12,[162, 24, 18, 155, 21, 152, 38],⟨areaIndex (5,7,9),true,(154441/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(154441/1000000)⟩, ⟨areaIndex (1,7,9),true,(202467/1000000)⟩, ⟨areaIndex (2,7,8),true,(2897/20000)⟩,
   ⟨areaIndex (1,7,8),true,(114159/1000000)⟩, ⟨areaIndex (0,8,9),true,(2119/15625)⟩, ⟨areaIndex (0,3,8),true,(175999/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(111901/1000000)⟩, ⟨areaIndex (1,5,8),true,(159153/1000000)⟩, ⟨areaIndex (0,5,8),true,(33953/200000)⟩,
   ⟨areaIndex (0,4,8),true,(113787/1000000)⟩, ⟨areaIndex (2,3,7),true,(171273/1000000)⟩, ⟨areaIndex (1,3,7),true,(867/5000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[143, 5, 8],⟨areaIndex (3,5,8),false,(534373/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 180, 33],⟨areaIndex (0,4,7),true,(2591/8000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 181, 28],⟨areaIndex (0,5,7),true,(193273/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 37, 154],⟨areaIndex (1,5,9),true,(82517/200000)⟩⟩,
   .regular ⟨.polynomial 41,[103, 170, 20],⟨areaIndex (2,3,8),false,(504219/1000000)⟩⟩, .regular ⟨.polynomial 42,[172, 171, 11],⟨areaIndex (2,4,5),true,(297901/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[165, 162, 6],⟨areaIndex (3,5,9),true,(340441/1000000)⟩⟩, .regular ⟨.polynomial 20,[29],⟨areaIndex (3,4,5),false,(129257/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(702099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[153, 26, 18, 14, 202, 23, 29],⟨areaIndex (1,2,8),true,(18401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[153, 169, 7, 37, 154, 191],⟨areaIndex (0,4,7),false,(577409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[154, 170, 8, 38, 79, 110],⟨areaIndex (2,5,7),false,(154829/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(154829/250000)⟩, ⟨areaIndex (0,4,7),false,(577409/1000000)⟩, ⟨areaIndex (1,2,8),true,(18401/125000)⟩,
   ⟨areaIndex (2,3,4),false,(702099/1000000)⟩, ⟨areaIndex (3,4,5),false,(129257/500000)⟩, ⟨areaIndex (3,5,9),true,(340441/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(297901/1000000)⟩, ⟨areaIndex (2,3,8),false,(504219/1000000)⟩, ⟨areaIndex (1,5,9),true,(82517/200000)⟩,
   ⟨areaIndex (0,5,7),true,(193273/500000)⟩, ⟨areaIndex (0,4,7),true,(2591/8000)⟩, ⟨areaIndex (3,5,8),false,(534373/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 44, 191, 21, 204, 36, 23],⟨areaIndex (1,3,8),true,(123363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[34, 39, 192, 21, 202, 9, 14],⟨areaIndex (1,8,9),true,(42401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[35, 40, 193, 22, 202, 36, 24],⟨areaIndex (2,3,8),true,(271989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[155, 166, 19, 23, 13, 170, 168],⟨areaIndex (4,7,8),true,(23479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[150, 32, 23, 3, 192, 185, 34],⟨areaIndex (2,8,9),true,(153479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[116, 33, 183, 2, 8, 9],⟨areaIndex (3,4,8),false,(7767/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[144, 24, 184, 185, 187, 178, 11],⟨areaIndex (3,8,9),true,(32167/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 3, 176, 181, 203, 24],⟨areaIndex (0,3,7),true,(162767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[142, 173, 176, 182, 36, 26, 171],⟨areaIndex (5,7,8),true,(1251/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[20, 0, 178, 180, 190, 39, 4],⟨areaIndex (2,7,9),true,(145767/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[25, 179],⟨areaIndex (1,3,4),true,(714009/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 180],⟨areaIndex (2,3,5),true,(7447/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(7447/10000)⟩, ⟨areaIndex (1,3,4),true,(714009/1000000)⟩, ⟨areaIndex (2,7,9),true,(145767/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1251/10000)⟩, ⟨areaIndex (0,3,7),true,(162767/1000000)⟩, ⟨areaIndex (3,8,9),true,(32167/200000)⟩,
   ⟨areaIndex (3,4,8),false,(7767/15625)⟩, ⟨areaIndex (2,8,9),true,(153479/1000000)⟩, ⟨areaIndex (4,7,8),true,(23479/200000)⟩,
   ⟨areaIndex (2,3,8),true,(271989/1000000)⟩, ⟨areaIndex (1,8,9),true,(42401/250000)⟩, ⟨areaIndex (1,3,8),true,(123363/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[167, 4, 183],⟨areaIndex (0,5,7),false,(62437/100000)⟩⟩, .regular ⟨.polynomial 24,[15, 196, 192],⟨areaIndex (1,2,4),true,(41651/125000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 33, 42],⟨areaIndex (1,3,5),true,(35783/50000)⟩⟩, .regular ⟨.polynomial 26,[193, 10, 178],⟨areaIndex (2,5,9),true,(339479/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[190, 185, 12],⟨areaIndex (3,4,8),true,(60679/200000)⟩⟩, .regular ⟨.polynomial 28,[188, 186, 8],⟨areaIndex (3,5,8),true,(3111/10000)⟩⟩,
   .regular ⟨.polynomial 30,[223, 3, 220, 44, 132],⟨areaIndex (1,2,5),true,(255509/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 43, 207, 8, 162],⟨areaIndex (1,2,3),true,(64247/500000)⟩⟩,
   .regular ⟨.polynomial 5,[220, 192, 216, 201, 23],⟨areaIndex (0,3,9),true,(19363/100000)⟩⟩, .regular ⟨.polynomial 31,[1, 193, 10, 202, 24],⟨areaIndex (1,3,9),true,(72819/500000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 191, 21, 196, 16],⟨areaIndex (1,3,7),true,(179743/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 192, 20, 194, 34],⟨areaIndex (2,3,7),true,(8847/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8847/50000)⟩, ⟨areaIndex (1,3,7),true,(179743/1000000)⟩, ⟨areaIndex (1,3,9),true,(72819/500000)⟩,
   ⟨areaIndex (0,3,9),true,(19363/100000)⟩, ⟨areaIndex (1,2,3),true,(64247/500000)⟩, ⟨areaIndex (1,2,5),true,(255509/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3111/10000)⟩, ⟨areaIndex (3,4,8),true,(60679/200000)⟩, ⟨areaIndex (2,5,9),true,(339479/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(35783/50000)⟩, ⟨areaIndex (1,2,4),true,(41651/125000)⟩, ⟨areaIndex (0,5,7),false,(62437/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[227, 7, 220, 207, 171],⟨areaIndex (0,4,8),true,(113827/1000000)⟩⟩, .regular ⟨.polynomial 9,[105, 7, 220, 203, 136],⟨areaIndex (0,5,8),true,(34037/200000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 8, 11, 204, 137],⟨areaIndex (1,5,8),true,(8051/50000)⟩⟩, .regular ⟨.polynomial 34,[206, 9, 205, 10, 34],⟨areaIndex (4,5,8),true,(113339/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 206, 197, 108, 219, 16, 28],⟨areaIndex (0,3,8),true,(22453/125000)⟩⟩, .regular ⟨.polynomial 37,[0, 13, 22, 109, 8, 207, 140],⟨areaIndex (0,8,9),true,(3457/25000)⟩⟩,
   .regular ⟨.polynomial 45,[234, 208, 225, 32, 232, 27, 176],⟨areaIndex (0,2,8),true,(71511/500000)⟩⟩, .regular ⟨.polynomial 10,[235, 27, 20, 222, 234, 200, 187],⟨areaIndex (1,7,8),true,(114337/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[232, 23, 20, 223, 112, 201, 187],⟨areaIndex (2,7,8),true,(145573/1000000)⟩⟩, .regular ⟨.polynomial 46,[233, 198, 229, 23, 232, 201, 36],⟨areaIndex (0,7,9),true,(226447/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 199, 23, 24, 20, 202, 37],⟨areaIndex (1,7,9),true,(52349/250000)⟩⟩, .regular ⟨.polynomial 39,[190, 6, 9],⟨areaIndex (3,5,8),false,(66291/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(66291/125000)⟩, ⟨areaIndex (1,7,9),true,(52349/250000)⟩, ⟨areaIndex (0,7,9),true,(226447/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(145573/1000000)⟩, ⟨areaIndex (1,7,8),true,(114337/1000000)⟩, ⟨areaIndex (0,2,8),true,(71511/500000)⟩,
   ⟨areaIndex (0,8,9),true,(3457/25000)⟩, ⟨areaIndex (0,3,8),true,(22453/125000)⟩, ⟨areaIndex (4,5,8),true,(113339/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(8051/50000)⟩, ⟨areaIndex (0,5,8),true,(34037/200000)⟩, ⟨areaIndex (0,4,8),true,(113827/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[11, 227, 32],⟨areaIndex (0,4,7),true,(162111/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 228, 28],⟨areaIndex (0,5,7),true,(77657/200000)⟩⟩,
   .regular ⟨.polynomial 47,[37, 11, 20],⟨areaIndex (1,3,5),true,(359423/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 37, 202],⟨areaIndex (1,5,9),true,(52953/125000)⟩⟩,
   .regular ⟨.polynomial 41,[151, 218, 22],⟨areaIndex (2,3,8),false,(5029/10000)⟩⟩, .regular ⟨.polynomial 42,[220, 219, 13],⟨areaIndex (2,4,5),true,(299339/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[30],⟨areaIndex (3,4,5),false,(2553/10000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(700661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[203, 223, 19, 13, 10, 34, 209],⟨areaIndex (7,8,9),true,(1796/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[201, 28, 20, 16, 250, 25, 31],⟨areaIndex (1,2,8),true,(149919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[201, 217, 8, 38, 202, 239],⟨areaIndex (0,4,7),false,(570907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[202, 218, 9, 39, 127, 158],⟨areaIndex (2,5,7),false,(612921/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(612921/1000000)⟩, ⟨areaIndex (0,4,7),false,(570907/1000000)⟩, ⟨areaIndex (1,2,8),true,(149919/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(1796/15625)⟩, ⟨areaIndex (2,3,4),false,(700661/1000000)⟩, ⟨areaIndex (3,4,5),false,(2553/10000)⟩,
   ⟨areaIndex (2,4,5),true,(299339/1000000)⟩, ⟨areaIndex (2,3,8),false,(5029/10000)⟩, ⟨areaIndex (1,5,9),true,(52953/125000)⟩,
   ⟨areaIndex (1,3,5),true,(359423/500000)⟩, ⟨areaIndex (0,5,7),true,(77657/200000)⟩, ⟨areaIndex (0,4,7),true,(162111/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 44, 239, 23, 252, 37, 25],⟨areaIndex (1,3,8),true,(62311/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[36, 40, 240, 23, 250, 9, 14],⟨areaIndex (1,8,9),true,(43493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[37, 41, 241, 24, 250, 38, 26],⟨areaIndex (2,3,8),true,(55467/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[203, 214, 21, 25, 14, 218, 216],⟨areaIndex (4,7,8),true,(14679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[198, 34, 25, 3, 240, 233, 36],⟨areaIndex (2,8,9),true,(155043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[164, 35, 231, 2, 34, 14],⟨areaIndex (1,5,8),true,(80673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[165, 36, 232, 3, 10, 11],⟨areaIndex (3,4,8),false,(3079/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 3, 224, 229, 251, 26],⟨areaIndex (0,3,7),true,(164921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[190, 221, 224, 230, 38, 28, 219],⟨areaIndex (5,7,8),true,(5019/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 226, 228, 238, 41, 4],⟨areaIndex (2,7,9),true,(147103/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 227],⟨areaIndex (1,3,4),true,(714187/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 228],⟨areaIndex (2,3,5),true,(745423/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(745423/1000000)⟩, ⟨areaIndex (1,3,4),true,(714187/1000000)⟩, ⟨areaIndex (2,7,9),true,(147103/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(5019/40000)⟩, ⟨areaIndex (0,3,7),true,(164921/1000000)⟩, ⟨areaIndex (3,4,8),false,(3079/6250)⟩,
   ⟨areaIndex (1,5,8),true,(80673/500000)⟩, ⟨areaIndex (2,8,9),true,(155043/1000000)⟩, ⟨areaIndex (4,7,8),true,(14679/125000)⟩,
   ⟨areaIndex (2,3,8),true,(55467/200000)⟩, ⟨areaIndex (1,8,9),true,(43493/250000)⟩, ⟨areaIndex (1,3,8),true,(62311/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[215, 4, 231],⟨areaIndex (0,5,7),false,(77777/125000)⟩⟩, .regular ⟨.polynomial 24,[15, 244, 240],⟨areaIndex (1,2,4),true,(335919/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 8, 44],⟨areaIndex (1,3,5),true,(72169/100000)⟩⟩, .regular ⟨.polynomial 26,[241, 10, 226],⟨areaIndex (2,5,9),true,(341043/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[238, 233, 12],⟨areaIndex (3,4,8),true,(37929/125000)⟩⟩, .regular ⟨.polynomial 28,[236, 234, 8],⟨areaIndex (3,5,8),true,(12459/40000)⟩⟩,
   .regular ⟨.polynomial 30,[271, 3, 268, 46, 180],⟨areaIndex (1,2,5),true,(258389/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 45, 255, 8, 210],⟨areaIndex (1,2,3),true,(65019/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 240, 9, 249, 24],⟨areaIndex (1,3,9),true,(5863/40000)⟩⟩, .regular ⟨.polynomial 7,[10, 238, 20, 243, 14],⟨areaIndex (1,3,7),true,(291/1600)⟩⟩,
   .regular ⟨.polynomial 32,[10, 239, 19, 241, 34],⟨areaIndex (2,3,7),true,(89677/500000)⟩⟩, .regular ⟨.polynomial 8,[274, 6, 267, 254, 218],⟨areaIndex (0,4,8),true,(14229/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(14229/125000)⟩, ⟨areaIndex (2,3,7),true,(89677/500000)⟩, ⟨areaIndex (1,3,7),true,(291/1600)⟩,
   ⟨areaIndex (1,3,9),true,(5863/40000)⟩, ⟨areaIndex (1,2,3),true,(65019/500000)⟩, ⟨areaIndex (1,2,5),true,(258389/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(12459/40000)⟩, ⟨areaIndex (3,4,8),true,(37929/125000)⟩, ⟨areaIndex (2,5,9),true,(341043/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(72169/100000)⟩, ⟨areaIndex (1,2,4),true,(335919/1000000)⟩, ⟨areaIndex (0,5,7),false,(77777/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[152, 6, 267, 250, 183],⟨areaIndex (0,5,8),true,(34061/200000)⟩⟩, .regular ⟨.polynomial 33,[6, 7, 10, 251, 184],⟨areaIndex (1,5,8),true,(162733/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[253, 8, 252, 9, 33],⟨areaIndex (4,5,8),true,(113713/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 253, 244, 155, 266, 15, 27],⟨areaIndex (0,3,8),true,(90967/500000)⟩⟩,
   .regular ⟨.polynomial 48,[267, 12, 31, 156, 42, 254, 28],⟨areaIndex (0,8,9),true,(140249/1000000)⟩⟩, .regular ⟨.polynomial 45,[281, 255, 272, 31, 279, 26, 223],⟨areaIndex (0,2,8),true,(5817/40000)⟩⟩,
   .regular ⟨.polynomial 10,[282, 26, 19, 269, 281, 247, 234],⟨areaIndex (1,7,8),true,(28591/250000)⟩⟩, .regular ⟨.polynomial 11,[279, 22, 19, 270, 159, 248, 234],⟨areaIndex (2,7,8),true,(72879/500000)⟩⟩,
   .regular ⟨.polynomial 46,[280, 245, 276, 22, 279, 248, 36],⟨areaIndex (0,7,9),true,(45647/200000)⟩⟩, .regular ⟨.polynomial 38,[13, 246, 22, 23, 19, 249, 37],⟨areaIndex (1,7,9),true,(21179/100000)⟩⟩,
   .regular ⟨.polynomial 39,[237, 6, 9],⟨areaIndex (3,5,8),false,(263949/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 274, 31],⟨areaIndex (0,4,7),true,(40533/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(40533/125000)⟩, ⟨areaIndex (3,5,8),false,(263949/500000)⟩, ⟨areaIndex (1,7,9),true,(21179/100000)⟩,
   ⟨areaIndex (0,7,9),true,(45647/200000)⟩, ⟨areaIndex (2,7,8),true,(72879/500000)⟩, ⟨areaIndex (1,7,8),true,(28591/250000)⟩,
   ⟨areaIndex (0,2,8),true,(5817/40000)⟩, ⟨areaIndex (0,8,9),true,(140249/1000000)⟩, ⟨areaIndex (0,3,8),true,(90967/500000)⟩,
   ⟨areaIndex (4,5,8),true,(113713/1000000)⟩, ⟨areaIndex (1,5,8),true,(162733/1000000)⟩, ⟨areaIndex (0,5,8),true,(34061/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[11, 275, 27],⟨areaIndex (0,5,7),true,(19439/50000)⟩⟩, .regular ⟨.polynomial 47,[36, 11, 19],⟨areaIndex (1,3,5),true,(180863/250000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 36, 249],⟨areaIndex (1,5,9),true,(85941/200000)⟩⟩, .regular ⟨.polynomial 41,[198, 265, 21],⟨areaIndex (2,3,8),false,(20101/40000)⟩⟩,
   .regular ⟨.polynomial 42,[267, 266, 13],⟨areaIndex (2,4,5),true,(299713/1000000)⟩⟩, .regular ⟨.polynomial 20,[29],⟨areaIndex (3,4,5),false,(254577/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(700287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[250, 270, 19, 13, 10, 33, 256],⟨areaIndex (7,8,9),true,(115323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[248, 27, 20, 16, 297, 24, 30],⟨areaIndex (1,2,8),true,(37849/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[248, 264, 8, 37, 249, 286],⟨areaIndex (0,4,7),false,(568651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[249, 265, 9, 38, 174, 205],⟨areaIndex (2,5,7),false,(610701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 43, 286, 23, 299, 36, 25],⟨areaIndex (1,3,8),true,(50017/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(50017/200000)⟩, ⟨areaIndex (2,5,7),false,(610701/1000000)⟩, ⟨areaIndex (0,4,7),false,(568651/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(37849/250000)⟩, ⟨areaIndex (7,8,9),true,(115323/1000000)⟩, ⟨areaIndex (2,3,4),false,(700287/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(254577/1000000)⟩, ⟨areaIndex (2,4,5),true,(299713/1000000)⟩, ⟨areaIndex (2,3,8),false,(20101/40000)⟩,
   ⟨areaIndex (1,5,9),true,(85941/200000)⟩, ⟨areaIndex (1,3,5),true,(180863/250000)⟩, ⟨areaIndex (0,5,7),true,(19439/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[35, 39, 287, 23, 297, 9, 14],⟨areaIndex (1,8,9),true,(175839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[36, 40, 288, 24, 297, 37, 26],⟨areaIndex (2,3,8),true,(55881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[250, 261, 21, 25, 14, 265, 263],⟨areaIndex (4,7,8),true,(29359/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[246, 34, 282, 3, 304, 259, 258],⟨areaIndex (0,2,8),false,(256393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[246, 34, 26, 4, 288, 281, 36],⟨areaIndex (2,8,9),true,(155647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[212, 35, 279, 3, 34, 15],⟨areaIndex (1,5,8),true,(162913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[213, 36, 280, 4, 11, 12],⟨areaIndex (3,4,8),false,(24559/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 4, 272, 277, 299, 27],⟨areaIndex (0,3,7),true,(165849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[238, 269, 272, 278, 38, 29, 267],⟨areaIndex (5,7,8),true,(125577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[22, 0, 274, 276, 286, 41, 4],⟨areaIndex (2,7,9),true,(73867/500000)⟩⟩,
   .regular ⟨.polynomial 0,[27, 275],⟨areaIndex (1,3,4),true,(357107/500000)⟩⟩, .regular ⟨.polynomial 23,[27, 276],⟨areaIndex (2,3,5),true,(93201/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(93201/125000)⟩, ⟨areaIndex (1,3,4),true,(357107/500000)⟩, ⟨areaIndex (2,7,9),true,(73867/500000)⟩,
   ⟨areaIndex (5,7,8),true,(125577/1000000)⟩, ⟨areaIndex (0,3,7),true,(165849/1000000)⟩, ⟨areaIndex (3,4,8),false,(24559/50000)⟩,
   ⟨areaIndex (1,5,8),true,(162913/1000000)⟩, ⟨areaIndex (2,8,9),true,(155647/1000000)⟩, ⟨areaIndex (0,2,8),false,(256393/500000)⟩,
   ⟨areaIndex (4,7,8),true,(29359/250000)⟩, ⟨areaIndex (2,3,8),true,(55881/200000)⟩, ⟨areaIndex (1,8,9),true,(175839/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[263, 4, 279],⟨areaIndex (0,5,7),false,(77661/125000)⟩⟩, .regular ⟨.polynomial 24,[16, 292, 288],⟨areaIndex (1,2,4),true,(84349/250000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 8, 44],⟨areaIndex (1,3,5),true,(724473/1000000)⟩⟩, .regular ⟨.polynomial 26,[289, 10, 274],⟨areaIndex (2,5,9),true,(341647/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[286, 281, 13],⟨areaIndex (3,4,8),true,(75859/250000)⟩⟩, .regular ⟨.polynomial 28,[284, 282, 8],⟨areaIndex (3,5,8),true,(311577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[319, 3, 316, 46, 228],⟨areaIndex (1,2,5),true,(32463/125000)⟩⟩, .regular ⟨.polynomial 3,[5, 46, 303, 8, 258],⟨areaIndex (1,2,3),true,(1633/12500)⟩⟩,
   .regular ⟨.polynomial 31,[0, 288, 9, 297, 25],⟨areaIndex (1,3,9),true,(146897/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 286, 21, 291, 14],⟨areaIndex (1,3,7),true,(9129/50000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 287, 20, 289, 35],⟨areaIndex (2,3,7),true,(5643/31250)⟩⟩, .regular ⟨.polynomial 8,[322, 6, 315, 302, 266],⟨areaIndex (0,4,8),true,(113833/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(113833/1000000)⟩, ⟨areaIndex (2,3,7),true,(5643/31250)⟩, ⟨areaIndex (1,3,7),true,(9129/50000)⟩,
   ⟨areaIndex (1,3,9),true,(146897/1000000)⟩, ⟨areaIndex (1,2,3),true,(1633/12500)⟩, ⟨areaIndex (1,2,5),true,(32463/125000)⟩,
   ⟨areaIndex (3,5,8),true,(311577/1000000)⟩, ⟨areaIndex (3,4,8),true,(75859/250000)⟩, ⟨areaIndex (2,5,9),true,(341647/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(724473/1000000)⟩, ⟨areaIndex (1,2,4),true,(84349/250000)⟩, ⟨areaIndex (0,5,7),false,(77661/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[200, 6, 315, 298, 231],⟨areaIndex (0,5,8),true,(170337/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 7, 10, 299, 232],⟨areaIndex (1,5,8),true,(163499/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[301, 8, 300, 9, 34],⟨areaIndex (4,5,8),true,(113817/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 301, 292, 203, 314, 15, 28],⟨areaIndex (0,3,8),true,(36553/200000)⟩⟩,
   .regular ⟨.polynomial 48,[315, 12, 32, 204, 43, 302, 29],⟨areaIndex (0,8,9),true,(70651/500000)⟩⟩, .regular ⟨.polynomial 10,[329, 26, 18, 316, 328, 294, 281],⟨areaIndex (1,7,8),true,(114367/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[326, 21, 18, 317, 206, 295, 281],⟨areaIndex (2,7,8),true,(145807/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 292, 20, 21, 17, 295, 36],⟨areaIndex (1,7,9),true,(53207/250000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 4, 40],⟨areaIndex (0,2,3),false,(416273/500000)⟩⟩, .regular ⟨.polynomial 39,[284, 5, 8],⟨areaIndex (3,5,8),false,(105407/200000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 321, 31],⟨areaIndex (0,4,7),true,(324269/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 322, 26],⟨areaIndex (0,5,7),true,(194457/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(194457/500000)⟩, ⟨areaIndex (0,4,7),true,(324269/1000000)⟩, ⟨areaIndex (3,5,8),false,(105407/200000)⟩,
   ⟨areaIndex (0,2,3),false,(416273/500000)⟩, ⟨areaIndex (1,7,9),true,(53207/250000)⟩, ⟨areaIndex (2,7,8),true,(145807/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(114367/1000000)⟩, ⟨areaIndex (0,8,9),true,(70651/500000)⟩, ⟨areaIndex (0,3,8),true,(36553/200000)⟩,
   ⟨areaIndex (4,5,8),true,(113817/1000000)⟩, ⟨areaIndex (1,5,8),true,(163499/1000000)⟩, ⟨areaIndex (0,5,8),true,(170337/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 47,[36, 10, 18],⟨areaIndex (1,3,5),true,(725161/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 36, 296],⟨areaIndex (1,5,9),true,(216169/500000)⟩⟩,
   .regular ⟨.polynomial 41,[245, 312, 20],⟨areaIndex (2,3,8),false,(502423/1000000)⟩⟩, .regular ⟨.polynomial 42,[314, 313, 12],⟨areaIndex (2,4,5),true,(299817/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (3,4,5),false,(31799/125000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(700183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[294, 25, 18, 14, 343, 22, 28],⟨areaIndex (1,2,8),true,(152047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[294, 310, 7, 35, 295, 332],⟨areaIndex (0,4,7),false,(567679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[295, 311, 8, 36, 220, 251],⟨areaIndex (2,5,7),false,(121949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 42, 332, 21, 345, 34, 23],⟨areaIndex (1,3,8),true,(250399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[33, 37, 333, 21, 343, 8, 14],⟨areaIndex (1,8,9),true,(22081/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[34, 38, 334, 22, 343, 35, 24],⟨areaIndex (2,3,8),true,(280387/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(280387/1000000)⟩, ⟨areaIndex (1,8,9),true,(22081/125000)⟩, ⟨areaIndex (1,3,8),true,(250399/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(121949/200000)⟩, ⟨areaIndex (0,4,7),false,(567679/1000000)⟩, ⟨areaIndex (1,2,8),true,(152047/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(700183/1000000)⟩, ⟨areaIndex (3,4,5),false,(31799/125000)⟩, ⟨areaIndex (2,4,5),true,(299817/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(502423/1000000)⟩, ⟨areaIndex (1,5,9),true,(216169/500000)⟩, ⟨areaIndex (1,3,5),true,(725161/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[296, 307, 19, 23, 13, 311, 309],⟨areaIndex (4,7,8),true,(117437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[292, 32, 328, 3, 350, 16, 304],⟨areaIndex (0,2,8),false,(16023/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[292, 32, 24, 4, 334, 327, 34],⟨areaIndex (2,8,9),true,(155879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[258, 33, 325, 3, 32, 14],⟨areaIndex (1,5,8),true,(163569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[259, 34, 326, 4, 10, 11],⟨areaIndex (3,4,8),false,(490579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 4, 318, 323, 345, 25],⟨areaIndex (0,3,7),true,(16621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[284, 315, 318, 324, 36, 27, 313],⟨areaIndex (5,7,8),true,(25121/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 320, 322, 332, 39, 4],⟨areaIndex (2,7,9),true,(147971/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 321],⟨areaIndex (1,3,4),true,(714217/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 322],⟨areaIndex (2,3,5),true,(745657/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[309, 4, 325],⟨areaIndex (0,5,7),false,(620927/1000000)⟩⟩, .regular ⟨.polynomial 50,[35, 346, 10],⟨areaIndex (0,4,7),true,(32427/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(32427/100000)⟩, ⟨areaIndex (0,5,7),false,(620927/1000000)⟩, ⟨areaIndex (2,3,5),true,(745657/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(714217/1000000)⟩, ⟨areaIndex (2,7,9),true,(147971/1000000)⟩, ⟨areaIndex (5,7,8),true,(25121/200000)⟩,
   ⟨areaIndex (0,3,7),true,(16621/100000)⟩, ⟨areaIndex (3,4,8),false,(490579/1000000)⟩, ⟨areaIndex (1,5,8),true,(163569/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155879/1000000)⟩, ⟨areaIndex (0,2,8),false,(16023/31250)⟩, ⟨areaIndex (4,7,8),true,(117437/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[17, 339, 335],⟨areaIndex (1,2,4),true,(338047/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 9, 43],⟨areaIndex (1,3,5),true,(145109/200000)⟩⟩,
   .regular ⟨.polynomial 26,[336, 11, 321],⟨areaIndex (2,5,9),true,(341879/1000000)⟩⟩, .regular ⟨.polynomial 27,[333, 328, 14],⟨areaIndex (3,4,8),true,(303437/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[331, 329, 9],⟨areaIndex (3,5,8),true,(62321/200000)⟩⟩, .regular ⟨.polynomial 30,[366, 3, 363, 45, 275],⟨areaIndex (1,2,5),true,(260213/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 45, 350, 9, 305],⟨areaIndex (1,2,3),true,(130871/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 335, 10, 344, 25],⟨areaIndex (1,3,9),true,(147011/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 333, 22, 338, 15],⟨areaIndex (1,3,7),true,(11429/62500)⟩⟩, .regular ⟨.polynomial 32,[11, 334, 21, 336, 35],⟨areaIndex (2,3,7),true,(90527/500000)⟩⟩,
   .regular ⟨.polynomial 9,[246, 5, 361, 344, 277],⟨areaIndex (0,5,8),true,(85173/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 6, 9, 345, 278],⟨areaIndex (1,5,8),true,(10237/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(10237/62500)⟩, ⟨areaIndex (0,5,8),true,(85173/500000)⟩, ⟨areaIndex (2,3,7),true,(90527/500000)⟩,
   ⟨areaIndex (1,3,7),true,(11429/62500)⟩, ⟨areaIndex (1,3,9),true,(147011/1000000)⟩, ⟨areaIndex (1,2,3),true,(130871/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(260213/1000000)⟩, ⟨areaIndex (3,5,8),true,(62321/200000)⟩, ⟨areaIndex (3,4,8),true,(303437/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(341879/1000000)⟩, ⟨areaIndex (1,3,5),true,(145109/200000)⟩, ⟨areaIndex (1,2,4),true,(338047/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[347, 7, 346, 8, 33],⟨areaIndex (4,5,8),true,(56923/500000)⟩⟩, .regular ⟨.polynomial 36,[19, 347, 338, 249, 360, 15, 28],⟨areaIndex (0,3,8),true,(91557/500000)⟩⟩,
   .regular ⟨.polynomial 10,[374, 25, 17, 361, 373, 339, 326],⟨areaIndex (1,7,8),true,(1787/15625)⟩⟩, .regular ⟨.polynomial 11,[371, 20, 17, 362, 251, 340, 326],⟨areaIndex (2,7,8),true,(145821/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 337, 19, 20, 15, 340, 34],⟨areaIndex (1,7,9),true,(213219/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 3, 38],⟨areaIndex (0,2,3),false,(166409/200000)⟩⟩,
   .regular ⟨.polynomial 39,[329, 4, 7],⟨areaIndex (3,5,8),false,(526677/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 366, 24],⟨areaIndex (0,5,7),true,(388951/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[323, 359, 16],⟨areaIndex (1,3,8),false,(471817/1000000)⟩⟩, .regular ⟨.polynomial 47,[35, 9, 16],⟨areaIndex (1,3,5),true,(181449/250000)⟩⟩,
   .regular ⟨.polynomial 52,[361, 7, 33],⟨areaIndex (1,4,7),true,(64961/200000)⟩⟩, .regular ⟨.polynomial 40,[11, 36, 342],⟨areaIndex (1,5,9),true,(2709/6250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(2709/6250)⟩, ⟨areaIndex (1,4,7),true,(64961/200000)⟩, ⟨areaIndex (1,3,5),true,(181449/250000)⟩,
   ⟨areaIndex (1,3,8),false,(471817/1000000)⟩, ⟨areaIndex (0,5,7),true,(388951/1000000)⟩, ⟨areaIndex (3,5,8),false,(526677/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(166409/200000)⟩, ⟨areaIndex (1,7,9),true,(213219/1000000)⟩, ⟨areaIndex (2,7,8),true,(145821/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1787/15625)⟩, ⟨areaIndex (0,3,8),true,(91557/500000)⟩, ⟨areaIndex (4,5,8),true,(56923/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[291, 358, 19],⟨areaIndex (2,3,8),false,(100479/200000)⟩⟩, .regular ⟨.polynomial 42,[360, 359, 12],⟨areaIndex (2,4,5),true,(149923/500000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (3,4,5),false,(254343/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(350077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[340, 24, 64, 14, 389, 21, 27],⟨areaIndex (1,2,8),true,(76163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[340, 356, 9, 35, 341, 378],⟨areaIndex (0,4,7),false,(567301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[341, 357, 10, 36, 266, 297],⟨areaIndex (2,5,7),false,(609373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 42, 378, 67, 391, 34, 22],⟨areaIndex (1,3,8),true,(125261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[33, 37, 379, 21, 389, 8, 15],⟨areaIndex (1,8,9),true,(17697/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[34, 38, 380, 22, 389, 35, 23],⟨areaIndex (2,3,8),true,(56153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[337, 364, 11, 25, 337],⟨areaIndex (1,3,7),false,(450449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[338, 31, 374, 3, 396, 17, 350],⟨areaIndex (0,2,8),false,(512681/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(512681/1000000)⟩, ⟨areaIndex (1,3,7),false,(450449/1000000)⟩, ⟨areaIndex (2,3,8),true,(56153/200000)⟩,
   ⟨areaIndex (1,8,9),true,(17697/100000)⟩, ⟨areaIndex (1,3,8),true,(125261/500000)⟩, ⟨areaIndex (2,5,7),false,(609373/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(567301/1000000)⟩, ⟨areaIndex (1,2,8),true,(76163/500000)⟩, ⟨areaIndex (2,3,4),false,(350077/500000)⟩,
   ⟨areaIndex (3,4,5),false,(254343/1000000)⟩, ⟨areaIndex (2,4,5),true,(149923/500000)⟩, ⟨areaIndex (2,3,8),false,(100479/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[339, 32, 375, 4, 396, 348],⟨areaIndex (0,3,8),false,(198643/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[340, 33, 376, 5, 394, 347, 346],⟨areaIndex (0,8,9),false,(106017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[341, 34, 377, 6, 345, 344],⟨areaIndex (1,2,8),false,(495957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[342, 35, 378, 7, 340, 338],⟨areaIndex (1,8,9),false,(278697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[342, 35, 28, 8, 384, 377, 37],⟨areaIndex (2,8,9),true,(2437/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[308, 36, 375, 7, 35, 19],⟨areaIndex (1,5,8),true,(163817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[309, 37, 376, 8, 14, 15],⟨areaIndex (3,4,8),false,(490361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 54, 368, 373, 395, 29],⟨areaIndex (0,3,7),true,(3327/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 55, 369, 374, 47, 12],⟨areaIndex (1,3,7),true,(22871/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[335, 366, 369, 375, 40, 32, 364],⟨areaIndex (5,7,8),true,(125613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[27, 0, 371, 373, 383, 43, 5],⟨areaIndex (2,7,9),true,(29613/200000)⟩⟩, .regular ⟨.polynomial 0,[32, 372],⟨areaIndex (1,3,4),true,(357109/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(357109/500000)⟩, ⟨areaIndex (2,7,9),true,(29613/200000)⟩, ⟨areaIndex (5,7,8),true,(125613/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(22871/125000)⟩, ⟨areaIndex (0,3,7),true,(3327/20000)⟩, ⟨areaIndex (3,4,8),false,(490361/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(163817/1000000)⟩, ⟨areaIndex (2,8,9),true,(2437/15625)⟩, ⟨areaIndex (1,8,9),false,(278697/500000)⟩,
   ⟨areaIndex (1,2,8),false,(495957/1000000)⟩, ⟨areaIndex (0,8,9),false,(106017/200000)⟩, ⟨areaIndex (0,3,8),false,(198643/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 23,[32, 373],⟨areaIndex (2,3,5),true,(745671/1000000)⟩⟩, .regular ⟨.polynomial 43,[360, 5, 376],⟨areaIndex (0,5,7),false,(620787/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[21, 389, 385],⟨areaIndex (1,2,4),true,(169163/500000)⟩⟩, .regular ⟨.polynomial 44,[19, 9, 46],⟨areaIndex (1,3,5),true,(90743/125000)⟩⟩,
   .regular ⟨.polynomial 26,[386, 11, 371],⟨areaIndex (2,5,9),true,(21373/62500)⟩⟩, .regular ⟨.polynomial 28,[380, 378, 7],⟨areaIndex (3,5,8),true,(311613/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[415, 2, 412, 47, 324],⟨areaIndex (1,2,5),true,(65101/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 47, 399, 7, 354],⟨areaIndex (1,2,3),true,(130961/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 384, 8, 393, 28],⟨areaIndex (1,3,9),true,(147053/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 382, 23, 384, 38],⟨areaIndex (2,3,7),true,(90623/500000)⟩⟩,
   .regular ⟨.polynomial 9,[294, 4, 409, 392, 325],⟨areaIndex (0,5,8),true,(42587/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 5, 7, 393, 326],⟨areaIndex (1,5,8),true,(1639/10000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1639/10000)⟩, ⟨areaIndex (0,5,8),true,(42587/250000)⟩, ⟨areaIndex (2,3,7),true,(90623/500000)⟩,
   ⟨areaIndex (1,3,9),true,(147053/1000000)⟩, ⟨areaIndex (1,2,3),true,(130961/1000000)⟩, ⟨areaIndex (1,2,5),true,(65101/250000)⟩,
   ⟨areaIndex (3,5,8),true,(311613/1000000)⟩, ⟨areaIndex (2,5,9),true,(21373/62500)⟩, ⟨areaIndex (1,3,5),true,(90743/125000)⟩,
   ⟨areaIndex (1,2,4),true,(169163/500000)⟩, ⟨areaIndex (0,5,7),false,(620787/1000000)⟩, ⟨areaIndex (2,3,5),true,(745671/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 34,[395, 6, 394, 56, 35],⟨areaIndex (4,5,8),true,(113853/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 395, 386, 297, 408, 12, 30],⟨areaIndex (0,3,8),true,(733/4000)⟩⟩,
   .regular ⟨.polynomial 11,[418, 16, 13, 409, 298, 387, 373],⟨areaIndex (2,7,8),true,(4557/31250)⟩⟩, .regular ⟨.polynomial 38,[7, 384, 15, 16, 12, 387, 35],⟨areaIndex (1,7,9),true,(213373/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 2, 39],⟨areaIndex (0,2,3),false,(415913/500000)⟩⟩, .regular ⟨.polynomial 39,[376, 3, 6],⟨areaIndex (3,5,8),false,(526539/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 413, 20],⟨areaIndex (0,5,7),true,(388961/1000000)⟩⟩, .regular ⟨.polynomial 47,[35, 7, 13],⟨areaIndex (1,3,5),true,(145207/200000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 35, 387],⟨areaIndex (1,5,9),true,(43387/100000)⟩⟩, .regular ⟨.polynomial 41,[336, 403, 15],⟨areaIndex (2,3,8),false,(502387/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[405, 404, 9],⟨areaIndex (2,4,5),true,(299853/1000000)⟩⟩, .regular ⟨.polynomial 53,[23],⟨areaIndex (0,1,4),false,(142891/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(142891/500000)⟩, ⟨areaIndex (2,4,5),true,(299853/1000000)⟩, ⟨areaIndex (2,3,8),false,(502387/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(43387/100000)⟩, ⟨areaIndex (1,3,5),true,(145207/200000)⟩, ⟨areaIndex (0,5,7),true,(388961/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(526539/1000000)⟩, ⟨areaIndex (0,2,3),false,(415913/500000)⟩, ⟨areaIndex (1,7,9),true,(213373/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(4557/31250)⟩, ⟨areaIndex (0,3,8),true,(733/4000)⟩, ⟨areaIndex (4,5,8),true,(113853/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[23],⟨areaIndex (3,4,5),false,(254329/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(700147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[386, 70, 110, 12, 435, 18, 23],⟨areaIndex (1,2,8),true,(3811/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[386, 402, 8, 31, 387, 424],⟨areaIndex (0,4,7),false,(283577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[387, 403, 9, 32, 312, 343],⟨areaIndex (2,5,7),false,(609229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 88, 424, 113, 437, 29, 32],⟨areaIndex (1,3,8),true,(31321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[28, 32, 425, 19, 435, 9, 14],⟨areaIndex (1,8,9),true,(22137/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[29, 33, 426, 20, 435, 30, 21],⟨areaIndex (2,3,8),true,(56183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[383, 76, 419, 2, 441, 15, 395],⟨areaIndex (0,2,8),false,(512657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[383, 27, 21, 3, 425, 418, 28],⟨areaIndex (2,8,9),true,(78001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[349, 28, 416, 2, 27, 14],⟨areaIndex (1,5,8),true,(16391/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[350, 29, 417, 3, 9, 10],⟨areaIndex (3,4,8),false,(490279/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(490279/1000000)⟩, ⟨areaIndex (1,5,8),true,(16391/100000)⟩, ⟨areaIndex (2,8,9),true,(78001/500000)⟩,
   ⟨areaIndex (0,2,8),false,(512657/1000000)⟩, ⟨areaIndex (2,3,8),true,(56183/200000)⟩, ⟨areaIndex (1,8,9),true,(22137/125000)⟩,
   ⟨areaIndex (1,3,8),true,(31321/125000)⟩, ⟨areaIndex (2,5,7),false,(609229/1000000)⟩, ⟨areaIndex (0,4,7),false,(283577/500000)⟩,
   ⟨areaIndex (1,2,8),true,(3811/25000)⟩, ⟨areaIndex (2,3,4),false,(700147/1000000)⟩, ⟨areaIndex (3,4,5),false,(254329/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 95, 409, 414, 436, 22],⟨areaIndex (0,3,7),true,(166403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 96, 410, 415, 37, 7],⟨areaIndex (1,3,7),true,(5719/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[376, 407, 410, 416, 37, 15, 33],⟨areaIndex (2,5,7),true,(36631/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[377, 408, 411, 417, 33, 26, 406],⟨areaIndex (5,7,8),true,(25123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[22, 0, 413, 415, 425, 35, 6],⟨areaIndex (2,7,9),true,(148101/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 414],⟨areaIndex (2,3,5),true,(372837/500000)⟩⟩,
   .regular ⟨.polynomial 43,[401, 5, 417],⟨areaIndex (0,5,7),false,(310367/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 430, 426],⟨areaIndex (1,2,4),true,(8461/25000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 9, 38],⟨areaIndex (1,3,5),true,(726091/1000000)⟩⟩, .regular ⟨.polynomial 26,[427, 11, 412],⟨areaIndex (2,5,9),true,(171001/500000)⟩⟩,
   .regular ⟨.polynomial 28,[421, 419, 6],⟨areaIndex (3,5,8),true,(62323/200000)⟩⟩, .regular ⟨.polynomial 30,[456, 2, 453, 39, 365],⟨areaIndex (1,2,5),true,(65119/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(65119/250000)⟩, ⟨areaIndex (3,5,8),true,(62323/200000)⟩, ⟨areaIndex (2,5,9),true,(171001/500000)⟩,
   ⟨areaIndex (1,3,5),true,(726091/1000000)⟩, ⟨areaIndex (1,2,4),true,(8461/25000)⟩, ⟨areaIndex (0,5,7),false,(310367/500000)⟩,
   ⟨areaIndex (2,3,5),true,(372837/500000)⟩, ⟨areaIndex (2,7,9),true,(148101/1000000)⟩, ⟨areaIndex (5,7,8),true,(25123/200000)⟩,
   ⟨areaIndex (2,5,7),true,(36631/100000)⟩, ⟨areaIndex (1,3,7),true,(5719/31250)⟩, ⟨areaIndex (0,3,7),true,(166403/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 3,[4, 39, 440, 48, 395],⟨areaIndex (1,2,3),true,(26199/200000)⟩⟩, .regular ⟨.polynomial 5,[453, 425, 449, 434, 23],⟨areaIndex (0,3,9),true,(19417/100000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 426, 50, 435, 24],⟨areaIndex (1,3,9),true,(36767/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 424, 19, 426, 33],⟨areaIndex (2,3,7),true,(181321/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[336, 5, 451, 434, 367],⟨areaIndex (0,5,8),true,(170349/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 6, 8, 435, 368],⟨areaIndex (1,5,8),true,(163941/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[437, 7, 436, 98, 32],⟨areaIndex (4,5,8),true,(1779/15625)⟩⟩, .regular ⟨.polynomial 36,[18, 437, 428, 339, 450, 13, 26],⟨areaIndex (0,3,8),true,(183301/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[464, 438, 455, 29, 462, 24, 406],⟨areaIndex (0,2,8),true,(18441/125000)⟩⟩, .regular ⟨.polynomial 54,[15, 426, 11, 435, 442, 428, 374],⟨areaIndex (2,4,7),true,(17437/125000)⟩⟩,
   .regular ⟨.polynomial 11,[462, 18, 16, 453, 342, 431, 417],⟨areaIndex (2,7,8),true,(5833/40000)⟩⟩, .regular ⟨.polynomial 38,[10, 428, 59, 18, 15, 431, 33],⟨areaIndex (1,7,9),true,(26679/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(26679/125000)⟩, ⟨areaIndex (2,7,8),true,(5833/40000)⟩, ⟨areaIndex (2,4,7),true,(17437/125000)⟩,
   ⟨areaIndex (0,2,8),true,(18441/125000)⟩, ⟨areaIndex (0,3,8),true,(183301/1000000)⟩, ⟨areaIndex (4,5,8),true,(1779/15625)⟩,
   ⟨areaIndex (1,5,8),true,(163941/1000000)⟩, ⟨areaIndex (0,5,8),true,(170349/1000000)⟩, ⟨areaIndex (2,3,7),true,(181321/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(36767/250000)⟩, ⟨areaIndex (0,3,9),true,(19417/100000)⟩, ⟨areaIndex (1,2,3),true,(26199/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 12,[439, 19, 37, 432, 18, 429, 34],⟨areaIndex (5,7,9),true,(39637/250000)⟩⟩, .regular ⟨.polynomial 49,[28, 5, 39],⟨areaIndex (0,2,3),false,(831743/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[462, 421, 37],⟨areaIndex (0,4,5),false,(220233/500000)⟩⟩, .regular ⟨.polynomial 39,[422, 7, 10],⟨areaIndex (3,5,8),false,(526487/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 459, 24],⟨areaIndex (0,5,7),true,(97241/250000)⟩⟩, .regular ⟨.polynomial 47,[35, 11, 18],⟨areaIndex (1,3,5),true,(181531/250000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 35, 433],⟨areaIndex (1,5,9),true,(434037/1000000)⟩⟩, .regular ⟨.polynomial 41,[382, 449, 20],⟨areaIndex (2,3,8),false,(100477/200000)⟩⟩,
   .regular ⟨.polynomial 42,[451, 450, 13],⟨areaIndex (2,4,5),true,(18741/62500)⟩⟩, .regular ⟨.polynomial 16,[444, 441, 8],⟨areaIndex (3,5,9),true,(86137/250000)⟩⟩,
   .regular ⟨.polynomial 56,[1],⟨areaIndex (2,4,9),false,(43759/62500)⟩⟩, .regular ⟨.polynomial 20,[29],⟨areaIndex (3,4,5),false,(127163/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(127163/500000)⟩, ⟨areaIndex (2,4,9),false,(43759/62500)⟩, ⟨areaIndex (3,5,9),true,(86137/250000)⟩,
   ⟨areaIndex (2,4,5),true,(18741/62500)⟩, ⟨areaIndex (2,3,8),false,(100477/200000)⟩, ⟨areaIndex (1,5,9),true,(434037/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(181531/250000)⟩, ⟨areaIndex (0,5,7),true,(97241/250000)⟩, ⟨areaIndex (3,5,8),false,(526487/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(220233/500000)⟩, ⟨areaIndex (0,2,3),false,(831743/1000000)⟩, ⟨areaIndex (5,7,9),true,(39637/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,4),false,(43759/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[433, 117, 157, 17, 391, 49],⟨areaIndex (0,1,8),false,(23691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[434, 118, 158, 18, 483, 25, 30],⟨areaIndex (1,2,8),true,(30497/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[434, 450, 10, 38, 435, 472],⟨areaIndex (0,4,7),false,(283549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[435, 451, 11, 39, 360, 391],⟨areaIndex (2,5,7),false,(304587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[436, 30, 24, 21, 14, 5],⟨areaIndex (4,5,8),false,(156353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[2, 137, 473, 162, 486, 78, 40],⟨areaIndex (1,3,8),true,(125293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[36, 39, 474, 26, 484, 12, 19],⟨areaIndex (1,8,9),true,(35429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[37, 40, 475, 27, 484, 38, 28],⟨areaIndex (2,3,8),true,(280973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[432, 459, 106, 43, 436, 8],⟨areaIndex (2,3,7),false,(43757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[433, 126, 469, 3, 491, 20, 445],⟨areaIndex (0,2,8),false,(512649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[433, 36, 29, 4, 475, 468, 37],⟨areaIndex (2,8,9),true,(31203/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(31203/200000)⟩, ⟨areaIndex (0,2,8),false,(512649/1000000)⟩, ⟨areaIndex (2,3,7),false,(43757/100000)⟩,
   ⟨areaIndex (2,3,8),true,(280973/1000000)⟩, ⟨areaIndex (1,8,9),true,(35429/200000)⟩, ⟨areaIndex (1,3,8),true,(125293/500000)⟩,
   ⟨areaIndex (4,5,8),false,(156353/500000)⟩, ⟨areaIndex (2,5,7),false,(304587/500000)⟩, ⟨areaIndex (0,4,7),false,(283549/500000)⟩,
   ⟨areaIndex (1,2,8),true,(30497/200000)⟩, ⟨areaIndex (0,1,8),false,(23691/125000)⟩, ⟨areaIndex (2,3,4),false,(43759/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[11, 462, 26, 32, 439, 438],⟨areaIndex (1,2,7),false,(164127/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[400, 460, 46, 33, 494, 493, 491],⟨areaIndex (0,1,7),true,(116931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[401, 39, 468, 5, 38, 20],⟨areaIndex (1,5,8),true,(20493/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[402, 40, 469, 6, 14, 15],⟨areaIndex (3,4,8),false,(61281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 147, 461, 466, 488, 32],⟨areaIndex (0,3,7),true,(166423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 148, 462, 467, 89, 10],⟨areaIndex (1,3,7),true,(183023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 149, 463, 468, 18, 12],⟨areaIndex (4,5,7),false,(239401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[429, 460, 463, 469, 44, 36, 458],⟨areaIndex (5,7,8),true,(7851/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[28, 0, 465, 467, 50, 11],⟨areaIndex (2,3,7),true,(181349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[29, 1, 466, 468, 20, 24, 476],⟨areaIndex (2,4,7),false,(383399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[30, 2, 467, 469, 479, 48, 10],⟨areaIndex (2,7,9),true,(29623/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,5,9, true⟩,[31, 3, 468, 470, 412, 462],⟨areaIndex (5,7,9),false,(246313/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(246313/500000)⟩, ⟨areaIndex (2,7,9),true,(29623/200000)⟩, ⟨areaIndex (2,4,7),false,(383399/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(181349/1000000)⟩, ⟨areaIndex (5,7,8),true,(7851/62500)⟩, ⟨areaIndex (4,5,7),false,(239401/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(183023/1000000)⟩, ⟨areaIndex (0,3,7),true,(166423/1000000)⟩, ⟨areaIndex (3,4,8),false,(61281/125000)⟩,
   ⟨areaIndex (1,5,8),true,(20493/125000)⟩, ⟨areaIndex (0,1,7),true,(116931/1000000)⟩, ⟨areaIndex (1,2,7),false,(164127/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 23,[37, 469],⟨areaIndex (2,3,5),true,(29827/40000)⟩⟩, .regular ⟨.polynomial 43,[456, 8, 472],⟨areaIndex (0,5,7),false,(310357/500000)⟩⟩,
   .regular ⟨.polynomial 57,[45, 493, 6],⟨areaIndex (0,5,7),true,(77793/200000)⟩⟩, .regular ⟨.polynomial 24,[24, 486, 482],⟨areaIndex (1,2,4),true,(67697/200000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 13, 53],⟨areaIndex (1,3,5),true,(145229/200000)⟩⟩, .regular ⟨.polynomial 58,[8, 43, 479],⟨areaIndex (2,3,4),true,(82769/200000)⟩⟩,
   .regular ⟨.polynomial 26,[484, 18, 469],⟨areaIndex (2,5,9),true,(68403/200000)⟩⟩, .regular ⟨.polynomial 28,[478, 476, 11],⟨areaIndex (3,5,8),true,(4869/15625)⟩⟩,
   .regular ⟨.polynomial 59,[422, 461, 511, 54, 504],⟨areaIndex (0,1,9),false,(356451/1000000)⟩⟩, .regular ⟨.polynomial 30,[514, 4, 511, 56, 423],⟨areaIndex (1,2,5),true,(260503/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 55, 498, 106, 453],⟨areaIndex (1,2,3),true,(131009/1000000)⟩⟩, .regular ⟨.polynomial 60,[5, 4, 492, 38, 422],⟨areaIndex (2,4,9),true,(467/2500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(467/2500)⟩, ⟨areaIndex (1,2,3),true,(131009/1000000)⟩, ⟨areaIndex (1,2,5),true,(260503/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(356451/1000000)⟩, ⟨areaIndex (3,5,8),true,(4869/15625)⟩, ⟨areaIndex (2,5,9),true,(68403/200000)⟩,
   ⟨areaIndex (2,3,4),true,(82769/200000)⟩, ⟨areaIndex (1,3,5),true,(145229/200000)⟩, ⟨areaIndex (1,2,4),true,(67697/200000)⟩,
   ⟨areaIndex (0,5,7),true,(77793/200000)⟩, ⟨areaIndex (0,5,7),false,(310357/500000)⟩, ⟨areaIndex (2,3,5),true,(29827/40000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 5,[512, 484, 508, 493, 35],⟨areaIndex (0,3,9),true,(194171/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 485, 109, 494, 36],⟨areaIndex (1,3,9),true,(5883/40000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 6, 9, 492, 425],⟨areaIndex (1,5,8),true,(40989/250000)⟩⟩, .regular ⟨.polynomial 61,[42, 41, 8, 490, 426],⟨areaIndex (4,5,9),true,(148977/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[42, 55, 9, 56, 497, 59, 427],⟨areaIndex (0,8,9),true,(142629/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 495, 486, 397, 508, 16, 36],⟨areaIndex (0,3,8),true,(183321/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[522, 496, 513, 39, 520, 33, 464],⟨areaIndex (0,2,8),true,(29513/200000)⟩⟩, .regular ⟨.polynomial 54,[432, 21, 12, 493, 500, 486, 18],⟨areaIndex (4,7,9),false,(350463/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 485, 13, 494, 501, 487, 433],⟨areaIndex (2,4,7),true,(69749/500000)⟩⟩, .regular ⟨.polynomial 63,[47, 500, 14, 161, 502, 62, 432],⟨areaIndex (4,8,9),true,(10089/62500)⟩⟩,
   .regular ⟨.polynomial 11,[522, 26, 21, 513, 402, 491, 477],⟨areaIndex (2,7,8),true,(72913/500000)⟩⟩, .regular ⟨.polynomial 46,[523, 488, 519, 24, 522, 491, 46],⟨areaIndex (0,7,9),true,(229407/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(229407/1000000)⟩, ⟨areaIndex (2,7,8),true,(72913/500000)⟩, ⟨areaIndex (4,8,9),true,(10089/62500)⟩,
   ⟨areaIndex (2,4,7),true,(69749/500000)⟩, ⟨areaIndex (4,7,9),false,(350463/1000000)⟩, ⟨areaIndex (0,2,8),true,(29513/200000)⟩,
   ⟨areaIndex (0,3,8),true,(183321/1000000)⟩, ⟨areaIndex (0,8,9),true,(142629/1000000)⟩, ⟨areaIndex (4,5,9),true,(148977/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(40989/250000)⟩, ⟨areaIndex (1,3,9),true,(5883/40000)⟩, ⟨areaIndex (0,3,9),true,(194171/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 38,[13, 489, 120, 25, 20, 492, 47],⟨areaIndex (1,7,9),true,(42691/200000)⟩⟩, .regular ⟨.polynomial 12,[500, 26, 52, 493, 24, 490, 48],⟨areaIndex (5,7,9),true,(158551/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[39, 8, 54],⟨areaIndex (0,2,3),false,(831713/1000000)⟩⟩, .regular ⟨.polynomial 55,[523, 482, 51],⟨areaIndex (0,4,5),false,(440463/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[484, 10, 168],⟨areaIndex (0,4,8),false,(17113/50000)⟩⟩, .regular ⟨.polynomial 13,[484, 26, 500],⟨areaIndex (0,3,7),false,(99543/250000)⟩⟩,
   .regular ⟨.polynomial 39,[485, 12, 22],⟨areaIndex (0,5,8),false,(963/2500)⟩⟩, .regular ⟨.polynomial 39,[486, 13, 74],⟨areaIndex (3,5,8),false,(526467/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[212, 15, 10],⟨areaIndex (0,4,9),true,(208943/500000)⟩⟩, .regular ⟨.polynomial 66,[76, 16, 496],⟨areaIndex (0,5,9),true,(202989/500000)⟩⟩,
   .regular ⟨.polynomial 47,[51, 19, 26],⟨areaIndex (1,3,5),true,(363079/500000)⟩⟩, .regular ⟨.polynomial 67,[518, 51, 13],⟨areaIndex (1,4,9),true,(431569/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(431569/1000000)⟩, ⟨areaIndex (1,3,5),true,(363079/500000)⟩, ⟨areaIndex (0,5,9),true,(202989/500000)⟩,
   ⟨areaIndex (0,4,9),true,(208943/500000)⟩, ⟨areaIndex (3,5,8),false,(526467/1000000)⟩, ⟨areaIndex (0,5,8),false,(963/2500)⟩,
   ⟨areaIndex (0,3,7),false,(99543/250000)⟩, ⟨areaIndex (0,4,8),false,(17113/50000)⟩, ⟨areaIndex (0,4,5),false,(440463/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(831713/1000000)⟩, ⟨areaIndex (5,7,9),true,(158551/1000000)⟩, ⟨areaIndex (1,7,9),true,(42691/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 68,[21, 165, 40],⟨areaIndex (1,5,7),true,(20197/50000)⟩⟩, .regular ⟨.polynomial 40,[22, 53, 500],⟨areaIndex (1,5,9),true,(434101/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[41, 17, 512],⟨areaIndex (2,3,4),true,(413847/1000000)⟩⟩, .regular ⟨.polynomial 41,[450, 517, 31],⟨areaIndex (2,3,8),false,(31399/62500)⟩⟩,
   .regular ⟨.polynomial 70,[511, 8, 509],⟨areaIndex (5,7,8),false,(340467/1000000)⟩⟩, .regular ⟨.polynomial 16,[512, 509, 15],⟨areaIndex (3,5,9),true,(344551/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41],⟨areaIndex (3,4,5),false,(10173/40000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(586153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[503, 523, 224, 25, 20, 45, 509],⟨areaIndex (7,8,9),true,(115591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[501, 519, 189, 52, 459, 117],⟨areaIndex (0,1,7),false,(133807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[502, 186, 226, 28, 551, 35, 42],⟨areaIndex (1,2,8),true,(152503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[502, 518, 44, 54, 503, 540],⟨areaIndex (0,4,7),false,(567077/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(567077/1000000)⟩, ⟨areaIndex (1,2,8),true,(152503/1000000)⟩, ⟨areaIndex (0,1,7),false,(133807/500000)⟩,
   ⟨areaIndex (7,8,9),true,(115591/1000000)⟩, ⟨areaIndex (2,4,5),false,(586153/1000000)⟩, ⟨areaIndex (3,4,5),false,(10173/40000)⟩,
   ⟨areaIndex (3,5,9),true,(344551/1000000)⟩, ⟨areaIndex (5,7,8),false,(340467/1000000)⟩, ⟨areaIndex (2,3,8),false,(31399/62500)⟩,
   ⟨areaIndex (2,3,4),true,(413847/1000000)⟩, ⟨areaIndex (1,5,9),true,(434101/1000000)⟩, ⟨areaIndex (1,5,7),true,(20197/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[503, 519, 45, 55, 551, 495, 532],⟨areaIndex (1,4,7),false,(571003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[504, 520, 46, 56, 551, 495],⟨areaIndex (1,5,7),false,(86061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[505, 521, 47, 57, 430, 461],⟨areaIndex (2,5,7),false,(609153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[506, 43, 94, 33, 554, 498, 535],⟨areaIndex (1,4,8),false,(76903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[507, 44, 95, 34, 554, 498],⟨areaIndex (1,5,8),false,(400431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[508, 45, 96, 35, 433, 464],⟨areaIndex (2,5,8),false,(14737/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[509, 46, 97, 36, 26, 11],⟨areaIndex (4,5,8),false,(156347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[7, 210, 546, 235, 559, 151, 61],⟨areaIndex (1,3,8),true,(7831/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[54, 60, 547, 99, 557, 18, 31],⟨areaIndex (1,8,9),true,(44291/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[55, 61, 548, 100, 557, 56, 60],⟨areaIndex (2,3,8),true,(140497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,7, true⟩,[56, 62, 549, 101, 28, 529],⟨areaIndex (3,7,8),false,(215307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[506, 199, 542, 3, 564, 32, 518],⟨areaIndex (0,2,8),false,(102529/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(102529/200000)⟩, ⟨areaIndex (3,7,8),false,(215307/1000000)⟩, ⟨areaIndex (2,3,8),true,(140497/500000)⟩,
   ⟨areaIndex (1,8,9),true,(44291/250000)⟩, ⟨areaIndex (1,3,8),true,(7831/31250)⟩, ⟨areaIndex (4,5,8),false,(156347/500000)⟩,
   ⟨areaIndex (2,5,8),false,(14737/50000)⟩, ⟨areaIndex (1,5,8),false,(400431/1000000)⟩, ⟨areaIndex (1,4,8),false,(76903/250000)⟩,
   ⟨areaIndex (2,5,7),false,(609153/1000000)⟩, ⟨areaIndex (1,5,7),false,(86061/125000)⟩, ⟨areaIndex (1,4,7),false,(571003/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[507, 200, 543, 4, 503, 532],⟨areaIndex (4,8,9),false,(253047/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[507, 53, 46, 5, 549, 542, 54],⟨areaIndex (2,8,9),true,(7801/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[85, 536, 41, 65, 35, 521],⟨areaIndex (0,2,7),false,(726277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[86, 537, 42, 66, 560, 517, 516],⟨areaIndex (0,7,9),false,(366173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[87, 538, 43, 67, 552, 509, 507],⟨areaIndex (1,7,9),false,(720341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[476, 57, 543, 7, 55, 30],⟨areaIndex (1,5,8),true,(163957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[477, 58, 544, 8, 27, 22],⟨areaIndex (2,4,8),false,(141117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[478, 59, 545, 9, 506, 504],⟨areaIndex (2,8,9),false,(248907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[479, 60, 546, 10, 91, 25],⟨areaIndex (3,4,8),false,(490237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[480, 61, 547, 11, 508, 482],⟨areaIndex (3,8,9),false,(117271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[481, 62, 548, 12, 72, 544, 75],⟨areaIndex (4,7,8),false,(14497/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[482, 63, 549, 13, 508, 29],⟨areaIndex (5,8,9),false,(445219/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(445219/1000000)⟩, ⟨areaIndex (4,7,8),false,(14497/50000)⟩, ⟨areaIndex (3,8,9),false,(117271/200000)⟩,
   ⟨areaIndex (3,4,8),false,(490237/1000000)⟩, ⟨areaIndex (2,8,9),false,(248907/500000)⟩, ⟨areaIndex (2,4,8),false,(141117/500000)⟩,
   ⟨areaIndex (1,5,8),true,(163957/1000000)⟩, ⟨areaIndex (1,7,9),false,(720341/1000000)⟩, ⟨areaIndex (0,7,9),false,(366173/500000)⟩,
   ⟨areaIndex (0,2,7),false,(726277/1000000)⟩, ⟨areaIndex (2,8,9),true,(7801/50000)⟩, ⟨areaIndex (4,8,9),false,(253047/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[28, 113, 550, 551, 553, 544, 30],⟨areaIndex (3,8,9),true,(81211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[22, 77, 50, 551, 509, 73],⟨areaIndex (7,8,9),false,(414179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[5, 229, 543, 548, 574, 573, 55],⟨areaIndex (0,2,7),true,(42987/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[6, 230, 544, 549, 571, 57],⟨areaIndex (0,3,7),true,(166431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[7, 231, 545, 550, 183, 256],⟨areaIndex (0,7,8),false,(112479/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[8, 232, 546, 551, 66, 73, 30],⟨areaIndex (1,2,7),true,(34889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[9, 233, 547, 552, 174, 22],⟨areaIndex (1,3,7),true,(45757/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[10, 234, 548, 553, 10],⟨areaIndex (3,4,7),false,(1399/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[11, 235, 549, 554, 555, 48],⟨areaIndex (3,5,7),false,(70709/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[12, 236, 550, 555, 38, 26],⟨areaIndex (4,5,7),false,(239393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[516, 547, 550, 556, 81, 109, 75],⟨areaIndex (2,5,7),true,(366319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[51, 87, 552, 554, 82, 25],⟨areaIndex (2,3,7),true,(2267/12500)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2267/12500)⟩, ⟨areaIndex (2,5,7),true,(366319/1000000)⟩, ⟨areaIndex (4,5,7),false,(239393/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(70709/250000)⟩, ⟨areaIndex (3,4,7),false,(1399/5000)⟩, ⟨areaIndex (1,3,7),true,(45757/250000)⟩,
   ⟨areaIndex (1,2,7),true,(34889/200000)⟩, ⟨areaIndex (0,7,8),false,(112479/500000)⟩, ⟨areaIndex (0,3,7),true,(166431/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(42987/200000)⟩, ⟨areaIndex (7,8,9),false,(414179/1000000)⟩, ⟨areaIndex (3,8,9),true,(81211/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[52, 88, 553, 555, 107, 111, 563],⟨areaIndex (2,4,7),false,(383387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[53, 89, 554, 556, 566, 78, 23],⟨areaIndex (2,7,9),true,(3703/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,5,9, true⟩,[54, 90, 555, 557, 499, 549],⟨areaIndex (5,7,9),false,(98523/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(98523/200000)⟩, ⟨areaIndex (2,7,9),true,(3703/25000)⟩, ⟨areaIndex (2,4,7),false,(383387/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(10936444731/50000000000)⟩, ⟨areaIndex (0,1,3),true,(3806388951/25000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(22603845723/200000000000)⟩, ⟨areaIndex (0,1,4),false,(142891/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(292855905243/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(116931/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(133807/500000)⟩, ⟨areaIndex (0,1,8),true,(3963/40000)⟩, ⟨areaIndex (0,1,8),false,(23691/125000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(356451/1000000)⟩, ⟨areaIndex (0,2,3),true,(15995997191/62500000000)⟩,
   ⟨areaIndex (0,2,3),false,(831713/1000000)⟩, ⟨areaIndex (0,2,4),true,(18292655591/50000000000)⟩, ⟨areaIndex (0,2,4),false,(839258289083/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(144353/500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(42987/200000)⟩,
   ⟨areaIndex (0,2,7),false,(726277/1000000)⟩, ⟨areaIndex (0,2,8),true,(29513/200000)⟩, ⟨areaIndex (0,2,8),false,(102529/200000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(69132740919/125000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(518135919/625000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(166431/1000000)⟩, ⟨areaIndex (0,3,7),false,(99543/250000)⟩, ⟨areaIndex (0,3,8),true,(183321/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(198643/500000)⟩, ⟨areaIndex (0,3,9),true,(194171/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(440463/1000000)⟩, ⟨areaIndex (0,4,7),true,(32427/100000)⟩,
   ⟨areaIndex (0,4,7),false,(567077/1000000)⟩, ⟨areaIndex (0,4,8),true,(113833/1000000)⟩, ⟨areaIndex (0,4,8),false,(17113/50000)⟩,
   ⟨areaIndex (0,4,9),true,(208943/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(77793/200000)⟩,
   ⟨areaIndex (0,5,7),false,(310357/500000)⟩, ⟨areaIndex (0,5,8),true,(170349/1000000)⟩, ⟨areaIndex (0,5,8),false,(963/2500)⟩,
   ⟨areaIndex (0,5,9),true,(202989/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(112479/500000)⟩, ⟨areaIndex (0,7,9),true,(229407/1000000)⟩, ⟨areaIndex (0,7,9),false,(366173/500000)⟩,
   ⟨areaIndex (0,8,9),true,(142629/1000000)⟩, ⟨areaIndex (0,8,9),false,(106017/200000)⟩, ⟨areaIndex (1,2,3),true,(131009/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(67697/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(260503/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(34889/200000)⟩,
   ⟨areaIndex (1,2,7),false,(164127/250000)⟩, ⟨areaIndex (1,2,8),true,(152503/1000000)⟩, ⟨areaIndex (1,2,8),false,(495957/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(114342894163/250000000000)⟩, ⟨areaIndex (1,3,4),true,(357109/500000)⟩,
   ⟨areaIndex (1,3,4),false,(34730151993/40000000000)⟩, ⟨areaIndex (1,3,5),true,(363079/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(45757/250000)⟩, ⟨areaIndex (1,3,7),false,(450449/1000000)⟩, ⟨areaIndex (1,3,8),true,(7831/31250)⟩,
   ⟨areaIndex (1,3,8),false,(471817/1000000)⟩, ⟨areaIndex (1,3,9),true,(5883/40000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(31085219723/200000000000)⟩, ⟨areaIndex (1,4,5),false,(264259/500000)⟩, ⟨areaIndex (1,4,7),true,(64961/200000)⟩,
   ⟨areaIndex (1,4,7),false,(571003/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(76903/250000)⟩,
   ⟨areaIndex (1,4,9),true,(431569/1000000)⟩, ⟨areaIndex (1,4,9),false,(177396154277/200000000000)⟩, ⟨areaIndex (1,5,7),true,(20197/50000)⟩,
   ⟨areaIndex (1,5,7),false,(86061/125000)⟩, ⟨areaIndex (1,5,8),true,(163957/1000000)⟩, ⟨areaIndex (1,5,8),false,(400431/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(434101/1000000)⟩, ⟨areaIndex (1,5,9),false,(95661072277/100000000000)⟩, ⟨areaIndex (1,7,8),true,(1787/15625)⟩,
   ⟨areaIndex (1,7,8),false,(67101/250000)⟩, ⟨areaIndex (1,7,9),true,(42691/200000)⟩, ⟨areaIndex (1,7,9),false,(720341/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(44291/250000)⟩, ⟨areaIndex (1,8,9),false,(278697/500000)⟩, ⟨areaIndex (2,3,4),true,(413847/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(43759/62500)⟩, ⟨areaIndex (2,3,5),true,(29827/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(2267/12500)⟩, ⟨areaIndex (2,3,7),false,(43757/100000)⟩, ⟨areaIndex (2,3,8),true,(140497/500000)⟩,
   ⟨areaIndex (2,3,8),false,(31399/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(218824873137/500000000000)⟩,
   ⟨areaIndex (2,4,5),true,(18741/62500)⟩, ⟨areaIndex (2,4,5),false,(586153/1000000)⟩, ⟨areaIndex (2,4,7),true,(69749/500000)⟩,
   ⟨areaIndex (2,4,7),false,(383387/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(141117/500000)⟩,
   ⟨areaIndex (2,4,9),true,(467/2500)⟩, ⟨areaIndex (2,4,9),false,(43759/62500)⟩, ⟨areaIndex (2,5,7),true,(366319/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(609153/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(14737/50000)⟩,
   ⟨areaIndex (2,5,9),true,(68403/200000)⟩, ⟨areaIndex (2,5,9),false,(204433151257/250000000000)⟩, ⟨areaIndex (2,7,8),true,(72913/500000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(3703/25000)⟩, ⟨areaIndex (2,7,9),false,(476923701589/1000000000000)⟩,
   ⟨areaIndex (2,8,9),true,(7801/50000)⟩, ⟨areaIndex (2,8,9),false,(248907/500000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(10173/40000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(1399/5000)⟩,
   ⟨areaIndex (3,4,8),true,(303437/1000000)⟩, ⟨areaIndex (3,4,8),false,(490237/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(1707031371/2500000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(70709/250000)⟩,
   ⟨areaIndex (3,5,8),true,(4869/15625)⟩, ⟨areaIndex (3,5,8),false,(526467/1000000)⟩, ⟨areaIndex (3,5,9),true,(344551/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(215307/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(417408518319/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(81211/500000)⟩,
   ⟨areaIndex (3,8,9),false,(117271/200000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(239393/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1779/15625)⟩, ⟨areaIndex (4,5,8),false,(156347/500000)⟩, ⟨areaIndex (4,5,9),true,(148977/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(138232123/250000000)⟩, ⟨areaIndex (4,7,8),true,(117437/1000000)⟩, ⟨areaIndex (4,7,8),false,(14497/50000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(350463/1000000)⟩, ⟨areaIndex (4,8,9),true,(10089/62500)⟩,
   ⟨areaIndex (4,8,9),false,(253047/500000)⟩, ⟨areaIndex (5,7,8),true,(7851/62500)⟩, ⟨areaIndex (5,7,8),false,(340467/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(158551/1000000)⟩, ⟨areaIndex (5,7,9),false,(98523/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(445219/1000000)⟩, ⟨areaIndex (7,8,9),true,(115591/1000000)⟩, ⟨areaIndex (7,8,9),false,(414179/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmpStage2
