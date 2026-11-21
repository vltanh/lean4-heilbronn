module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmLp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlpStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(285273/1000000)), ((21139/200000),(136157/500000)), ((313789/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((66793/200000),(458097/1000000)), ((83459/100000),(1)), ((118337/1000000),(28443/125000)), ((120187/200000),(380137/500000)), ((76277/125000),(832541/1000000)), ((212863/1000000),(1639/4000)), ((9103/25000),(527329/1000000)), ((17897/31250),(778833/1000000)), ((890793/1000000),(1)), ((119863/1000000),(216517/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) false, Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,8,9) false, Bracket.fact (6,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,6,9),false,(103057973563/200000000000)⟩, ⟨areaIndex (4,5,9),false,(492824294519/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(270098449313/1000000000000)⟩,
   ⟨areaIndex (2,8,9),false,(202070407549/500000000000)⟩, ⟨areaIndex (2,4,9),false,(249783205921/500000000000)⟩, ⟨areaIndex (2,4,6),false,(2543780231/5000000000)⟩,
   ⟨areaIndex (2,4,5),false,(1320362067/2500000000)⟩, ⟨areaIndex (2,3,8),false,(561565239359/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(638728991/1000000000)⟩,
   ⟨areaIndex (1,6,9),false,(169600382881/250000000000)⟩, ⟨areaIndex (1,5,9),false,(94007452863/100000000000)⟩, ⟨areaIndex (1,5,6),false,(20220616043/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(86694387299/100000000000)⟩, ⟨areaIndex (1,4,5),false,(458097/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(65897/100000)⟩,
   ⟨areaIndex (0,7,9),false,(289887/1000000)⟩, ⟨areaIndex (0,6,9),false,(640411/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(25033736691/125000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,6),false,(94608792849/500000000000)⟩,
   ⟨areaIndex (0,4,5),false,(403188119289/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(86175075417/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(9376942807/25000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(1328668843/6250000000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(386179176947/500000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(99346247/488281250)⟩,
   ⟨areaIndex (1,2,6),true,(667158037/3125000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(20537251063/125000000000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(379115310763/1000000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(543818138651/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(106247542111/250000000000)⟩, ⟨areaIndex (0,1,9),true,(106773121359/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(13305612701/100000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (103057973563/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (492824294519/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (270098449313/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (202070407549/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (249783205921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (2543780231/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (1320362067/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (561565239359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (638728991/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (169600382881/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94007452863/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,6) false false
      [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5])] (20220616043/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (86694387299/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (65897/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (289887/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (640411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (25033736691/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,6) true false
      [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6])] (94608792849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (403188119289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (86175075417/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9376942807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,6,7) false true
      [((1),[6, 9]), ((-1),[1, 9]), ((-1),[7, 8]), ((1),[1, 7])] (1328668843/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (386179176947/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (99346247/488281250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (667158037/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,6,7) false true
      [((1),[6, 9]), ((-1),[0, 6]), ((-1),[7, 8]), ((1),[0, 8])] (20537251063/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (379115310763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (543818138651/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (106247542111/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (106773121359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (13305612701/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,6,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,5) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,5,7) 6

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,4,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,6,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,2,4,6,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 1 2 5 6

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 1 5 6 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 2 5 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 5 0 2 4 6

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 6 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 3 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 7 0 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 0 5 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 6 1 2 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 0 1 4 6

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 0 4 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 9 1 2 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 5 9 1 4 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 4 6 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,6,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,5,6)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,4,5,6)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,5,6,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,6,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (4,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (4,6,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[(2,6,9),(2,8,9)]), ((1023/1000),[(2,6,9)]), ((-1023/1000),[(2,6,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,5,7) 6

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,5,8) 6

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,8) 6

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,4,6) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,5,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,6,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (3,5,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (4,6,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (4,6,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,0,1,6,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,2,6,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨6,1,4,5,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 9 2 4 6 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 4 0 5 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 4 0 5 8 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 4 1 5 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 6 0 5 8 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 4 8 0 1 5 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 8 0 2 4 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 5 8 2 3 4 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,4,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,3,4,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,4,6,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (4,5,7,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((-1),[(4,6,7),(1,4,7)]), ((-1023/1000),[(4,6,7)]), ((1023/1000),[(1,4,6)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms74 : SignedPoly := [((-1),[(1,4,7),(4,6,7)]), ((1023/1000),[(1,4,7)]), ((-1023/1000),[(1,6,7)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 0) (d := 6) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .fan (0,4,7) 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (1,4,5) 6

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,0,4,6,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 1 4 2 5 8 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 1 7 0 4 6 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,4,7,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,4,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (4,5,7) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨5,1,4,6,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 6 1 2 5 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,2,5,6)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,5,6,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,6,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (3,5,7,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (0,2,4) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (1,5,9) 6

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 2 7 1 5 8 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 4 8 0 1 6 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,2,4,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (0,8,9) 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (2,8,9) 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 8 0 1 6 7

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (2,7,8,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hs,
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 70, 29],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[72, 71, 28],⟨areaIndex (0,6,9),true,(175149/500000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 66, 53],⟨areaIndex (1,2,4),true,(389461/1000000)⟩⟩, .regular ⟨.polynomial 3,[72, 65, 52],⟨areaIndex (1,2,5),true,(39949/100000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 63, 36],⟨areaIndex (1,5,7),true,(398587/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 57, 51],⟨areaIndex (4,7,9),false,(313567/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[87, 58, 86, 61, 14],⟨areaIndex (0,2,7),true,(7053/50000)⟩⟩, .regular ⟨.polynomial 7,[73, 56, 69, 63, 21],⟨areaIndex (3,5,6),true,(87881/500000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 56, 68, 57, 22],⟨areaIndex (5,6,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 36, 55, 45, 3],⟨areaIndex (2,6,7),true,(11033/100000)⟩⟩,
   .regular ⟨.polynomial 10,[92, 60, 85, 77, 22],⟨areaIndex (0,2,9),true,(108809/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 39, 83, 56, 28],⟨areaIndex (2,5,9),true,(309187/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(309187/1000000)⟩, ⟨areaIndex (0,2,9),true,(108809/1000000)⟩, ⟨areaIndex (2,6,7),true,(11033/100000)⟩,
   ⟨areaIndex (5,6,9),true,(116627/1000000)⟩, ⟨areaIndex (3,5,6),true,(87881/500000)⟩, ⟨areaIndex (0,2,7),true,(7053/50000)⟩,
   ⟨areaIndex (4,7,9),false,(313567/1000000)⟩, ⟨areaIndex (1,5,7),true,(398587/1000000)⟩, ⟨areaIndex (1,2,5),true,(39949/100000)⟩,
   ⟨areaIndex (1,2,4),true,(389461/1000000)⟩, ⟨areaIndex (0,6,9),true,(175149/500000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[87, 39, 82, 46, 31],⟨areaIndex (4,7,9),true,(70649/500000)⟩⟩, .regular ⟨.polynomial 13,[85, 40, 83, 4, 32],⟨areaIndex (5,7,9),true,(58859/500000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 92, 63, 101, 76, 94, 38],⟨areaIndex (1,2,6),true,(9931/40000)⟩⟩, .regular ⟨.polynomial 15,[77, 91, 46, 102, 76, 93, 39],⟨areaIndex (1,6,8),true,(116497/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 96, 61, 95, 4, 92, 38],⟨areaIndex (2,5,8),true,(7143/40000)⟩⟩, .regular ⟨.polynomial 17,[97, 79, 70, 103, 95, 13, 30],⟨areaIndex (0,2,6),true,(49629/200000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 98, 88, 71, 16, 70, 22],⟨areaIndex (0,6,7),true,(54597/250000)⟩⟩, .regular ⟨.polynomial 19,[61, 70, 49, 76, 60, 71, 25],⟨areaIndex (3,7,8),true,(131551/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[93, 66, 48, 13, 92, 67, 37],⟨areaIndex (2,5,7),true,(78613/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 97, 91, 59, 93, 54, 20],⟨areaIndex (4,8,9),true,(121213/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 84, 85, 71, 89, 62, 37],⟨areaIndex (5,6,9),true,(63887/500000)⟩⟩, .regular ⟨.polynomial 23,[110, 0, 101, 83, 108, 60, 43],⟨areaIndex (1,4,6),true,(7633/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(7633/62500)⟩, ⟨areaIndex (5,6,9),true,(63887/500000)⟩, ⟨areaIndex (4,8,9),true,(121213/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(78613/500000)⟩, ⟨areaIndex (3,7,8),true,(131551/1000000)⟩, ⟨areaIndex (0,6,7),true,(54597/250000)⟩,
   ⟨areaIndex (0,2,6),true,(49629/200000)⟩, ⟨areaIndex (2,5,8),true,(7143/40000)⟩, ⟨areaIndex (1,6,8),true,(116497/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(9931/40000)⟩, ⟨areaIndex (5,7,9),true,(58859/500000)⟩, ⟨areaIndex (4,7,9),true,(70649/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[101, 52, 57, 96, 100, 10, 25],⟨areaIndex (0,7,8),true,(2809/12500)⟩⟩, .regular ⟨.polynomial 25,[22, 53, 76, 85, 89, 13, 26],⟨areaIndex (1,2,8),true,(65701/250000)⟩⟩,
   .regular ⟨.polynomial 26,[91, 54, 59, 86, 90, 12, 27],⟨areaIndex (1,7,8),true,(205827/1000000)⟩⟩, .regular ⟨.polynomial 27,[63, 55, 60, 4, 62, 13, 28],⟨areaIndex (6,7,8),true,(3959/40000)⟩⟩,
   .regular ⟨.polynomial 28,[104, 3, 61],⟨areaIndex (0,4,7),true,(2567/6250)⟩⟩, .regular ⟨.polynomial 29,[10, 99, 56],⟨areaIndex (0,6,9),true,(101097/250000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 100, 56],⟨areaIndex (0,8,9),true,(2567/6250)⟩⟩, .regular ⟨.polynomial 31,[5, 95, 82],⟨areaIndex (1,2,4),true,(112201/250000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 94, 81],⟨areaIndex (1,2,5),true,(17371/40000)⟩⟩, .regular ⟨.polynomial 33,[9, 95, 73],⟨areaIndex (1,4,5),true,(9629/31250)⟩⟩,
   .regular ⟨.polynomial 34,[98, 7, 67],⟨areaIndex (1,4,7),true,(391827/1000000)⟩⟩, .regular ⟨.polynomial 35,[97, 19, 66],⟨areaIndex (1,5,8),true,(302497/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(302497/1000000)⟩, ⟨areaIndex (1,4,7),true,(391827/1000000)⟩, ⟨areaIndex (1,4,5),true,(9629/31250)⟩,
   ⟨areaIndex (1,2,5),true,(17371/40000)⟩, ⟨areaIndex (1,2,4),true,(112201/250000)⟩, ⟨areaIndex (0,8,9),true,(2567/6250)⟩,
   ⟨areaIndex (0,6,9),true,(101097/250000)⟩, ⟨areaIndex (0,4,7),true,(2567/6250)⟩, ⟨areaIndex (6,7,8),true,(3959/40000)⟩,
   ⟨areaIndex (1,7,8),true,(205827/1000000)⟩, ⟨areaIndex (1,2,8),true,(65701/250000)⟩, ⟨areaIndex (0,7,8),true,(2809/12500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[9, 94, 62],⟨areaIndex (1,8,9),true,(391827/1000000)⟩⟩, .regular ⟨.polynomial 37,[88, 20, 75],⟨areaIndex (2,4,5),true,(14583/40000)⟩⟩,
   .regular ⟨.polynomial 38,[90, 84, 25],⟨areaIndex (2,4,9),true,(163649/500000)⟩⟩, .regular ⟨.polynomial 39,[29, 85, 66],⟨areaIndex (2,6,9),true,(29633/100000)⟩⟩,
   .regular ⟨.polynomial 40,[78, 18, 68],⟨areaIndex (4,5,9),true,(307213/1000000)⟩⟩, .regular ⟨.polynomial 41,[76, 74, 13],⟨areaIndex (4,6,7),true,(11399/40000)⟩⟩,
   .support 42 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [2, 45] ⟨areaIndex (2,6,8),true,(179263/1000000)⟩, .regular ⟨.polynomial 43,[87],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 44,[6],⟨areaIndex (2,3,4),false,(25417/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[70, 94, 119, 27, 120, 6, 4],⟨areaIndex (4,6,9),true,(17799/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[71, 95, 120, 28, 15, 91, 74],⟨areaIndex (6,8,9),true,(1227/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[71, 87, 121, 125, 136, 15, 14],⟨areaIndex (1,2,6),true,(253789/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(253789/1000000)⟩, ⟨areaIndex (6,8,9),true,(1227/8000)⟩, ⟨areaIndex (4,6,9),true,(17799/50000)⟩,
   ⟨areaIndex (2,3,4),false,(25417/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,6,8),true,(179263/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(11399/40000)⟩, ⟨areaIndex (4,5,9),true,(307213/1000000)⟩, ⟨areaIndex (2,6,9),true,(29633/100000)⟩,
   ⟨areaIndex (2,4,9),true,(163649/500000)⟩, ⟨areaIndex (2,4,5),true,(14583/40000)⟩, ⟨areaIndex (1,8,9),true,(391827/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[72, 88, 122, 126, 132, 13, 43],⟨areaIndex (1,6,7),true,(46483/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[73, 89, 123, 127, 132, 113, 13],⟨areaIndex (1,6,8),true,(70661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,2,7, false⟩,[74, 90, 124, 128, 43, 102, 29],⟨areaIndex (2,6,7),true,(1189/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[73, 38, 121, 22, 140, 19, 118],⟨areaIndex (1,2,7),true,(32649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[71, 79, 122, 33, 73, 72],⟨areaIndex (0,5,7),false,(130719/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[72, 80, 123, 34, 140, 29, 65],⟨areaIndex (1,4,7),false,(578093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[73, 81, 124, 35, 140, 65, 64],⟨areaIndex (1,5,7),false,(6829/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,6, false⟩,[74, 82, 125, 36, 140, 64],⟨areaIndex (1,6,7),false,(467863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,6, true⟩,[75, 83, 126, 37, 79, 56],⟨areaIndex (4,6,7),false,(98277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[76, 84, 127, 38, 132, 11],⟨areaIndex (4,7,9),true,(152477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[77, 85, 128, 39, 130, 35],⟨areaIndex (5,7,9),true,(119337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[5, 92, 32, 123, 141, 81, 77],⟨areaIndex (0,8,9),false,(313207/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(313207/500000)⟩, ⟨areaIndex (5,7,9),true,(119337/1000000)⟩, ⟨areaIndex (4,7,9),true,(152477/1000000)⟩,
   ⟨areaIndex (4,6,7),false,(98277/250000)⟩, ⟨areaIndex (1,6,7),false,(467863/1000000)⟩, ⟨areaIndex (1,5,7),false,(6829/10000)⟩,
   ⟨areaIndex (1,4,7),false,(578093/1000000)⟩, ⟨areaIndex (0,5,7),false,(130719/200000)⟩, ⟨areaIndex (1,2,7),true,(32649/250000)⟩,
   ⟨areaIndex (2,6,7),true,(1189/10000)⟩, ⟨areaIndex (1,6,8),true,(70661/500000)⟩, ⟨areaIndex (1,6,7),true,(46483/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[6, 93, 33, 124, 6],⟨areaIndex (1,7,8),false,(392093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[7, 94, 34, 125, 27, 100],⟨areaIndex (4,5,8),true,(94453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 95, 35, 126, 125, 4],⟨areaIndex (4,8,9),true,(5447/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[75, 5, 121, 28, 148, 141, 33],⟨areaIndex (0,6,7),true,(29217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[76, 1, 27, 128, 149, 142, 34],⟨areaIndex (0,6,8),true,(126403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[74, 92, 123, 16, 29, 96, 93],⟨areaIndex (5,7,8),true,(121719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[21, 109, 118, 121, 155, 154, 153],⟨areaIndex (0,1,7),true,(22063/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[22, 110, 119, 122, 148, 147],⟨areaIndex (0,2,7),true,(141793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[23, 111, 120, 123, 24, 112],⟨areaIndex (3,5,7),false,(313947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[24, 112, 121, 124, 75, 71],⟨areaIndex (4,5,7),false,(413079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[77, 50, 117, 125, 119, 62, 101],⟨areaIndex (5,6,7),true,(53353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,5, false⟩,[76, 106, 28, 122, 77, 120],⟨areaIndex (2,5,8),false,(318057/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(318057/1000000)⟩, ⟨areaIndex (5,6,7),true,(53353/500000)⟩, ⟨areaIndex (4,5,7),false,(413079/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(313947/500000)⟩, ⟨areaIndex (0,2,7),true,(141793/1000000)⟩, ⟨areaIndex (0,1,7),true,(22063/200000)⟩,
   ⟨areaIndex (5,7,8),true,(121719/1000000)⟩, ⟨areaIndex (0,6,8),true,(126403/1000000)⟩, ⟨areaIndex (0,6,7),true,(29217/125000)⟩,
   ⟨areaIndex (4,8,9),true,(5447/40000)⟩, ⟨areaIndex (4,5,8),true,(94453/1000000)⟩, ⟨areaIndex (1,7,8),false,(392093/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 6, 52, 113, 160, 158, 5],⟨areaIndex (0,1,8),true,(110733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 7, 106, 11, 97, 20],⟨areaIndex (0,5,8),false,(21633/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 8, 107, 12, 42, 41, 22],⟨areaIndex (1,2,8),true,(292729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 9, 108, 13, 88, 20],⟨areaIndex (1,5,8),false,(7233/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[77, 104, 13, 14, 34, 5, 103],⟨areaIndex (6,7,8),true,(66507/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 104],⟨areaIndex (0,5,9),true,(176639/250000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 105],⟨areaIndex (1,5,9),true,(176639/250000)⟩⟩, .regular ⟨.polynomial 47,[126, 13],⟨areaIndex (2,3,5),true,(721569/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[154, 16, 9],⟨areaIndex (0,5,7),true,(216721/500000)⟩⟩, .regular ⟨.polynomial 49,[155, 16, 112],⟨areaIndex (0,5,8),true,(312403/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 152, 109],⟨areaIndex (0,6,9),true,(52467/125000)⟩⟩, .regular ⟨.polynomial 2,[8, 147, 134],⟨areaIndex (1,2,4),true,(478729/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(478729/1000000)⟩, ⟨areaIndex (0,6,9),true,(52467/125000)⟩, ⟨areaIndex (0,5,8),true,(312403/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(216721/500000)⟩, ⟨areaIndex (2,3,5),true,(721569/1000000)⟩, ⟨areaIndex (1,5,9),true,(176639/250000)⟩,
   ⟨areaIndex (0,5,9),true,(176639/250000)⟩, ⟨areaIndex (6,7,8),true,(66507/500000)⟩, ⟨areaIndex (1,5,8),false,(7233/15625)⟩,
   ⟨areaIndex (1,2,8),true,(292729/1000000)⟩, ⟨areaIndex (0,5,8),false,(21633/50000)⟩, ⟨areaIndex (0,1,8),true,(110733/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[36, 146, 133],⟨areaIndex (1,2,5),true,(439789/1000000)⟩⟩, .regular ⟨.polynomial 4,[147, 36, 14],⟨areaIndex (1,5,7),true,(432121/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[148, 36, 117],⟨areaIndex (1,5,8),true,(163661/500000)⟩⟩, .regular ⟨.polynomial 51,[138, 44, 122],⟨areaIndex (2,4,6),true,(365263/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[140, 134, 30],⟨areaIndex (2,4,9),true,(338477/1000000)⟩⟩, .regular ⟨.polynomial 52,[68, 135, 30],⟨areaIndex (2,5,9),true,(369563/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[39, 136, 117],⟨areaIndex (2,6,9),true,(3049/10000)⟩⟩, .regular ⟨.polynomial 54,[132, 71, 25],⟨areaIndex (3,5,7),true,(34627/100000)⟩⟩,
   .regular ⟨.polynomial 55,[127, 125, 15],⟨areaIndex (4,6,7),true,(159507/500000)⟩⟩, .regular ⟨.polynomial 56,[128, 30, 46],⟨areaIndex (4,6,9),true,(7651/20000)⟩⟩,
   .regular ⟨.polynomial 57,[181, 0, 172, 157, 116],⟨areaIndex (1,4,6),true,(32791/250000)⟩⟩, .regular ⟨.polynomial 7,[161, 144, 157, 15, 109],⟨areaIndex (3,5,6),true,(179067/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(179067/1000000)⟩, ⟨areaIndex (1,4,6),true,(32791/250000)⟩, ⟨areaIndex (4,6,9),true,(7651/20000)⟩,
   ⟨areaIndex (4,6,7),true,(159507/500000)⟩, ⟨areaIndex (3,5,7),true,(34627/100000)⟩, ⟨areaIndex (2,6,9),true,(3049/10000)⟩,
   ⟨areaIndex (2,5,9),true,(369563/1000000)⟩, ⟨areaIndex (2,4,9),true,(338477/1000000)⟩, ⟨areaIndex (2,4,6),true,(365263/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(163661/500000)⟩, ⟨areaIndex (1,5,7),true,(432121/1000000)⟩, ⟨areaIndex (1,2,5),true,(439789/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[145, 124, 6, 127, 24],⟨areaIndex (5,6,9),true,(135253/1000000)⟩⟩, .regular ⟨.polynomial 59,[2, 26, 159, 4, 41],⟨areaIndex (4,5,6),true,(93327/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[162, 32, 11, 131, 37],⟨areaIndex (4,5,8),true,(106507/1000000)⟩⟩, .regular ⟨.polynomial 10,[181, 10, 174, 166, 111],⟨areaIndex (0,2,9),true,(58067/500000)⟩⟩,
   .regular ⟨.polynomial 12,[175, 127, 170, 6, 119],⟨areaIndex (4,7,9),true,(31267/200000)⟩⟩, .regular ⟨.polynomial 14,[16, 179, 150, 188, 163, 181, 125],⟨areaIndex (1,2,6),true,(257571/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 172, 9, 2, 154, 19, 124],⟨areaIndex (2,6,7),true,(125041/1000000)⟩⟩, .regular ⟨.polynomial 17,[183, 165, 15, 189, 181, 18, 116],⟨areaIndex (0,2,6),true,(273839/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[23, 155, 38, 184, 22, 156, 110],⟨areaIndex (0,7,8),true,(51333/200000)⟩⟩, .regular ⟨.polynomial 63,[23, 16, 133, 185, 27, 156, 111],⟨areaIndex (0,8,9),true,(105097/250000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 186, 176, 18, 23, 158, 110],⟨areaIndex (0,6,7),true,(123687/500000)⟩⟩, .regular ⟨.polynomial 64,[21, 158, 41, 23, 20, 159, 113],⟨areaIndex (1,7,8),true,(244059/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(244059/1000000)⟩, ⟨areaIndex (0,6,7),true,(123687/500000)⟩, ⟨areaIndex (0,8,9),true,(105097/250000)⟩,
   ⟨areaIndex (0,7,8),true,(51333/200000)⟩, ⟨areaIndex (0,2,6),true,(273839/1000000)⟩, ⟨areaIndex (2,6,7),true,(125041/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(257571/1000000)⟩, ⟨areaIndex (4,7,9),true,(31267/200000)⟩, ⟨areaIndex (0,2,9),true,(58067/500000)⟩,
   ⟨areaIndex (4,5,8),true,(106507/1000000)⟩, ⟨areaIndex (4,5,6),true,(93327/1000000)⟩, ⟨areaIndex (5,6,9),true,(135253/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[16, 159, 42, 165, 149, 160, 114],⟨areaIndex (3,7,8),true,(10237/62500)⟩⟩, .regular ⟨.polynomial 65,[27, 18, 137, 5, 3, 158, 129],⟨areaIndex (2,6,8),true,(181579/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 156, 138, 42, 32, 157, 50],⟨areaIndex (2,5,7),true,(17233/100000)⟩⟩, .regular ⟨.polynomial 66,[197, 48, 33, 175, 193, 12, 121],⟨areaIndex (0,4,8),true,(47733/500000)⟩⟩,
   .regular ⟨.polynomial 67,[192, 140, 23, 30, 12, 13, 134],⟨areaIndex (2,5,8),true,(95829/500000)⟩⟩, .regular ⟨.polynomial 68,[170, 47, 165, 154, 168, 14, 41],⟨areaIndex (3,4,7),true,(50469/250000)⟩⟩,
   .regular ⟨.polynomial 25,[30, 142, 165, 35, 178, 24, 115],⟨areaIndex (1,2,8),true,(73353/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 10, 148],⟨areaIndex (0,4,7),true,(445131/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 186, 15],⟨areaIndex (0,4,9),true,(347233/500000)⟩⟩, .regular ⟨.polynomial 29,[10, 187, 144],⟨areaIndex (0,6,9),true,(216687/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 188, 144],⟨areaIndex (0,8,9),true,(88533/200000)⟩⟩, .regular ⟨.polynomial 30,[14, 59, 145],⟨areaIndex (0,7,9),false,(276749/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(276749/1000000)⟩, ⟨areaIndex (0,8,9),true,(88533/200000)⟩, ⟨areaIndex (0,6,9),true,(216687/500000)⟩,
   ⟨areaIndex (0,4,9),true,(347233/500000)⟩, ⟨areaIndex (0,4,7),true,(445131/1000000)⟩, ⟨areaIndex (1,2,8),true,(73353/250000)⟩,
   ⟨areaIndex (3,4,7),true,(50469/250000)⟩, ⟨areaIndex (2,5,8),true,(95829/500000)⟩, ⟨areaIndex (0,4,8),true,(47733/500000)⟩,
   ⟨areaIndex (2,5,7),true,(17233/100000)⟩, ⟨areaIndex (2,6,8),true,(181579/1000000)⟩, ⟨areaIndex (3,7,8),true,(10237/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[5, 184, 171],⟨areaIndex (1,2,4),true,(119853/250000)⟩⟩, .regular ⟨.polynomial 32,[19, 183, 170],⟨areaIndex (1,2,5),true,(443571/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 184, 24],⟨areaIndex (1,4,5),true,(317491/1000000)⟩⟩, .regular ⟨.polynomial 34,[187, 15, 156],⟨areaIndex (1,4,7),true,(430059/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 182, 150],⟨areaIndex (1,8,9),true,(430059/1000000)⟩⟩, .regular ⟨.polynomial 70,[180, 177, 11],⟨areaIndex (2,3,4),true,(96969/250000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 13, 27],⟨areaIndex (2,4,5),true,(78233/200000)⟩⟩, .regular ⟨.polynomial 71,[178, 17, 162],⟨areaIndex (2,4,6),true,(367579/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 174, 155],⟨areaIndex (2,6,9),true,(311041/1000000)⟩⟩, .regular ⟨.polynomial 72,[30, 162, 63],⟨areaIndex (4,5,7),true,(160613/500000)⟩⟩,
   .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [37, 76] ⟨areaIndex (1,4,6),true,(6937/50000)⟩, .support 74 ⟨areaIndex (1,4,7), areaIndex (4,6,7), areaIndex (1,6,7), (1023/1000)⟩ [7, 74] ⟨areaIndex (1,6,7),true,(331/1250)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(331/1250)⟩, ⟨areaIndex (1,4,6),true,(6937/50000)⟩, ⟨areaIndex (4,5,7),true,(160613/500000)⟩,
   ⟨areaIndex (2,6,9),true,(311041/1000000)⟩, ⟨areaIndex (2,4,6),true,(367579/1000000)⟩, ⟨areaIndex (2,4,5),true,(78233/200000)⟩,
   ⟨areaIndex (2,3,4),true,(96969/250000)⟩, ⟨areaIndex (1,8,9),true,(430059/1000000)⟩, ⟨areaIndex (1,4,7),true,(430059/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(317491/1000000)⟩, ⟨areaIndex (1,2,5),true,(443571/1000000)⟩, ⟨areaIndex (1,2,4),true,(119853/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[5],⟨areaIndex (2,3,4),false,(121767/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[158, 182, 207, 29, 14, 178, 161],⟨areaIndex (6,8,9),true,(39301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[158, 36, 208, 212, 61, 198, 47],⟨areaIndex (1,6,8),true,(151153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[157, 34, 205, 19, 224, 14, 202],⟨areaIndex (1,2,7),true,(13383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, true⟩,[62, 167, 71, 210, 156, 76],⟨areaIndex (0,6,9),false,(127283/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[157, 40, 19, 211, 226, 15, 204],⟨areaIndex (1,2,6),true,(132809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[1, 165, 208, 31, 216, 160],⟨areaIndex (0,4,7),false,(609317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[2, 166, 209, 32, 160, 159],⟨areaIndex (0,5,7),false,(163043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[3, 167, 210, 33, 227, 9, 152],⟨areaIndex (1,4,7),false,(143463/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[4, 168, 211, 34, 227, 152, 151],⟨areaIndex (1,5,7),false,(136257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,6, false⟩,[5, 169, 212, 35, 227, 151],⟨areaIndex (1,6,7),false,(466541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[6, 170, 213, 36, 26, 49],⟨areaIndex (4,7,9),true,(31477/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(31477/200000)⟩, ⟨areaIndex (1,6,7),false,(466541/1000000)⟩, ⟨areaIndex (1,5,7),false,(136257/200000)⟩,
   ⟨areaIndex (1,4,7),false,(143463/250000)⟩, ⟨areaIndex (0,5,7),false,(163043/250000)⟩, ⟨areaIndex (0,4,7),false,(609317/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(132809/500000)⟩, ⟨areaIndex (0,6,9),false,(127283/200000)⟩, ⟨areaIndex (1,2,7),true,(13383/100000)⟩,
   ⟨areaIndex (1,6,8),true,(151153/1000000)⟩, ⟨areaIndex (6,8,9),true,(39301/250000)⟩, ⟨areaIndex (2,3,4),false,(121767/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[7, 171, 214, 37, 66, 47],⟨areaIndex (5,7,9),true,(61507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[4, 178, 37, 209, 227, 167, 25],⟨areaIndex (0,8,9),false,(62241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[5, 179, 38, 210, 5],⟨areaIndex (1,7,8),false,(96963/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[6, 180, 39, 211, 210, 3],⟨areaIndex (4,8,9),true,(137977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[160, 4, 206, 24, 233, 226, 30],⟨areaIndex (0,6,7),true,(261847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[161, 1, 24, 213, 236, 32],⟨areaIndex (0,4,8),true,(47837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[162, 2, 25, 214, 235, 228, 32],⟨areaIndex (0,6,8),true,(129513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,7, true⟩,[9, 80, 19, 213, 84, 11],⟨areaIndex (0,6,7),false,(221861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[10, 81, 20, 214, 29, 22],⟨areaIndex (4,5,6),true,(11697/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[77, 184, 18, 215, 235, 173, 7],⟨areaIndex (0,6,9),false,(630087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[163, 181, 212, 22, 67, 185, 182],⟨areaIndex (5,7,8),true,(62561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[22, 41, 207, 210, 244, 243, 242],⟨areaIndex (0,1,7),true,(111071/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(111071/1000000)⟩, ⟨areaIndex (5,7,8),true,(62561/500000)⟩, ⟨areaIndex (0,6,9),false,(630087/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(11697/125000)⟩, ⟨areaIndex (0,6,7),false,(221861/500000)⟩, ⟨areaIndex (0,6,8),true,(129513/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(47837/500000)⟩, ⟨areaIndex (0,6,7),true,(261847/1000000)⟩, ⟨areaIndex (4,8,9),true,(137977/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(96963/250000)⟩, ⟨areaIndex (0,8,9),false,(62241/100000)⟩, ⟨areaIndex (5,7,9),true,(61507/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[23, 42, 208, 211, 112, 200],⟨areaIndex (3,5,7),false,(123141/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[24, 43, 209, 212, 163, 159],⟨areaIndex (4,5,7),false,(204027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[165, 49, 205, 213, 207, 62, 189],⟨areaIndex (5,6,7),true,(107253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 4, 50, 200, 247, 245, 3],⟨areaIndex (0,1,8),true,(111631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[2, 5, 193, 61, 184, 20],⟨areaIndex (0,5,8),false,(427189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 6, 194, 62, 40, 39, 25],⟨areaIndex (1,2,8),true,(310389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[4, 7, 195, 63, 175, 20],⟨areaIndex (1,5,8),false,(457577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[164, 191, 15, 64, 35, 212, 34],⟨areaIndex (2,6,8),true,(191937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[165, 192, 16, 65, 71, 5, 191],⟨areaIndex (6,7,8),true,(139641/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 192],⟨areaIndex (0,5,9),true,(707103/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[213, 11],⟨areaIndex (2,3,5),true,(181243/250000)⟩⟩, .regular ⟨.polynomial 75,[17, 62, 200],⟨areaIndex (0,4,7),true,(445339/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(445339/1000000)⟩, ⟨areaIndex (2,3,5),true,(181243/250000)⟩, ⟨areaIndex (0,5,9),true,(707103/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(139641/1000000)⟩, ⟨areaIndex (2,6,8),true,(191937/1000000)⟩, ⟨areaIndex (1,5,8),false,(457577/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310389/1000000)⟩, ⟨areaIndex (0,5,8),false,(427189/1000000)⟩, ⟨areaIndex (0,1,8),true,(111631/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(107253/1000000)⟩, ⟨areaIndex (4,5,7),false,(204027/500000)⟩, ⟨areaIndex (3,5,7),false,(123141/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[242, 19, 9],⟨areaIndex (0,5,7),true,(4621/10000)⟩⟩, .regular ⟨.polynomial 49,[243, 18, 200],⟨areaIndex (0,5,8),true,(315513/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[21, 240, 197],⟨areaIndex (0,6,9),true,(447847/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 235, 222],⟨areaIndex (1,2,4),true,(496389/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 234, 221],⟨areaIndex (1,2,5),true,(225809/500000)⟩⟩, .regular ⟨.polynomial 76,[42, 235, 20],⟨areaIndex (1,4,5),true,(81329/250000)⟩⟩,
   .regular ⟨.polynomial 4,[236, 42, 15],⟨areaIndex (1,5,7),true,(465053/1000000)⟩⟩, .regular ⟨.polynomial 50,[237, 40, 206],⟨areaIndex (1,5,8),true,(337153/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[227, 12, 211],⟨areaIndex (2,4,6),true,(377937/1000000)⟩⟩, .regular ⟨.polynomial 52,[66, 223, 32],⟨areaIndex (2,5,9),true,(48543/125000)⟩⟩,
   .regular ⟨.polynomial 54,[219, 69, 23],⟨areaIndex (3,5,7),true,(190957/500000)⟩⟩, .regular ⟨.polynomial 55,[214, 212, 14],⟨areaIndex (4,6,7),true,(325641/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(325641/1000000)⟩, ⟨areaIndex (3,5,7),true,(190957/500000)⟩, ⟨areaIndex (2,5,9),true,(48543/125000)⟩,
   ⟨areaIndex (2,4,6),true,(377937/1000000)⟩, ⟨areaIndex (1,5,8),true,(337153/1000000)⟩, ⟨areaIndex (1,5,7),true,(465053/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(81329/250000)⟩, ⟨areaIndex (1,2,5),true,(225809/500000)⟩, ⟨areaIndex (1,2,4),true,(496389/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(447847/1000000)⟩, ⟨areaIndex (0,5,8),true,(315513/1000000)⟩, ⟨areaIndex (0,5,7),true,(4621/10000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 56,[215, 32, 46],⟨areaIndex (4,6,9),true,(388181/1000000)⟩⟩, .regular ⟨.polynomial 7,[247, 230, 243, 14, 195],⟨areaIndex (3,5,6),true,(7179/40000)⟩⟩,
   .regular ⟨.polynomial 58,[231, 210, 4, 213, 110],⟨areaIndex (5,6,9),true,(28149/200000)⟩⟩, .regular ⟨.polynomial 59,[52, 24, 245, 3, 40],⟨areaIndex (4,5,6),true,(96807/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[28, 40, 254, 60, 45],⟨areaIndex (1,7,9),true,(94329/1000000)⟩⟩, .regular ⟨.polynomial 78,[17, 212, 255, 5, 33],⟨areaIndex (4,7,9),true,(16159/100000)⟩⟩,
   .regular ⟨.polynomial 60,[250, 31, 10, 219, 39],⟨areaIndex (4,5,8),true,(22169/200000)⟩⟩, .regular ⟨.polynomial 13,[21, 214, 257, 4, 33],⟨areaIndex (5,7,9),true,(125141/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[216, 16, 233, 14, 10, 252, 200],⟨areaIndex (2,5,8),true,(199601/1000000)⟩⟩, .regular ⟨.polynomial 17,[269, 251, 12, 275, 267, 16, 202],⟨areaIndex (0,2,6),true,(278813/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[268, 5, 9, 34, 19, 66, 212],⟨areaIndex (1,6,7),true,(55557/200000)⟩⟩, .regular ⟨.polynomial 62,[22, 242, 36, 271, 21, 243, 197],⟨areaIndex (0,7,8),true,(265763/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(265763/1000000)⟩, ⟨areaIndex (1,6,7),true,(55557/200000)⟩, ⟨areaIndex (0,2,6),true,(278813/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(199601/1000000)⟩, ⟨areaIndex (5,7,9),true,(125141/1000000)⟩, ⟨areaIndex (4,5,8),true,(22169/200000)⟩,
   ⟨areaIndex (4,7,9),true,(16159/100000)⟩, ⟨areaIndex (1,7,9),true,(94329/1000000)⟩, ⟨areaIndex (4,5,6),true,(96807/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(28149/200000)⟩, ⟨areaIndex (3,5,6),true,(7179/40000)⟩, ⟨areaIndex (4,6,9),true,(388181/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 64,[17, 243, 37, 20, 16, 244, 198],⟨areaIndex (1,7,8),true,(258857/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 244, 38, 67, 234, 245, 199],⟨areaIndex (3,7,8),true,(175517/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[280, 46, 28, 258, 276, 7, 204],⟨areaIndex (0,4,8),true,(1503/15625)⟩⟩, .regular ⟨.polynomial 68,[69, 40, 247, 236, 250, 8, 123],⟨areaIndex (3,4,7),true,(6631/31250)⟩⟩,
   .regular ⟨.polynomial 28,[1, 4, 229],⟨areaIndex (0,4,7),true,(90991/200000)⟩⟩, .regular ⟨.polynomial 69,[0, 219, 11],⟨areaIndex (0,7,9),false,(32949/125000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 268, 12],⟨areaIndex (0,4,9),true,(141909/200000)⟩⟩, .regular ⟨.polynomial 30,[7, 269, 225],⟨areaIndex (0,8,9),true,(451763/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[69, 262, 16],⟨areaIndex (1,4,5),true,(328547/1000000)⟩⟩, .regular ⟨.polynomial 34,[265, 8, 234],⟨areaIndex (1,4,7),true,(444857/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 17, 16],⟨areaIndex (1,4,9),true,(87597/125000)⟩⟩, .regular ⟨.polynomial 36,[10, 18, 229],⟨areaIndex (1,8,9),true,(223093/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(223093/500000)⟩, ⟨areaIndex (1,4,9),true,(87597/125000)⟩, ⟨areaIndex (1,4,7),true,(444857/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(328547/1000000)⟩, ⟨areaIndex (0,8,9),true,(451763/1000000)⟩, ⟨areaIndex (0,4,9),true,(141909/200000)⟩,
   ⟨areaIndex (0,7,9),false,(32949/125000)⟩, ⟨areaIndex (0,4,7),true,(90991/200000)⟩, ⟨areaIndex (3,4,7),true,(6631/31250)⟩,
   ⟨areaIndex (0,4,8),true,(1503/15625)⟩, ⟨areaIndex (3,7,8),true,(175517/1000000)⟩, ⟨areaIndex (1,7,8),true,(258857/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 70,[259, 256, 8],⟨areaIndex (2,3,4),true,(24887/62500)⟩⟩, .regular ⟨.polynomial 37,[256, 16, 18],⟨areaIndex (2,4,5),true,(201723/500000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 239, 51],⟨areaIndex (4,5,7),true,(328967/1000000)⟩⟩, .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [27, 66] ⟨areaIndex (1,4,6),true,(35743/250000)⟩,
   .regular ⟨.polynomial 44,[2],⟨areaIndex (2,3,4),false,(298277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[234, 258, 283, 19, 9, 254, 237],⟨areaIndex (6,8,9),true,(31659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[234, 26, 284, 288, 50, 274, 34],⟨areaIndex (1,6,8),true,(15379/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[233, 25, 281, 14, 300, 39, 278],⟨areaIndex (1,2,7),true,(16953/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[51, 243, 61, 286, 298, 49],⟨areaIndex (1,5,6),false,(19899/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[233, 30, 42, 287, 302, 40, 280],⟨areaIndex (1,2,6),true,(137739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[60, 241, 284, 65, 292, 236],⟨areaIndex (0,4,7),false,(606597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[61, 242, 285, 66, 236, 235],⟨areaIndex (0,5,7),false,(649883/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(649883/1000000)⟩, ⟨areaIndex (0,4,7),false,(606597/1000000)⟩, ⟨areaIndex (1,2,6),true,(137739/500000)⟩,
   ⟨areaIndex (1,5,6),false,(19899/100000)⟩, ⟨areaIndex (1,2,7),true,(16953/125000)⟩, ⟨areaIndex (1,6,8),true,(15379/100000)⟩,
   ⟨areaIndex (6,8,9),true,(31659/200000)⟩, ⟨areaIndex (2,3,4),false,(298277/500000)⟩, ⟨areaIndex (1,4,6),true,(35743/250000)⟩,
   ⟨areaIndex (4,5,7),true,(328967/1000000)⟩, ⟨areaIndex (2,4,5),true,(201723/500000)⟩, ⟨areaIndex (2,3,4),true,(24887/62500)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[62, 243, 286, 67, 303, 8, 228],⟨areaIndex (1,4,7),false,(570283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[63, 244, 287, 68, 303, 4, 227],⟨areaIndex (1,5,7),false,(169553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,6, false⟩,[64, 245, 288, 69, 303, 227],⟨areaIndex (1,6,7),false,(464413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[65, 246, 289, 70, 20, 38],⟨areaIndex (4,7,9),true,(81011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 253, 27, 284, 302, 242, 22],⟨areaIndex (0,8,9),false,(618651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 254, 28, 285, 4],⟨areaIndex (1,7,8),false,(384283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 255, 29, 286, 19, 2],⟨areaIndex (4,8,9),true,(70351/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[235, 3, 38, 21, 308, 301, 52],⟨areaIndex (0,6,7),true,(275083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[236, 4, 39, 22, 306, 246],⟨areaIndex (0,7,9),false,(61017/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[237, 2, 21, 289, 312, 26],⟨areaIndex (0,4,8),true,(97709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[238, 3, 22, 290, 311, 304, 55],⟨areaIndex (0,6,8),true,(26213/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[239, 4, 23, 291, 243, 18, 281],⟨areaIndex (2,3,8),false,(8741/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(8741/15625)⟩, ⟨areaIndex (0,6,8),true,(26213/200000)⟩, ⟨areaIndex (0,4,8),true,(97709/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(61017/250000)⟩, ⟨areaIndex (0,6,7),true,(275083/1000000)⟩, ⟨areaIndex (4,8,9),true,(70351/500000)⟩,
   ⟨areaIndex (1,7,8),false,(384283/1000000)⟩, ⟨areaIndex (0,8,9),false,(618651/1000000)⟩, ⟨areaIndex (4,7,9),true,(81011/500000)⟩,
   ⟨areaIndex (1,6,7),false,(464413/1000000)⟩, ⟨areaIndex (1,5,7),false,(169553/250000)⟩, ⟨areaIndex (1,4,7),false,(570283/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[10, 69, 37, 290, 27, 21],⟨areaIndex (4,5,6),true,(48533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[66, 260, 18, 291, 311, 249, 8],⟨areaIndex (0,6,9),false,(78301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[239, 257, 45, 39, 54, 261, 258],⟨areaIndex (5,7,8),true,(12647/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[22, 35, 283, 286, 320, 319, 318],⟨areaIndex (0,1,7),true,(111443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[23, 36, 284, 287, 65, 26],⟨areaIndex (2,5,7),true,(35183/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[24, 37, 285, 288, 189, 277],⟨areaIndex (3,5,7),false,(152427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[25, 38, 286, 289, 240, 236],⟨areaIndex (4,5,7),false,(202791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[7, 41, 282, 290, 284, 53, 266],⟨areaIndex (5,6,7),true,(859/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 5, 42, 277, 324, 322, 4],⟨areaIndex (0,1,8),true,(28011/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[2, 6, 270, 50, 261, 21],⟨areaIndex (0,5,8),false,(21197/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 7, 271, 51, 66, 65, 26],⟨areaIndex (1,2,8),true,(5009/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[4, 8, 272, 52, 252, 21],⟨areaIndex (1,5,8),false,(454061/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(454061/1000000)⟩, ⟨areaIndex (1,2,8),true,(5009/15625)⟩, ⟨areaIndex (0,5,8),false,(21197/50000)⟩,
   ⟨areaIndex (0,1,8),true,(28011/250000)⟩, ⟨areaIndex (5,6,7),true,(859/8000)⟩, ⟨areaIndex (4,5,7),false,(202791/500000)⟩,
   ⟨areaIndex (3,5,7),false,(152427/250000)⟩, ⟨areaIndex (2,5,7),true,(35183/200000)⟩, ⟨areaIndex (0,1,7),true,(111443/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(12647/100000)⟩, ⟨areaIndex (0,6,9),false,(78301/125000)⟩, ⟨areaIndex (4,5,6),true,(48533/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[241, 268, 17, 53, 60, 4, 267],⟨areaIndex (6,7,8),true,(28201/200000)⟩⟩, .regular ⟨.polynomial 45,[5, 268],⟨areaIndex (0,5,9),true,(28289/40000)⟩⟩,
   .regular ⟨.polynomial 47,[289, 11],⟨areaIndex (2,3,5),true,(9079/12500)⟩⟩, .regular ⟨.polynomial 75,[17, 51, 276],⟨areaIndex (0,4,7),true,(57059/125000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 314, 24],⟨areaIndex (0,4,9),true,(355747/500000)⟩⟩, .regular ⟨.polynomial 48,[319, 21, 9],⟨areaIndex (0,5,7),true,(237729/500000)⟩⟩,
   .regular ⟨.polynomial 49,[320, 19, 277],⟨areaIndex (0,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 49,[9, 20, 278],⟨areaIndex (0,5,6),false,(1599/8000)⟩⟩,
   .regular ⟨.polynomial 1,[24, 318, 275],⟨areaIndex (0,6,9),true,(461083/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 319, 276],⟨areaIndex (0,6,7),false,(55051/125000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 314, 301],⟨areaIndex (1,2,4),true,(31661/62500)⟩⟩, .regular ⟨.polynomial 3,[37, 313, 300],⟨areaIndex (1,2,5),true,(230739/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(230739/500000)⟩, ⟨areaIndex (1,2,4),true,(31661/62500)⟩, ⟨areaIndex (0,6,7),false,(55051/125000)⟩,
   ⟨areaIndex (0,6,9),true,(461083/1000000)⟩, ⟨areaIndex (0,5,6),false,(1599/8000)⟩, ⟨areaIndex (0,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (0,5,7),true,(237729/500000)⟩, ⟨areaIndex (0,4,9),true,(355747/500000)⟩, ⟨areaIndex (0,4,7),true,(57059/125000)⟩,
   ⟨areaIndex (2,3,5),true,(9079/12500)⟩, ⟨areaIndex (0,5,9),true,(28289/40000)⟩, ⟨areaIndex (6,7,8),true,(28201/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 76,[44, 314, 23],⟨areaIndex (1,4,5),true,(166519/500000)⟩⟩, .regular ⟨.polynomial 4,[315, 62, 17],⟨areaIndex (1,5,7),true,(5977/12500)⟩⟩,
   .regular ⟨.polynomial 50,[316, 43, 285],⟨areaIndex (1,5,8),true,(33979/100000)⟩⟩, .regular ⟨.polynomial 52,[22, 301, 67],⟨areaIndex (2,5,9),true,(49257/125000)⟩⟩,
   .regular ⟨.polynomial 54,[297, 62, 25],⟨areaIndex (3,5,7),true,(394987/1000000)⟩⟩, .regular ⟨.polynomial 55,[292, 290, 16],⟨areaIndex (4,6,7),true,(65401/200000)⟩⟩,
   .regular ⟨.polynomial 56,[293, 35, 48],⟨areaIndex (4,6,9),true,(391997/1000000)⟩⟩, .regular ⟨.polynomial 83,[346, 36, 14, 323, 271],⟨areaIndex (0,4,8),true,(48959/500000)⟩⟩,
   .regular ⟨.polynomial 7,[326, 309, 322, 17, 274],⟨areaIndex (3,5,6),true,(44909/250000)⟩⟩, .regular ⟨.polynomial 58,[310, 289, 5, 292, 189],⟨areaIndex (5,6,9),true,(28483/200000)⟩⟩,
   .regular ⟨.polynomial 59,[54, 26, 324, 4, 43],⟨areaIndex (4,5,6),true,(98539/1000000)⟩⟩, .regular ⟨.polynomial 77,[31, 43, 333, 61, 48],⟨areaIndex (1,7,9),true,(97969/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(97969/1000000)⟩, ⟨areaIndex (4,5,6),true,(98539/1000000)⟩, ⟨areaIndex (5,6,9),true,(28483/200000)⟩,
   ⟨areaIndex (3,5,6),true,(44909/250000)⟩, ⟨areaIndex (0,4,8),true,(48959/500000)⟩, ⟨areaIndex (4,6,9),true,(391997/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(65401/200000)⟩, ⟨areaIndex (3,5,7),true,(394987/1000000)⟩, ⟨areaIndex (2,5,9),true,(49257/125000)⟩,
   ⟨areaIndex (1,5,8),true,(33979/100000)⟩, ⟨areaIndex (1,5,7),true,(5977/12500)⟩, ⟨areaIndex (1,4,5),true,(166519/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 78,[20, 291, 334, 6, 14],⟨areaIndex (4,7,9),true,(33089/200000)⟩⟩, .regular ⟨.polynomial 60,[329, 34, 10, 298, 43],⟨areaIndex (4,5,8),true,(112839/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 293, 336, 4, 36],⟨areaIndex (5,7,9),true,(63071/500000)⟩⟩, .regular ⟨.polynomial 79,[295, 16, 312, 14, 11, 331, 279],⟨areaIndex (2,5,8),true,(12737/62500)⟩⟩,
   .regular ⟨.polynomial 80,[346, 4, 9, 36, 19, 66, 290],⟨areaIndex (1,6,7),true,(73259/250000)⟩⟩, .regular ⟨.polynomial 62,[23, 320, 38, 349, 22, 321, 275],⟨areaIndex (0,7,8),true,(16861/62500)⟩⟩,
   .regular ⟨.polynomial 64,[16, 321, 39, 19, 15, 322, 276],⟨areaIndex (1,7,8),true,(33167/125000)⟩⟩, .regular ⟨.polynomial 19,[14, 322, 40, 66, 312, 323, 277],⟨areaIndex (3,7,8),true,(1133/6250)⟩⟩,
   .regular ⟨.polynomial 68,[67, 41, 324, 313, 327, 6, 200],⟨areaIndex (3,4,7),true,(218521/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 3, 306],⟨areaIndex (0,4,7),true,(230347/500000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 344, 9],⟨areaIndex (0,4,9),true,(719139/1000000)⟩⟩, .regular ⟨.polynomial 33,[67, 337, 12],⟨areaIndex (1,4,5),true,(334511/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(334511/1000000)⟩, ⟨areaIndex (0,4,9),true,(719139/1000000)⟩, ⟨areaIndex (0,4,7),true,(230347/500000)⟩,
   ⟨areaIndex (3,4,7),true,(218521/1000000)⟩, ⟨areaIndex (3,7,8),true,(1133/6250)⟩, ⟨areaIndex (1,7,8),true,(33167/125000)⟩,
   ⟨areaIndex (0,7,8),true,(16861/62500)⟩, ⟨areaIndex (1,6,7),true,(73259/250000)⟩, ⟨areaIndex (2,5,8),true,(12737/62500)⟩,
   ⟨areaIndex (5,7,9),true,(63071/500000)⟩, ⟨areaIndex (4,5,8),true,(112839/1000000)⟩, ⟨areaIndex (4,7,9),true,(33089/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[340, 5, 309],⟨areaIndex (1,4,7),true,(56417/125000)⟩⟩, .regular ⟨.polynomial 81,[0, 13, 12],⟨areaIndex (1,4,9),true,(2859/4000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 14, 304],⟨areaIndex (1,8,9),true,(91261/200000)⟩⟩, .regular ⟨.polynomial 70,[334, 331, 6],⟨areaIndex (2,3,4),true,(404521/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[331, 12, 14],⟨areaIndex (2,4,5),true,(409631/1000000)⟩⟩, .regular ⟨.polynomial 72,[15, 314, 50],⟨areaIndex (4,5,7),true,(332309/1000000)⟩⟩,
   .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [24, 65] ⟨areaIndex (1,4,6),true,(18089/125000)⟩, .regular ⟨.polynomial 44,[2],⟨areaIndex (2,3,4),false,(590369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[308, 21, 358, 362, 47, 348, 29],⟨areaIndex (1,6,8),true,(154579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[307, 20, 355, 11, 374, 34, 352],⟨areaIndex (1,2,7),true,(1367/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[48, 317, 59, 360, 372, 46],⟨areaIndex (1,5,6),false,(7747/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[307, 25, 38, 361, 376, 35, 354],⟨areaIndex (1,2,6),true,(71509/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(71509/250000)⟩, ⟨areaIndex (1,5,6),false,(7747/40000)⟩, ⟨areaIndex (1,2,7),true,(1367/10000)⟩,
   ⟨areaIndex (1,6,8),true,(154579/1000000)⟩, ⟨areaIndex (2,3,4),false,(590369/1000000)⟩, ⟨areaIndex (1,4,6),true,(18089/125000)⟩,
   ⟨areaIndex (4,5,7),true,(332309/1000000)⟩, ⟨areaIndex (2,4,5),true,(409631/1000000)⟩, ⟨areaIndex (2,3,4),true,(404521/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(91261/200000)⟩, ⟨areaIndex (1,4,9),true,(2859/4000)⟩, ⟨areaIndex (1,4,7),true,(56417/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[58, 315, 358, 64, 366, 310],⟨areaIndex (0,4,7),false,(60499/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[59, 316, 359, 65, 41, 309],⟨areaIndex (0,5,7),false,(81059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[60, 317, 360, 66, 377, 7, 302],⟨areaIndex (1,4,7),false,(568283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[61, 318, 361, 67, 377, 4, 301],⟨areaIndex (1,5,7),false,(168971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,6, false⟩,[62, 319, 362, 68, 377, 301],⟨areaIndex (1,6,7),false,(115789/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[307, 342, 355, 5, 14, 338, 321],⟨areaIndex (6,8,9),true,(158841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 327, 23, 358, 376, 316, 69],⟨areaIndex (0,8,9),false,(76817/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 328, 24, 359, 4],⟨areaIndex (1,7,8),false,(382283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 329, 25, 360, 18, 31],⟨areaIndex (4,8,9),true,(36011/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[309, 32, 33, 20, 382, 375, 48],⟨areaIndex (0,6,7),true,(142313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[310, 33, 34, 21, 380, 320],⟨areaIndex (0,7,9),false,(116797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[311, 2, 20, 363, 386, 24],⟨areaIndex (0,4,8),true,(99251/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(99251/1000000)⟩, ⟨areaIndex (0,7,9),false,(116797/500000)⟩, ⟨areaIndex (0,6,7),true,(142313/500000)⟩,
   ⟨areaIndex (4,8,9),true,(36011/250000)⟩, ⟨areaIndex (1,7,8),false,(382283/1000000)⟩, ⟨areaIndex (0,8,9),false,(76817/125000)⟩,
   ⟨areaIndex (6,8,9),true,(158841/1000000)⟩, ⟨areaIndex (1,6,7),false,(115789/250000)⟩, ⟨areaIndex (1,5,7),false,(168971/250000)⟩,
   ⟨areaIndex (1,4,7),false,(568283/1000000)⟩, ⟨areaIndex (0,5,7),false,(81059/125000)⟩, ⟨areaIndex (0,4,7),false,(60499/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[312, 3, 21, 364, 385, 378, 51],⟨areaIndex (0,6,8),true,(26497/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[9, 65, 32, 363, 25, 19],⟨areaIndex (4,5,6),true,(98867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[62, 333, 17, 364, 384, 322, 7],⟨areaIndex (0,6,9),false,(1559/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[312, 330, 39, 34, 48, 334, 331],⟨areaIndex (5,7,8),true,(126831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[20, 31, 356, 359, 393, 392, 391],⟨areaIndex (0,1,7),true,(27909/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[21, 32, 357, 360, 62, 24],⟨areaIndex (2,5,7),true,(2796/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[22, 33, 358, 361, 262, 350],⟨areaIndex (3,5,7),false,(606593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[23, 34, 359, 362, 313, 309],⟨areaIndex (4,5,7),false,(202149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[24, 35, 360, 363, 357, 47, 6],⟨areaIndex (5,6,7),true,(107571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 5, 37, 350, 397, 395, 4],⟨areaIndex (0,1,8),true,(56109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[2, 6, 343, 44, 334, 20],⟨areaIndex (0,5,8),false,(211179/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 7, 344, 45, 60, 59, 25],⟨areaIndex (1,2,8),true,(4093/12500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(4093/12500)⟩, ⟨areaIndex (0,5,8),false,(211179/500000)⟩, ⟨areaIndex (0,1,8),true,(56109/500000)⟩,
   ⟨areaIndex (5,6,7),true,(107571/1000000)⟩, ⟨areaIndex (4,5,7),false,(202149/500000)⟩, ⟨areaIndex (3,5,7),false,(606593/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2796/15625)⟩, ⟨areaIndex (0,1,7),true,(27909/250000)⟩, ⟨areaIndex (5,7,8),true,(126831/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(1559/2500)⟩, ⟨areaIndex (4,5,6),true,(98867/1000000)⟩, ⟨areaIndex (0,6,8),true,(26497/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[4, 8, 345, 46, 325, 20],⟨areaIndex (1,5,8),false,(452091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[314, 341, 16, 47, 55, 4, 340],⟨areaIndex (6,7,8),true,(141417/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 341],⟨areaIndex (0,5,9),true,(707421/1000000)⟩⟩, .regular ⟨.polynomial 47,[362, 11],⟨areaIndex (2,3,5),true,(726681/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 46, 349],⟨areaIndex (0,4,7),true,(462027/1000000)⟩⟩, .regular ⟨.polynomial 82,[0, 387, 52],⟨areaIndex (0,4,9),true,(90059/125000)⟩⟩,
   .regular ⟨.polynomial 48,[392, 20, 9],⟨areaIndex (0,5,7),true,(485197/1000000)⟩⟩, .regular ⟨.polynomial 49,[393, 18, 350],⟨areaIndex (0,5,8),true,(63697/200000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 19, 351],⟨areaIndex (0,5,6),false,(196873/1000000)⟩⟩, .regular ⟨.polynomial 1,[23, 391, 348],⟨areaIndex (0,6,9),true,(235313/500000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 392, 349],⟨areaIndex (0,6,7),false,(547/1250)⟩⟩, .regular ⟨.polynomial 2,[11, 387, 374],⟨areaIndex (1,2,4),true,(3209/6250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(3209/6250)⟩, ⟨areaIndex (0,6,7),false,(547/1250)⟩, ⟨areaIndex (0,6,9),true,(235313/500000)⟩,
   ⟨areaIndex (0,5,6),false,(196873/1000000)⟩, ⟨areaIndex (0,5,8),true,(63697/200000)⟩, ⟨areaIndex (0,5,7),true,(485197/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(90059/125000)⟩, ⟨areaIndex (0,4,7),true,(462027/1000000)⟩, ⟨areaIndex (2,3,5),true,(726681/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(707421/1000000)⟩, ⟨areaIndex (6,7,8),true,(141417/1000000)⟩, ⟨areaIndex (1,5,8),false,(452091/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 3,[36, 386, 373],⟨areaIndex (1,2,5),true,(118009/250000)⟩⟩, .regular ⟨.polynomial 76,[42, 387, 23],⟨areaIndex (1,4,5),true,(336579/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[388, 57, 17],⟨areaIndex (1,5,7),true,(493607/1000000)⟩⟩, .regular ⟨.polynomial 50,[389, 42, 358],⟨areaIndex (1,5,8),true,(340579/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 374, 61],⟨areaIndex (2,5,9),true,(199043/500000)⟩⟩, .regular ⟨.polynomial 54,[370, 57, 25],⟨areaIndex (3,5,7),true,(401111/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[365, 363, 16],⟨areaIndex (4,6,7),true,(327417/1000000)⟩⟩, .regular ⟨.polynomial 56,[366, 34, 37],⟨areaIndex (4,6,9),true,(79177/200000)⟩⟩,
   .regular ⟨.polynomial 83,[419, 35, 14, 396, 344],⟨areaIndex (0,4,8),true,(49697/500000)⟩⟩, .regular ⟨.polynomial 7,[399, 382, 395, 17, 347],⟨areaIndex (3,5,6),true,(1123/6250)⟩⟩,
   .regular ⟨.polynomial 58,[383, 362, 5, 365, 262],⟨areaIndex (5,6,9),true,(143593/1000000)⟩⟩, .regular ⟨.polynomial 59,[52, 26, 397, 4, 42],⟨areaIndex (4,5,6),true,(49677/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(49677/500000)⟩, ⟨areaIndex (5,6,9),true,(143593/1000000)⟩, ⟨areaIndex (3,5,6),true,(1123/6250)⟩,
   ⟨areaIndex (0,4,8),true,(49697/500000)⟩, ⟨areaIndex (4,6,9),true,(79177/200000)⟩, ⟨areaIndex (4,6,7),true,(327417/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(401111/1000000)⟩, ⟨areaIndex (2,5,9),true,(199043/500000)⟩, ⟨areaIndex (1,5,8),true,(340579/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(493607/1000000)⟩, ⟨areaIndex (1,4,5),true,(336579/1000000)⟩, ⟨areaIndex (1,2,5),true,(118009/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 77,[31, 71, 406, 59, 47],⟨areaIndex (1,7,9),true,(24977/250000)⟩⟩, .regular ⟨.polynomial 78,[20, 364, 407, 6, 14],⟨areaIndex (4,7,9),true,(83887/500000)⟩⟩,
   .regular ⟨.polynomial 60,[402, 34, 10, 371, 42],⟨areaIndex (4,5,8),true,(113709/1000000)⟩⟩, .regular ⟨.polynomial 13,[24, 366, 409, 4, 36],⟨areaIndex (5,7,9),true,(25383/200000)⟩⟩,
   .regular ⟨.polynomial 79,[368, 16, 385, 14, 11, 404, 352],⟨areaIndex (2,5,8),true,(2061/10000)⟩⟩, .regular ⟨.polynomial 80,[419, 4, 9, 36, 19, 64, 363],⟨areaIndex (1,6,7),true,(75527/250000)⟩⟩,
   .regular ⟨.polynomial 62,[23, 393, 38, 422, 22, 394, 348],⟨areaIndex (0,7,8),true,(272113/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 394, 39, 19, 15, 395, 349],⟨areaIndex (1,7,8),true,(270189/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 395, 40, 64, 385, 396, 350],⟨areaIndex (3,7,8),true,(3683/20000)⟩⟩, .regular ⟨.polynomial 68,[65, 41, 397, 386, 400, 6, 273],⟨areaIndex (3,4,7),true,(221751/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 3, 379],⟨areaIndex (0,4,7),true,(464507/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 417, 9],⟨areaIndex (0,4,9),true,(725281/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(725281/1000000)⟩, ⟨areaIndex (0,4,7),true,(464507/1000000)⟩, ⟨areaIndex (3,4,7),true,(221751/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3683/20000)⟩, ⟨areaIndex (1,7,8),true,(270189/1000000)⟩, ⟨areaIndex (0,7,8),true,(272113/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(75527/250000)⟩, ⟨areaIndex (2,5,8),true,(2061/10000)⟩, ⟨areaIndex (5,7,9),true,(25383/200000)⟩,
   ⟨areaIndex (4,5,8),true,(113709/1000000)⟩, ⟨areaIndex (4,7,9),true,(83887/500000)⟩, ⟨areaIndex (1,7,9),true,(24977/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[65, 410, 12],⟨areaIndex (1,4,5),true,(168533/500000)⟩⟩, .regular ⟨.polynomial 34,[413, 5, 382],⟨areaIndex (1,4,7),true,(456189/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 13, 12],⟨areaIndex (1,4,9),true,(723871/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 14, 377],⟨areaIndex (1,8,9),true,(463097/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[407, 404, 6],⟨areaIndex (2,3,4),true,(407751/1000000)⟩⟩, .regular ⟨.polynomial 37,[404, 12, 14],⟨areaIndex (2,4,5),true,(412809/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 387, 50],⟨areaIndex (4,5,7),true,(16677/50000)⟩⟩, .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [24, 64] ⟨areaIndex (1,4,6),true,(72767/500000)⟩,
   .regular ⟨.polynomial 44,[2],⟨areaIndex (2,3,4),false,(587191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[381, 21, 431, 435, 47, 421, 29],⟨areaIndex (1,6,8),true,(77421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[380, 20, 428, 11, 447, 34, 425],⟨areaIndex (1,2,7),true,(5497/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[48, 390, 58, 433, 445, 46],⟨areaIndex (1,5,6),false,(38051/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,6),false,(38051/200000)⟩, ⟨areaIndex (1,2,7),true,(5497/40000)⟩, ⟨areaIndex (1,6,8),true,(77421/500000)⟩,
   ⟨areaIndex (2,3,4),false,(587191/1000000)⟩, ⟨areaIndex (1,4,6),true,(72767/500000)⟩, ⟨areaIndex (4,5,7),true,(16677/50000)⟩,
   ⟨areaIndex (2,4,5),true,(412809/1000000)⟩, ⟨areaIndex (2,3,4),true,(407751/1000000)⟩, ⟨areaIndex (1,8,9),true,(463097/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(723871/1000000)⟩, ⟨areaIndex (1,4,7),true,(456189/1000000)⟩, ⟨areaIndex (1,4,5),true,(168533/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[380, 25, 38, 434, 449, 35, 427],⟨areaIndex (1,2,6),true,(295677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[58, 388, 431, 63, 439, 383],⟨areaIndex (0,4,7),false,(603751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[59, 389, 432, 64, 41, 382],⟨areaIndex (0,5,7),false,(646981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[60, 390, 433, 65, 450, 7, 375],⟨areaIndex (1,4,7),false,(113363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[61, 391, 434, 66, 450, 4, 374],⟨areaIndex (1,5,7),false,(134837/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[379, 414, 427, 4, 13, 410, 393],⟨areaIndex (6,8,9),true,(31931/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[2, 399, 22, 430, 448, 388, 67],⟨areaIndex (0,8,9),false,(612129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[3, 400, 23, 431, 3],⟨areaIndex (1,7,8),false,(76163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 401, 24, 432, 17, 30],⟨areaIndex (4,8,9),true,(18287/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[381, 31, 32, 19, 454, 447, 47],⟨areaIndex (0,6,7),true,(72927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[382, 32, 33, 20, 452, 392],⟨areaIndex (0,7,9),false,(7063/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[383, 2, 19, 435, 458, 23],⟨areaIndex (0,4,8),true,(3133/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(3133/31250)⟩, ⟨areaIndex (0,7,9),false,(7063/31250)⟩, ⟨areaIndex (0,6,7),true,(72927/250000)⟩,
   ⟨areaIndex (4,8,9),true,(18287/125000)⟩, ⟨areaIndex (1,7,8),false,(76163/200000)⟩, ⟨areaIndex (0,8,9),false,(612129/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(31931/200000)⟩, ⟨areaIndex (1,5,7),false,(134837/200000)⟩, ⟨areaIndex (1,4,7),false,(113363/200000)⟩,
   ⟨areaIndex (0,5,7),false,(646981/1000000)⟩, ⟨areaIndex (0,4,7),false,(603751/1000000)⟩, ⟨areaIndex (1,2,6),true,(295677/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[384, 3, 20, 436, 457, 450, 50],⟨areaIndex (0,6,8),true,(133509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[8, 64, 31, 435, 24, 18],⟨areaIndex (4,5,6),true,(99791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[61, 405, 16, 436, 456, 394, 7],⟨areaIndex (0,6,9),false,(621987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[384, 402, 38, 33, 47, 406, 403],⟨areaIndex (5,7,8),true,(126939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[19, 30, 428, 431, 465, 464, 463],⟨areaIndex (0,1,7),true,(111737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[20, 31, 429, 432, 61, 23],⟨areaIndex (2,5,7),true,(180473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[21, 32, 430, 433, 334, 422],⟨areaIndex (3,5,7),false,(75621/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[22, 33, 431, 434, 385, 381],⟨areaIndex (4,5,7),false,(403627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[23, 34, 432, 435, 429, 46, 6],⟨areaIndex (5,6,7),true,(26951/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 5, 36, 422, 469, 467, 4],⟨areaIndex (0,1,8),true,(112299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[2, 6, 415, 43, 406, 19],⟨areaIndex (0,5,8),false,(210619/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 7, 416, 44, 59, 58, 24],⟨areaIndex (1,2,8),true,(166389/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(166389/500000)⟩, ⟨areaIndex (0,5,8),false,(210619/500000)⟩, ⟨areaIndex (0,1,8),true,(112299/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(26951/250000)⟩, ⟨areaIndex (4,5,7),false,(403627/1000000)⟩, ⟨areaIndex (3,5,7),false,(75621/125000)⟩,
   ⟨areaIndex (2,5,7),true,(180473/1000000)⟩, ⟨areaIndex (0,1,7),true,(111737/1000000)⟩, ⟨areaIndex (5,7,8),true,(126939/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(621987/1000000)⟩, ⟨areaIndex (4,5,6),true,(99791/1000000)⟩, ⟨areaIndex (0,6,8),true,(133509/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[4, 8, 417, 45, 397, 19],⟨areaIndex (1,5,8),false,(450887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[386, 413, 16, 46, 54, 4, 412],⟨areaIndex (6,7,8),true,(141631/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[433, 10],⟨areaIndex (2,3,5),true,(726789/1000000)⟩⟩, .regular ⟨.polynomial 75,[15, 44, 420],⟨areaIndex (0,4,7),true,(465369/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 458, 50],⟨areaIndex (0,4,9),true,(726143/1000000)⟩⟩, .regular ⟨.polynomial 48,[463, 19, 8],⟨areaIndex (0,5,7),true,(15391/31250)⟩⟩,
   .regular ⟨.polynomial 49,[464, 17, 421],⟨areaIndex (0,5,8),true,(319509/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 18, 422],⟨areaIndex (0,5,6),false,(194729/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[22, 462, 419],⟨areaIndex (0,6,9),true,(119427/250000)⟩⟩, .regular ⟨.polynomial 1,[18, 463, 420],⟨areaIndex (0,6,7),false,(435987/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 458, 445],⟨areaIndex (1,2,4),true,(259389/500000)⟩⟩, .regular ⟨.polynomial 3,[34, 457, 444],⟨areaIndex (1,2,5),true,(481677/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(481677/1000000)⟩, ⟨areaIndex (1,2,4),true,(259389/500000)⟩, ⟨areaIndex (0,6,7),false,(435987/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(119427/250000)⟩, ⟨areaIndex (0,5,6),false,(194729/1000000)⟩, ⟨areaIndex (0,5,8),true,(319509/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(15391/31250)⟩, ⟨areaIndex (0,4,9),true,(726143/1000000)⟩, ⟨areaIndex (0,4,7),true,(465369/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(726789/1000000)⟩, ⟨areaIndex (6,7,8),true,(141631/1000000)⟩, ⟨areaIndex (1,5,8),false,(450887/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 76,[40, 458, 22],⟨areaIndex (1,4,5),true,(13533/40000)⟩⟩, .regular ⟨.polynomial 4,[459, 55, 16],⟨areaIndex (1,5,7),true,(7858/15625)⟩⟩,
   .regular ⟨.polynomial 50,[460, 40, 429],⟨areaIndex (1,5,8),true,(170421/500000)⟩⟩, .regular ⟨.polynomial 52,[21, 445, 59],⟨areaIndex (2,5,9),true,(100097/250000)⟩⟩,
   .regular ⟨.polynomial 54,[441, 55, 24],⟨areaIndex (3,5,7),true,(404089/1000000)⟩⟩, .regular ⟨.polynomial 84,[62, 434, 25],⟨areaIndex (4,5,7),true,(20853/62500)⟩⟩,
   .regular ⟨.polynomial 55,[437, 435, 16],⟨areaIndex (4,6,7),true,(327631/1000000)⟩⟩, .regular ⟨.polynomial 56,[438, 34, 37],⟨areaIndex (4,6,9),true,(398951/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[491, 35, 15, 468, 416],⟨areaIndex (0,4,8),true,(25087/250000)⟩⟩, .regular ⟨.polynomial 85,[8, 24, 467, 3, 40],⟨areaIndex (4,5,6),true,(100123/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[455, 434, 6, 437, 334],⟨areaIndex (5,6,9),true,(72133/500000)⟩⟩, .regular ⟨.polynomial 77,[30, 69, 477, 57, 45],⟨areaIndex (1,7,9),true,(2533/25000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2533/25000)⟩, ⟨areaIndex (5,6,9),true,(72133/500000)⟩, ⟨areaIndex (4,5,6),true,(100123/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(25087/250000)⟩, ⟨areaIndex (4,6,9),true,(398951/1000000)⟩, ⟨areaIndex (4,6,7),true,(327631/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(20853/62500)⟩, ⟨areaIndex (3,5,7),true,(404089/1000000)⟩, ⟨areaIndex (2,5,9),true,(100097/250000)⟩,
   ⟨areaIndex (1,5,8),true,(170421/500000)⟩, ⟨areaIndex (1,5,7),true,(7858/15625)⟩, ⟨areaIndex (1,4,5),true,(13533/40000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 78,[20, 435, 478, 5, 14],⟨areaIndex (4,7,9),true,(84577/500000)⟩⟩, .regular ⟨.polynomial 60,[473, 33, 10, 442, 41],⟨areaIndex (4,5,8),true,(57119/500000)⟩⟩,
   .regular ⟨.polynomial 86,[14, 17, 10, 495, 477, 484, 420],⟨areaIndex (0,2,6),true,(146789/500000)⟩⟩, .regular ⟨.polynomial 79,[439, 16, 456, 14, 11, 475, 423],⟨areaIndex (2,5,8),true,(207481/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[490, 4, 8, 35, 19, 62, 434],⟨areaIndex (1,6,7),true,(154479/500000)⟩⟩, .regular ⟨.polynomial 62,[23, 464, 37, 493, 22, 465, 419],⟨areaIndex (0,7,8),true,(273693/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 465, 38, 19, 15, 466, 420],⟨areaIndex (1,7,8),true,(136631/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 466, 39, 62, 456, 467, 421],⟨areaIndex (3,7,8),true,(185533/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[63, 40, 468, 457, 471, 6, 344],⟨areaIndex (3,4,7),true,(223333/1000000)⟩⟩, .regular ⟨.polynomial 87,[6, 491, 466],⟨areaIndex (0,2,5),true,(239789/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 4, 451],⟨areaIndex (0,4,7),true,(467041/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 489, 10],⟨areaIndex (0,4,9),true,(145839/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(145839/200000)⟩, ⟨areaIndex (0,4,7),true,(467041/1000000)⟩, ⟨areaIndex (0,2,5),true,(239789/500000)⟩,
   ⟨areaIndex (3,4,7),true,(223333/1000000)⟩, ⟨areaIndex (3,7,8),true,(185533/1000000)⟩, ⟨areaIndex (1,7,8),true,(136631/500000)⟩,
   ⟨areaIndex (0,7,8),true,(273693/1000000)⟩, ⟨areaIndex (1,6,7),true,(154479/500000)⟩, ⟨areaIndex (2,5,8),true,(207481/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(146789/500000)⟩, ⟨areaIndex (4,5,8),true,(57119/500000)⟩, ⟨areaIndex (4,7,9),true,(84577/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 88,[494, 27, 13],⟨areaIndex (0,5,9),true,(357487/500000)⟩⟩, .regular ⟨.polynomial 33,[65, 483, 15],⟨areaIndex (1,4,5),true,(338657/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[486, 7, 455],⟨areaIndex (1,4,7),true,(229631/500000)⟩⟩, .regular ⟨.polynomial 81,[0, 435, 14],⟨areaIndex (1,7,9),false,(3727/15625)⟩⟩,
   .regular ⟨.polynomial 81,[1, 16, 15],⟨areaIndex (1,4,9),true,(91217/125000)⟩⟩, .regular ⟨.polynomial 89,[12, 17, 452],⟨areaIndex (1,6,9),true,(251639/500000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 18, 452],⟨areaIndex (1,8,9),true,(233791/500000)⟩⟩, .regular ⟨.polynomial 70,[482, 479, 10],⟨areaIndex (2,3,4),true,(409333/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[479, 16, 18],⟨areaIndex (2,4,5),true,(414719/1000000)⟩⟩, .regular ⟨.polynomial 90,[470, 13, 53],⟨areaIndex (3,5,7),true,(12671/31250)⟩⟩,
   .regular ⟨.polynomial 72,[20, 463, 54],⟨areaIndex (4,5,7),true,(334177/1000000)⟩⟩, .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 67] ⟨areaIndex (1,4,6),true,(1461/10000)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(1461/10000)⟩, ⟨areaIndex (4,5,7),true,(334177/1000000)⟩, ⟨areaIndex (3,5,7),true,(12671/31250)⟩,
   ⟨areaIndex (2,4,5),true,(414719/1000000)⟩, ⟨areaIndex (2,3,4),true,(409333/1000000)⟩, ⟨areaIndex (1,8,9),true,(233791/500000)⟩,
   ⟨areaIndex (1,6,9),true,(251639/500000)⟩, ⟨areaIndex (1,4,9),true,(91217/125000)⟩, ⟨areaIndex (1,7,9),false,(3727/15625)⟩,
   ⟨areaIndex (1,4,7),true,(229631/500000)⟩, ⟨areaIndex (1,4,5),true,(338657/1000000)⟩, ⟨areaIndex (0,5,9),true,(357487/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 44,[3],⟨areaIndex (2,3,4),false,(585281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[457, 27, 507, 511, 51, 497, 34],⟨areaIndex (1,6,8),true,(1937/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[456, 25, 504, 15, 523, 39, 501],⟨areaIndex (1,2,7),true,(137989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[52, 466, 62, 509, 521, 50],⟨areaIndex (1,5,6),false,(187903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[456, 29, 43, 510, 525, 40, 503],⟨areaIndex (1,2,6),true,(7599/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[62, 464, 507, 67, 515, 459],⟨areaIndex (0,4,7),false,(301517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[63, 465, 508, 68, 46, 458],⟨areaIndex (0,5,7),false,(80757/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[64, 466, 509, 69, 526, 7, 451],⟨areaIndex (1,4,7),false,(8843/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[65, 467, 510, 70, 526, 4, 450],⟨areaIndex (1,5,7),false,(84143/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[66, 468, 511, 71, 20, 34],⟨areaIndex (5,7,9),true,(64237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[456, 491, 504, 5, 15, 487, 470],⟨areaIndex (6,8,9),true,(160193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 476, 28, 507, 525, 465, 72],⟨areaIndex (0,8,9),false,(24419/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(24419/40000)⟩, ⟨areaIndex (6,8,9),true,(160193/1000000)⟩, ⟨areaIndex (5,7,9),true,(64237/500000)⟩,
   ⟨areaIndex (1,5,7),false,(84143/125000)⟩, ⟨areaIndex (1,4,7),false,(8843/15625)⟩, ⟨areaIndex (0,5,7),false,(80757/125000)⟩,
   ⟨areaIndex (0,4,7),false,(301517/500000)⟩, ⟨areaIndex (1,2,6),true,(7599/25000)⟩, ⟨areaIndex (1,5,6),false,(187903/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(137989/1000000)⟩, ⟨areaIndex (1,6,8),true,(1937/12500)⟩, ⟨areaIndex (2,3,4),false,(585281/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 477, 29, 508, 4],⟨areaIndex (1,7,8),false,(23747/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[5, 478, 30, 509, 457, 21],⟨areaIndex (1,8,9),false,(31061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[6, 479, 31, 510, 21, 37],⟨areaIndex (4,8,9),true,(14771/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[459, 38, 39, 24, 532, 525, 54],⟨areaIndex (0,6,7),true,(148399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[460, 39, 40, 25, 530, 470],⟨areaIndex (0,7,9),false,(8853/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[461, 2, 22, 513, 536, 29],⟨areaIndex (0,4,8),true,(100893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[462, 3, 23, 514, 535, 528, 57],⟨areaIndex (0,6,8),true,(33567/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,5, false⟩,[10, 70, 38, 513, 517, 21],⟨areaIndex (3,5,6),true,(2808/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[11, 71, 39, 514, 30, 21],⟨areaIndex (4,5,6),true,(20081/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[68, 484, 19, 515, 535, 473, 9],⟨areaIndex (0,6,9),false,(620957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[463, 481, 46, 41, 55, 485, 482],⟨areaIndex (5,7,8),true,(5079/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[22, 38, 507, 510, 544, 543, 542],⟨areaIndex (0,1,7),true,(55899/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(55899/500000)⟩, ⟨areaIndex (5,7,8),true,(5079/40000)⟩, ⟨areaIndex (0,6,9),false,(620957/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(20081/200000)⟩, ⟨areaIndex (3,5,6),true,(2808/15625)⟩, ⟨areaIndex (0,6,8),true,(33567/250000)⟩,
   ⟨areaIndex (0,4,8),true,(100893/1000000)⟩, ⟨areaIndex (0,7,9),false,(8853/40000)⟩, ⟨areaIndex (0,6,7),true,(148399/500000)⟩,
   ⟨areaIndex (4,8,9),true,(14771/100000)⟩, ⟨areaIndex (1,8,9),false,(31061/50000)⟩, ⟨areaIndex (1,7,8),false,(23747/62500)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[23, 39, 508, 511, 537, 536],⟨areaIndex (0,2,7),true,(153941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[24, 40, 509, 512, 70, 28],⟨areaIndex (2,5,7),true,(181383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[25, 41, 510, 513, 414, 502],⟨areaIndex (3,5,7),false,(301991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[26, 42, 511, 514, 465, 461],⟨areaIndex (4,5,7),false,(403221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[27, 43, 512, 515, 509, 8, 7],⟨areaIndex (5,6,7),true,(21591/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 6, 45, 502, 549, 547, 5],⟨areaIndex (0,1,8),true,(22469/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 7, 495, 52, 542, 44, 5],⟨areaIndex (0,2,8),true,(351819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 8, 496, 53, 487, 24],⟨areaIndex (0,5,8),false,(420569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 9, 497, 54, 69, 68, 29],⟨areaIndex (1,2,8),true,(337169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 10, 498, 55, 478, 24],⟨areaIndex (1,5,8),false,(45017/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[467, 494, 19, 56, 63, 5, 493],⟨areaIndex (6,7,8),true,(141759/1000000)⟩⟩, .regular ⟨.polynomial 91,[4, 17, 518],⟨areaIndex (0,2,4),true,(34107/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(34107/62500)⟩, ⟨areaIndex (6,7,8),true,(141759/1000000)⟩, ⟨areaIndex (1,5,8),false,(45017/100000)⟩,
   ⟨areaIndex (1,2,8),true,(337169/1000000)⟩, ⟨areaIndex (0,5,8),false,(420569/1000000)⟩, ⟨areaIndex (0,2,8),true,(351819/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(22469/200000)⟩, ⟨areaIndex (5,6,7),true,(21591/200000)⟩, ⟨areaIndex (4,5,7),false,(403221/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(301991/500000)⟩, ⟨areaIndex (2,5,7),true,(181383/1000000)⟩, ⟨areaIndex (0,2,7),true,(153941/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 75,[18, 54, 501],⟨areaIndex (0,4,7),true,(233793/500000)⟩⟩, .regular ⟨.polynomial 48,[543, 21, 8],⟨areaIndex (0,5,7),true,(497753/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[544, 19, 501],⟨areaIndex (0,5,8),true,(80067/250000)⟩⟩, .regular ⟨.polynomial 49,[7, 20, 502],⟨areaIndex (0,5,6),false,(193301/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[24, 542, 499],⟨areaIndex (0,6,9),true,(241399/500000)⟩⟩, .regular ⟨.polynomial 1,[19, 543, 500],⟨areaIndex (0,6,7),false,(434957/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 538, 525],⟨areaIndex (1,2,4),true,(523169/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 537, 524],⟨areaIndex (1,2,5),true,(12249/25000)⟩⟩,
   .regular ⟨.polynomial 76,[44, 538, 23],⟨areaIndex (1,4,5),true,(67901/200000)⟩⟩, .regular ⟨.polynomial 4,[539, 64, 16],⟨areaIndex (1,5,7),true,(509913/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[540, 44, 509],⟨areaIndex (1,5,8),true,(2131/6250)⟩⟩, .regular ⟨.polynomial 92,[541, 53, 72],⟨areaIndex (1,5,9),true,(11571/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(11571/15625)⟩, ⟨areaIndex (1,5,8),true,(2131/6250)⟩, ⟨areaIndex (1,5,7),true,(509913/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(67901/200000)⟩, ⟨areaIndex (1,2,5),true,(12249/25000)⟩, ⟨areaIndex (1,2,4),true,(523169/1000000)⟩,
   ⟨areaIndex (0,6,7),false,(434957/1000000)⟩, ⟨areaIndex (0,6,9),true,(241399/500000)⟩, ⟨areaIndex (0,5,6),false,(193301/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(80067/250000)⟩, ⟨areaIndex (0,5,7),true,(497753/1000000)⟩, ⟨areaIndex (0,4,7),true,(233793/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 52,[22, 526, 38],⟨areaIndex (2,5,9),true,(402857/1000000)⟩⟩, .regular ⟨.polynomial 54,[522, 65, 26],⟨areaIndex (3,5,7),true,(101377/250000)⟩⟩,
   .regular ⟨.polynomial 84,[72, 515, 27],⟨areaIndex (4,5,7),true,(334213/1000000)⟩⟩, .regular ⟨.polynomial 55,[518, 516, 16],⟨areaIndex (4,6,7),true,(327759/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[519, 37, 41],⟨areaIndex (4,6,9),true,(400903/1000000)⟩⟩, .regular ⟨.polynomial 85,[8, 24, 547, 2, 44],⟨areaIndex (4,5,6),true,(100621/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[535, 514, 5, 517, 414],⟨areaIndex (5,6,9),true,(36247/250000)⟩⟩, .regular ⟨.polynomial 77,[31, 78, 557, 64, 49],⟨areaIndex (1,7,9),true,(102187/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[19, 515, 558, 4, 14],⟨areaIndex (4,7,9),true,(21257/125000)⟩⟩, .regular ⟨.polynomial 60,[553, 34, 10, 522, 44],⟨areaIndex (4,5,8),true,(22907/200000)⟩⟩,
   .regular ⟨.polynomial 86,[14, 17, 9, 575, 557, 564, 500],⟨areaIndex (0,2,6),true,(60137/200000)⟩⟩, .regular ⟨.polynomial 79,[519, 16, 536, 14, 10, 555, 503],⟨areaIndex (2,5,8),true,(208597/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(208597/1000000)⟩, ⟨areaIndex (0,2,6),true,(60137/200000)⟩, ⟨areaIndex (4,5,8),true,(22907/200000)⟩,
   ⟨areaIndex (4,7,9),true,(21257/125000)⟩, ⟨areaIndex (1,7,9),true,(102187/1000000)⟩, ⟨areaIndex (5,6,9),true,(36247/250000)⟩,
   ⟨areaIndex (4,5,6),true,(100621/1000000)⟩, ⟨areaIndex (4,6,9),true,(400903/1000000)⟩, ⟨areaIndex (4,6,7),true,(327759/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(334213/1000000)⟩, ⟨areaIndex (3,5,7),true,(101377/250000)⟩, ⟨areaIndex (2,5,9),true,(402857/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 80,[570, 4, 7, 36, 19, 69, 514],⟨areaIndex (1,6,7),true,(313649/1000000)⟩⟩, .regular ⟨.polynomial 62,[23, 544, 38, 25, 22, 545, 499],⟨areaIndex (0,7,8),true,(137621/500000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 545, 39, 19, 15, 546, 500],⟨areaIndex (1,7,8),true,(275607/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 546, 40, 67, 536, 547, 501],⟨areaIndex (3,7,8),true,(186191/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[17, 542, 524, 61, 16, 543, 50],⟨areaIndex (2,5,7),true,(45641/250000)⟩⟩, .regular ⟨.polynomial 94,[582, 50, 24, 561, 579, 532, 506],⟨areaIndex (0,4,8),true,(101071/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[70, 43, 550, 539, 553, 8, 426],⟨areaIndex (3,4,7),true,(224097/1000000)⟩⟩, .regular ⟨.polynomial 95,[36, 1, 550],⟨areaIndex (0,2,4),true,(54589/100000)⟩⟩,
   .regular ⟨.polynomial 87,[9, 574, 549],⟨areaIndex (0,2,5),true,(97337/200000)⟩⟩, .regular ⟨.polynomial 28,[3, 7, 534],⟨areaIndex (0,4,7),true,(469313/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 572, 13],⟨areaIndex (0,4,9),true,(732369/1000000)⟩⟩, .regular ⟨.polynomial 88,[577, 30, 16],⟨areaIndex (0,5,9),true,(360393/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(360393/500000)⟩, ⟨areaIndex (0,4,9),true,(732369/1000000)⟩, ⟨areaIndex (0,4,7),true,(469313/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(97337/200000)⟩, ⟨areaIndex (0,2,4),true,(54589/100000)⟩, ⟨areaIndex (3,4,7),true,(224097/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(101071/1000000)⟩, ⟨areaIndex (2,5,7),true,(45641/250000)⟩, ⟨areaIndex (3,7,8),true,(186191/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(275607/1000000)⟩, ⟨areaIndex (0,7,8),true,(137621/500000)⟩, ⟨areaIndex (1,6,7),true,(313649/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 30,[10, 574, 530],⟨areaIndex (0,8,9),true,(230621/500000)⟩⟩, .regular ⟨.polynomial 33,[73, 567, 19],⟨areaIndex (1,4,5),true,(339721/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[570, 11, 539],⟨areaIndex (1,4,7),true,(461607/1000000)⟩⟩, .regular ⟨.polynomial 81,[0, 19, 18],⟨areaIndex (1,4,9),true,(14677/20000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 20, 534],⟨areaIndex (1,8,9),true,(235397/500000)⟩⟩, .regular ⟨.polynomial 70,[564, 561, 10],⟨areaIndex (2,3,4),true,(410097/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[561, 18, 20],⟨areaIndex (2,4,5),true,(104033/250000)⟩⟩, .regular ⟨.polynomial 90,[552, 15, 56],⟨areaIndex (3,5,7),true,(203083/500000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 545, 57],⟨areaIndex (4,5,7),true,(33451/100000)⟩⟩, .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [29, 73] ⟨areaIndex (1,4,6),true,(146433/1000000)⟩,
   .regular ⟨.polynomial 44,[3],⟨areaIndex (2,3,4),false,(145967/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[539, 29, 589, 593, 53, 579, 36],⟨areaIndex (1,6,8),true,(77511/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(77511/500000)⟩, ⟨areaIndex (2,3,4),false,(145967/250000)⟩, ⟨areaIndex (1,4,6),true,(146433/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(33451/100000)⟩, ⟨areaIndex (3,5,7),true,(203083/500000)⟩, ⟨areaIndex (2,4,5),true,(104033/250000)⟩,
   ⟨areaIndex (2,3,4),true,(410097/1000000)⟩, ⟨areaIndex (1,8,9),true,(235397/500000)⟩, ⟨areaIndex (1,4,9),true,(14677/20000)⟩,
   ⟨areaIndex (1,4,7),true,(461607/1000000)⟩, ⟨areaIndex (1,4,5),true,(339721/1000000)⟩, ⟨areaIndex (0,8,9),true,(230621/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[538, 27, 586, 14, 605, 41, 583],⟨areaIndex (1,2,7),true,(138453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[53, 548, 66, 591, 603, 51],⟨areaIndex (1,5,6),false,(93171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[538, 31, 45, 592, 607, 42, 585],⟨areaIndex (1,2,6),true,(310751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[65, 546, 589, 71, 597, 541],⟨areaIndex (0,4,7),false,(24103/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[66, 547, 590, 72, 48, 540],⟨areaIndex (0,5,7),false,(322727/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[67, 548, 591, 73, 608, 7, 533],⟨areaIndex (1,4,7),false,(565403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[68, 549, 592, 74, 608, 4, 532],⟨areaIndex (1,5,7),false,(672467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,6, false⟩,[69, 550, 593, 75, 608, 532],⟨areaIndex (1,6,7),false,(461267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[70, 551, 594, 76, 53, 555, 552],⟨areaIndex (5,7,8),true,(127037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[71, 552, 595, 77, 21, 38],⟨areaIndex (5,7,9),true,(25933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[72, 553, 596, 78, 21, 83],⟨areaIndex (7,8,9),true,(93071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[541, 576, 589, 8, 18, 572, 555],⟨areaIndex (6,8,9),true,(80289/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(80289/500000)⟩, ⟨areaIndex (7,8,9),true,(93071/1000000)⟩, ⟨areaIndex (5,7,9),true,(25933/200000)⟩,
   ⟨areaIndex (5,7,8),true,(127037/1000000)⟩, ⟨areaIndex (1,6,7),false,(461267/1000000)⟩, ⟨areaIndex (1,5,7),false,(672467/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(565403/1000000)⟩, ⟨areaIndex (0,5,7),false,(322727/500000)⟩, ⟨areaIndex (0,4,7),false,(24103/40000)⟩,
   ⟨areaIndex (1,2,6),true,(310751/1000000)⟩, ⟨areaIndex (1,5,6),false,(93171/500000)⟩, ⟨areaIndex (1,2,7),true,(138453/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[6, 561, 33, 592, 610, 550, 79],⟨areaIndex (0,8,9),false,(304721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[7, 562, 34, 593, 7],⟨areaIndex (1,7,8),false,(379403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 563, 35, 594, 22, 41],⟨areaIndex (4,8,9),true,(74339/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[543, 42, 43, 24, 616, 609, 58],⟨areaIndex (0,6,7),true,(300549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[544, 43, 44, 25, 614, 554],⟨areaIndex (0,7,9),false,(108959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[545, 2, 24, 597, 620, 30],⟨areaIndex (0,4,8),true,(50691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[546, 3, 25, 598, 619, 612, 61],⟨areaIndex (0,6,8),true,(67407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,5, false⟩,[12, 74, 42, 597, 601, 23],⟨areaIndex (3,5,6),true,(90081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[13, 75, 43, 598, 30, 23],⟨areaIndex (4,5,6),true,(100799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[71, 568, 21, 599, 619, 557, 8],⟨areaIndex (0,6,9),false,(620331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[23, 39, 590, 593, 627, 626, 625],⟨areaIndex (0,1,7),true,(27961/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[24, 40, 591, 594, 620, 39],⟨areaIndex (0,2,7),true,(38661/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(38661/250000)⟩, ⟨areaIndex (0,1,7),true,(27961/250000)⟩, ⟨areaIndex (0,6,9),false,(620331/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(100799/1000000)⟩, ⟨areaIndex (3,5,6),true,(90081/500000)⟩, ⟨areaIndex (0,6,8),true,(67407/500000)⟩,
   ⟨areaIndex (0,4,8),true,(50691/500000)⟩, ⟨areaIndex (0,7,9),false,(108959/500000)⟩, ⟨areaIndex (0,6,7),true,(300549/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(74339/500000)⟩, ⟨areaIndex (1,7,8),false,(379403/1000000)⟩, ⟨areaIndex (0,8,9),false,(304721/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[25, 41, 592, 595, 496, 584],⟨areaIndex (3,5,7),false,(603249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[26, 42, 593, 596, 547, 543],⟨areaIndex (4,5,7),false,(402919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[27, 43, 594, 597, 591, 6, 5],⟨areaIndex (5,6,7),true,(173/1600)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 18, 47, 584, 631, 629, 4],⟨areaIndex (0,1,8),true,(112383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 19, 577, 54, 44, 43, 4],⟨areaIndex (0,2,8),true,(4433/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 20, 578, 55, 569, 24],⟨areaIndex (0,5,8),false,(420089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 21, 579, 56, 71, 70, 29],⟨areaIndex (1,2,8),true,(85221/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 22, 580, 57, 560, 24],⟨areaIndex (1,5,8),false,(449663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[549, 576, 17, 58, 64, 5, 575],⟨areaIndex (6,7,8),true,(141863/1000000)⟩⟩, .regular ⟨.polynomial 91,[4, 15, 600],⟨areaIndex (0,2,4),true,(274511/500000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 56, 583],⟨areaIndex (0,4,7),true,(58703/125000)⟩⟩, .regular ⟨.polynomial 48,[625, 19, 8],⟨areaIndex (0,5,7),true,(250837/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(250837/500000)⟩, ⟨areaIndex (0,4,7),true,(58703/125000)⟩, ⟨areaIndex (0,2,4),true,(274511/500000)⟩,
   ⟨areaIndex (6,7,8),true,(141863/1000000)⟩, ⟨areaIndex (1,5,8),false,(449663/1000000)⟩, ⟨areaIndex (1,2,8),true,(85221/250000)⟩,
   ⟨areaIndex (0,5,8),false,(420089/1000000)⟩, ⟨areaIndex (0,2,8),true,(4433/12500)⟩, ⟨areaIndex (0,1,8),true,(112383/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(173/1600)⟩, ⟨areaIndex (4,5,7),false,(402919/1000000)⟩, ⟨areaIndex (3,5,7),false,(603249/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 49,[626, 17, 583],⟨areaIndex (0,5,8),true,(160407/500000)⟩⟩, .regular ⟨.polynomial 1,[21, 623, 580],⟨areaIndex (0,6,9),true,(486549/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 624, 581],⟨areaIndex (0,6,7),false,(434331/1000000)⟩⟩, .regular ⟨.polynomial 96,[61, 625, 28],⟨areaIndex (0,8,9),true,(461313/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 620, 607],⟨areaIndex (1,2,4),true,(131721/250000)⟩⟩, .regular ⟨.polynomial 3,[38, 619, 606],⟨areaIndex (1,2,5),true,(496751/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[44, 620, 21],⟨areaIndex (1,4,5),true,(42529/125000)⟩⟩, .regular ⟨.polynomial 4,[621, 66, 16],⟨areaIndex (1,5,7),true,(257387/500000)⟩⟩,
   .regular ⟨.polynomial 50,[622, 44, 591],⟨areaIndex (1,5,8),true,(170511/500000)⟩⟩, .regular ⟨.polynomial 52,[64, 607, 35],⟨areaIndex (2,5,9),true,(405229/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[609, 608, 35],⟨areaIndex (2,8,9),true,(279071/1000000)⟩⟩, .regular ⟨.polynomial 54,[604, 67, 38],⟨areaIndex (3,5,7),true,(101557/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(101557/250000)⟩, ⟨areaIndex (2,8,9),true,(279071/1000000)⟩, ⟨areaIndex (2,5,9),true,(405229/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(170511/500000)⟩, ⟨areaIndex (1,5,7),true,(257387/500000)⟩, ⟨areaIndex (1,4,5),true,(42529/125000)⟩,
   ⟨areaIndex (1,2,5),true,(496751/1000000)⟩, ⟨areaIndex (1,2,4),true,(131721/250000)⟩, ⟨areaIndex (0,8,9),true,(461313/1000000)⟩,
   ⟨areaIndex (0,6,7),false,(434331/1000000)⟩, ⟨areaIndex (0,6,9),true,(486549/1000000)⟩, ⟨areaIndex (0,5,8),true,(160407/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 84,[74, 597, 39],⟨areaIndex (4,5,7),true,(83643/250000)⟩⟩, .regular ⟨.polynomial 55,[600, 598, 16],⟨areaIndex (4,6,7),true,(327863/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[601, 35, 38],⟨areaIndex (4,6,9),true,(25141/62500)⟩⟩, .regular ⟨.polynomial 85,[8, 24, 629, 2, 44],⟨areaIndex (4,5,6),true,(4039/40000)⟩⟩,
   .regular ⟨.polynomial 58,[617, 596, 6, 599, 496],⟨areaIndex (5,6,9),true,(72841/500000)⟩⟩, .regular ⟨.polynomial 77,[30, 80, 639, 62, 49],⟨areaIndex (1,7,9),true,(102807/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[19, 597, 640, 4, 15],⟨areaIndex (4,7,9),true,(170759/1000000)⟩⟩, .regular ⟨.polynomial 60,[635, 46, 10, 604, 41],⟨areaIndex (4,5,8),true,(114731/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[642, 44, 16, 599, 34],⟨areaIndex (7,8,9),true,(93233/1000000)⟩⟩, .regular ⟨.polynomial 79,[601, 16, 10, 14, 11, 637, 585],⟨areaIndex (2,5,8),true,(26189/125000)⟩⟩,
   .regular ⟨.polynomial 80,[652, 4, 7, 35, 20, 67, 596],⟨areaIndex (1,6,7),true,(317161/1000000)⟩⟩, .regular ⟨.polynomial 62,[23, 626, 50, 25, 22, 627, 581],⟨areaIndex (0,7,8),true,(34611/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(34611/125000)⟩, ⟨areaIndex (1,6,7),true,(317161/1000000)⟩, ⟨areaIndex (2,5,8),true,(26189/125000)⟩,
   ⟨areaIndex (7,8,9),true,(93233/1000000)⟩, ⟨areaIndex (4,5,8),true,(114731/1000000)⟩, ⟨areaIndex (4,7,9),true,(170759/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(102807/1000000)⟩, ⟨areaIndex (5,6,9),true,(72841/500000)⟩, ⟨areaIndex (4,5,6),true,(4039/40000)⟩,
   ⟨areaIndex (4,6,9),true,(25141/62500)⟩, ⟨areaIndex (4,6,7),true,(327863/1000000)⟩, ⟨areaIndex (4,5,7),true,(83643/250000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 64,[16, 627, 51, 19, 15, 628, 582],⟨areaIndex (1,7,8),true,(277429/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 628, 52, 67, 618, 629, 583],⟨areaIndex (3,7,8),true,(3731/20000)⟩⟩,
   .regular ⟨.polynomial 99,[663, 611, 46, 642, 39, 613, 54],⟨areaIndex (0,4,8),true,(12737/125000)⟩⟩, .regular ⟨.polynomial 68,[69, 54, 631, 620, 634, 7, 507],⟨areaIndex (3,4,7),true,(224539/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 4, 613],⟨areaIndex (0,4,7),true,(58973/125000)⟩⟩, .regular ⟨.polynomial 30,[5, 651, 8],⟨areaIndex (0,8,9),true,(463121/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[68, 644, 14],⟨areaIndex (1,4,5),true,(42551/125000)⟩⟩, .regular ⟨.polynomial 34,[647, 6, 616],⟨areaIndex (1,4,7),true,(463429/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 14, 13],⟨areaIndex (1,4,9),true,(147399/200000)⟩⟩, .regular ⟨.polynomial 36,[8, 15, 12],⟨areaIndex (1,8,9),true,(473469/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[637, 12, 14],⟨areaIndex (2,4,5),true,(417243/1000000)⟩⟩, .regular ⟨.polynomial 100,[634, 633, 14],⟨areaIndex (2,8,9),true,(279233/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(279233/1000000)⟩, ⟨areaIndex (2,4,5),true,(417243/1000000)⟩, ⟨areaIndex (1,8,9),true,(473469/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(147399/200000)⟩, ⟨areaIndex (1,4,7),true,(463429/1000000)⟩, ⟨areaIndex (1,4,5),true,(42551/125000)⟩,
   ⟨areaIndex (0,8,9),true,(463121/1000000)⟩, ⟨areaIndex (0,4,7),true,(58973/125000)⟩, ⟨areaIndex (3,4,7),true,(224539/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12737/125000)⟩, ⟨areaIndex (3,7,8),true,(3731/20000)⟩, ⟨areaIndex (1,7,8),true,(277429/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 90,[629, 10, 63],⟨areaIndex (3,5,7),true,(406587/1000000)⟩⟩, .regular ⟨.polynomial 72,[17, 622, 64],⟨areaIndex (4,5,7),true,(20923/62500)⟩⟩,
   .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [24, 68] ⟨areaIndex (1,4,6),true,(4583/31250)⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(582757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[616, 24, 666, 670, 48, 656, 31],⟨areaIndex (1,6,8),true,(155063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[615, 22, 663, 12, 682, 36, 660],⟨areaIndex (1,2,7),true,(69423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[48, 625, 59, 668, 680, 46],⟨areaIndex (1,5,6),false,(185223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[615, 26, 41, 669, 684, 37, 662],⟨areaIndex (1,2,6),true,(316197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[58, 623, 666, 64, 674, 618],⟨areaIndex (0,4,7),false,(120459/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[59, 624, 667, 65, 684, 6, 609],⟨areaIndex (1,4,7),false,(282533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[60, 625, 668, 66, 684, 3, 608],⟨areaIndex (1,5,7),false,(672029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[61, 626, 669, 67, 46, 630, 627],⟨areaIndex (5,7,8),true,(127153/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(127153/1000000)⟩, ⟨areaIndex (1,5,7),false,(672029/1000000)⟩, ⟨areaIndex (1,4,7),false,(282533/500000)⟩,
   ⟨areaIndex (0,4,7),false,(120459/200000)⟩, ⟨areaIndex (1,2,6),true,(316197/1000000)⟩, ⟨areaIndex (1,5,6),false,(185223/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(69423/500000)⟩, ⟨areaIndex (1,6,8),true,(155063/1000000)⟩, ⟨areaIndex (2,3,4),false,(582757/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(4583/31250)⟩, ⟨areaIndex (4,5,7),true,(20923/62500)⟩, ⟨areaIndex (3,5,7),true,(406587/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[62, 627, 670, 68, 18, 72],⟨areaIndex (7,8,9),true,(1461/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[615, 650, 663, 5, 15, 13, 629],⟨areaIndex (6,8,9),true,(80463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[4, 635, 25, 666, 684, 624, 69],⟨areaIndex (0,8,9),false,(7609/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 636, 26, 667, 18, 32],⟨areaIndex (4,8,9),true,(747/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[616, 33, 34, 20, 689, 682, 50],⟨areaIndex (0,6,7),true,(303373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[617, 34, 35, 21, 687, 627],⟨areaIndex (0,7,9),false,(53817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,5, false⟩,[7, 63, 31, 668, 672, 17],⟨areaIndex (3,5,6),true,(180533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[8, 64, 32, 669, 24, 17],⟨areaIndex (4,5,6),true,(12637/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[60, 639, 15, 670, 690, 628, 5],⟨areaIndex (0,6,9),false,(38743/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[17, 29, 661, 664, 698, 697, 696],⟨areaIndex (0,1,7),true,(2797/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 30, 662, 665, 566, 654],⟨areaIndex (3,5,7),false,(60267/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 31, 663, 666, 617, 613],⟨areaIndex (4,5,7),false,(10067/25000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(10067/25000)⟩, ⟨areaIndex (3,5,7),false,(60267/100000)⟩, ⟨areaIndex (0,1,7),true,(2797/25000)⟩,
   ⟨areaIndex (0,6,9),false,(38743/62500)⟩, ⟨areaIndex (4,5,6),true,(12637/125000)⟩, ⟨areaIndex (3,5,6),true,(180533/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(53817/250000)⟩, ⟨areaIndex (0,6,7),true,(303373/1000000)⟩, ⟨areaIndex (4,8,9),true,(747/5000)⟩,
   ⟨areaIndex (0,8,9),false,(7609/12500)⟩, ⟨areaIndex (6,8,9),true,(80463/500000)⟩, ⟨areaIndex (7,8,9),true,(1461/15625)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[20, 32, 664, 667, 661, 5, 4],⟨areaIndex (5,6,7),true,(108261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 13, 35, 654, 701, 699, 3],⟨areaIndex (0,1,8),true,(112423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 14, 647, 42, 57, 56, 20],⟨areaIndex (1,2,8),true,(172017/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[3, 15, 648, 43, 628, 16],⟨areaIndex (1,5,8),false,(44927/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[617, 644, 12, 44, 50, 3, 643],⟨areaIndex (6,7,8),true,(70973/500000)⟩⟩, .regular ⟨.polynomial 1,[12, 687, 644],⟨areaIndex (0,6,9),true,(489373/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 688, 645],⟨areaIndex (0,6,7),false,(13559/31250)⟩⟩, .regular ⟨.polynomial 96,[43, 689, 18],⟨areaIndex (0,8,9),true,(14481/31250)⟩⟩,
   .regular ⟨.polynomial 2,[5, 684, 671],⟨areaIndex (1,2,4),true,(265017/500000)⟩⟩, .regular ⟨.polynomial 76,[30, 683, 13],⟨areaIndex (1,4,5),true,(21297/62500)⟩⟩,
   .regular ⟨.polynomial 4,[684, 47, 9],⟨areaIndex (1,5,7),true,(259211/500000)⟩⟩, .regular ⟨.polynomial 50,[685, 30, 654],⟨areaIndex (1,5,8),true,(341063/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(341063/1000000)⟩, ⟨areaIndex (1,5,7),true,(259211/500000)⟩, ⟨areaIndex (1,4,5),true,(21297/62500)⟩,
   ⟨areaIndex (1,2,4),true,(265017/500000)⟩, ⟨areaIndex (0,8,9),true,(14481/31250)⟩, ⟨areaIndex (0,6,7),false,(13559/31250)⟩,
   ⟨areaIndex (0,6,9),true,(489373/1000000)⟩, ⟨areaIndex (6,7,8),true,(70973/500000)⟩, ⟨areaIndex (1,5,8),false,(44927/100000)⟩,
   ⟨areaIndex (1,2,8),true,(172017/500000)⟩, ⟨areaIndex (0,1,8),true,(112423/1000000)⟩, ⟨areaIndex (5,6,7),true,(108261/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 84,[52, 657, 24],⟨areaIndex (4,5,7),true,(83721/250000)⟩⟩, .regular ⟨.polynomial 55,[660, 658, 8],⟨areaIndex (4,6,7),true,(163973/500000)⟩⟩,
   .regular ⟨.polynomial 85,[4, 13, 688, 1, 27],⟨areaIndex (4,5,6),true,(101237/1000000)⟩⟩, .regular ⟨.polynomial 77,[17, 56, 697, 43, 30],⟨areaIndex (1,7,9),true,(103277/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[47, 655, 698, 2, 9],⟨areaIndex (4,7,9),true,(85707/500000)⟩⟩, .regular ⟨.polynomial 98,[699, 27, 9, 656, 20],⟨areaIndex (7,8,9),true,(2927/31250)⟩⟩,
   .regular ⟨.polynomial 64,[7, 681, 30, 9, 6, 682, 636],⟨areaIndex (1,7,8),true,(34869/125000)⟩⟩, .regular ⟨.polynomial 34,[695, 0, 664],⟨areaIndex (1,4,7),true,(58119/125000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 4, 3],⟨areaIndex (1,4,9),true,(739643/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 5, 3],⟨areaIndex (1,8,9),true,(475893/1000000)⟩⟩,
   .support 73 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [8, 36] ⟨areaIndex (1,4,6),true,(146801/1000000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[659, 8, 709, 713, 21, 699, 11],⟨areaIndex (1,6,8),true,(31019/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(31019/200000)⟩, ⟨areaIndex (1,4,6),true,(146801/1000000)⟩, ⟨areaIndex (1,8,9),true,(475893/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(739643/1000000)⟩, ⟨areaIndex (1,4,7),true,(58119/125000)⟩, ⟨areaIndex (1,7,8),true,(34869/125000)⟩,
   ⟨areaIndex (7,8,9),true,(2927/31250)⟩, ⟨areaIndex (4,7,9),true,(85707/500000)⟩, ⟨areaIndex (1,7,9),true,(103277/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(101237/1000000)⟩, ⟨areaIndex (4,6,7),true,(163973/500000)⟩, ⟨areaIndex (4,5,7),true,(83721/250000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[27, 663, 706, 31, 723, 1, 648],⟨areaIndex (1,4,7),false,(141207/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[0, 670, 6, 701, 719, 659, 31],⟨areaIndex (0,8,9),false,(608169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[1, 671, 7, 702, 5, 9],⟨areaIndex (4,8,9),true,(150007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[651, 10, 11, 7, 724, 717, 21],⟨areaIndex (0,6,7),true,(305579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[652, 1, 6, 704, 725, 718, 22],⟨areaIndex (0,6,8),true,(847/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[25, 672, 5, 703, 723, 661, 3],⟨areaIndex (0,6,9),false,(619547/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[716, 1, 673],⟨areaIndex (0,5,8),true,(4019/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[1, 670, 713, 3, 0, 674, 671],⟨areaIndex (5,7,8),true,(127303/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(127303/1000000)⟩, ⟨areaIndex (0,5,8),true,(4019/12500)⟩, ⟨areaIndex (0,6,9),false,(619547/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(847/6250)⟩, ⟨areaIndex (0,6,7),true,(305579/1000000)⟩, ⟨areaIndex (4,8,9),true,(150007/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(608169/1000000)⟩, ⟨areaIndex (1,4,7),false,(141207/250000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(127303/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hsub : exported.all (state53.contains) = true := by decide +kernel
  intro e he
  exact hb54 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlpStage2
