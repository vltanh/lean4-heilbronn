module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpHL-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphlStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((131501/1000000),(328289/1000000)), ((146389/1000000),(225587/500000)), ((677359/1000000),(106701/125000)), ((460631/1000000),(30671/40000)), ((677359/1000000),(106701/125000)), ((284993/500000),(1533549/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36479/100000),(133593/200000)), ((28061/125000),(528183/1000000)), ((437631/1000000),(115873/200000)), ((137143/200000),(414961/500000)), ((213493/250000),(1)), ((26299/200000),(437639/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(408631458967/2000000000000)⟩, ⟨areaIndex (4,5,7),false,(1237373131599/2000000000000)⟩, ⟨areaIndex (3,4,8),false,(270373908233/1000000000000)⟩,
   ⟨areaIndex (3,4,5),false,(13084007571/25000000000)⟩, ⟨areaIndex (2,5,9),false,(1087663213711/2000000000000)⟩, ⟨areaIndex (2,5,8),false,(276056693989/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(322641/1000000)⟩, ⟨areaIndex (2,4,8),false,(415977/1000000)⟩, ⟨areaIndex (2,4,5),false,(106701/125000)⟩,
   ⟨areaIndex (2,3,5),false,(191693731701/250000000000)⟩, ⟨areaIndex (2,3,4),false,(322641/1000000)⟩, ⟨areaIndex (1,5,9),false,(1437185366581/2000000000000)⟩,
   ⟨areaIndex (1,5,8),false,(189093127343/400000000000)⟩, ⟨areaIndex (1,4,9),false,(15675821997/20000000000)⟩, ⟨areaIndex (1,4,5),false,(759750129133/1000000000000)⟩,
   ⟨areaIndex (1,3,8),false,(7178443183/12500000000)⟩, ⟨areaIndex (1,3,5),false,(766774725587/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(60902975793/100000000000)⟩,
   ⟨areaIndex (1,2,9),false,(309506615941/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(1084554990231/2000000000000)⟩, ⟨areaIndex (1,2,4),false,(707219/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(1270547/2000000)⟩, ⟨areaIndex (0,4,9),false,(54281507603/62500000000)⟩, ⟨areaIndex (0,4,5),false,(135568635447/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(1270547/2000000)⟩, ⟨areaIndex (0,2,5),false,(135568635447/250000000000)⟩, ⟨areaIndex (0,2,4),false,(106701/125000)⟩,
   ⟨areaIndex (0,2,3),false,(43911509843/62500000000)⟩, ⟨areaIndex (0,1,7),false,(309472537441/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(131530620641/250000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(844221879661/2000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(48997/500000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(226708017613/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(11915992429/25000000000)⟩, ⟨areaIndex (2,3,4),true,(18299/125000)⟩,
   ⟨areaIndex (1,5,8),true,(266384995747/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(52064786723/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(120070087823/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(18588490157/62500000000)⟩, ⟨areaIndex (0,2,8),true,(385775161293/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(677359/1000000)⟩, ⟨areaIndex (0,2,3),true,(35444016767/100000000000)⟩, ⟨areaIndex (0,1,8),true,(138679747377/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21621208597/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (408631458967/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (1237373131599/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (270373908233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (13084007571/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1087663213711/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (276056693989/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (322641/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (415977/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (106701/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191693731701/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (322641/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1437185366581/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (189093127343/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (15675821997/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (759750129133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (7178443183/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (766774725587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (60902975793/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (309506615941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (1084554990231/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (707219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1270547/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54281507603/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (135568635447/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1270547/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (135568635447/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (106701/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43911509843/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (309472537441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (131530620641/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (844221879661/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (48997/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (226708017613/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (11915992429/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (18299/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (266384995747/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (52064786723/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (120070087823/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (18588490157/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (385775161293/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (677359/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (35444016767/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (138679747377/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21621208597/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 7 2 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,5,8)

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

def terms19 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 4) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 7 0 2 4 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 2 3 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 0 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 7 0 2 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 5 8 2 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (4,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,2,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 1 3 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,3,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[49, 48, 33],⟨areaIndex (1,4,5),true,(14137/31250)⟩⟩, .regular ⟨.polynomial 1,[48, 40, 45, 44, 10],⟨areaIndex (2,4,9),true,(137439/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 40, 47, 43, 7],⟨areaIndex (2,3,7),true,(59237/500000)⟩⟩, .regular ⟨.polynomial 3,[46, 41, 45, 44, 8],⟨areaIndex (2,4,7),true,(66703/500000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 40, 48, 41, 14],⟨areaIndex (3,5,9),true,(21781/100000)⟩⟩, .regular ⟨.polynomial 5,[73, 38, 62, 4, 28],⟨areaIndex (1,4,8),true,(14333/125000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 39, 63, 49, 29],⟨areaIndex (2,4,8),true,(235187/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 40, 64, 44, 30],⟨areaIndex (3,4,8),true,(19771/200000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 40, 64, 41, 31],⟨areaIndex (4,8,9),true,(154759/1000000)⟩⟩, .regular ⟨.polynomial 9,[70, 42, 66, 49, 16],⟨areaIndex (0,5,8),true,(148623/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 4, 48, 9, 50, 60, 30],⟨areaIndex (5,7,8),true,(13907/125000)⟩⟩, .regular ⟨.polynomial 11,[80, 44, 63, 68, 78, 3, 35],⟨areaIndex (1,4,8),true,(26307/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(26307/200000)⟩, ⟨areaIndex (5,7,8),true,(13907/125000)⟩, ⟨areaIndex (0,5,8),true,(148623/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(154759/1000000)⟩, ⟨areaIndex (3,4,8),true,(19771/200000)⟩, ⟨areaIndex (2,4,8),true,(235187/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(14333/125000)⟩, ⟨areaIndex (3,5,9),true,(21781/100000)⟩, ⟨areaIndex (2,4,7),true,(66703/500000)⟩,
   ⟨areaIndex (2,3,7),true,(59237/500000)⟩, ⟨areaIndex (2,4,9),true,(137439/1000000)⟩, ⟨areaIndex (1,4,5),true,(14137/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 42, 48, 53, 56, 46, 18],⟨areaIndex (3,5,7),true,(9339/62500)⟩⟩, .regular ⟨.polynomial 13,[45, 51, 52, 44, 11, 2, 21],⟨areaIndex (7,8,9),true,(47149/500000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 4, 47],⟨areaIndex (0,4,5),true,(334623/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 63, 48],⟨areaIndex (1,4,5),true,(490919/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 54, 5],⟨areaIndex (2,5,8),true,(37157/125000)⟩⟩, .regular ⟨.polynomial 17,[9, 52, 50],⟨areaIndex (3,4,5),true,(56971/200000)⟩⟩,
   .regular ⟨.polynomial 18,[57],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 19 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [4, 20] ⟨areaIndex (0,5,7),true,(529/4000)⟩,
   .support 20 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [85, 48] ⟨areaIndex (0,7,8),true,(96727/1000000)⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(334623/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,5),false,(143029/200000)⟩⟩, .regular ⟨.polynomial 23,[66],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(143029/200000)⟩, ⟨areaIndex (0,2,5),true,(334623/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(96727/1000000)⟩, ⟨areaIndex (0,5,7),true,(529/4000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩,
   ⟨areaIndex (3,4,5),true,(56971/200000)⟩, ⟨areaIndex (2,5,8),true,(37157/125000)⟩, ⟨areaIndex (1,4,5),true,(490919/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(334623/1000000)⟩, ⟨areaIndex (7,8,9),true,(47149/500000)⟩, ⟨areaIndex (3,5,7),true,(9339/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[53, 75, 83, 90, 14, 72, 59],⟨areaIndex (5,7,8),true,(3337/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[52, 22, 84, 87, 82, 18, 17],⟨areaIndex (4,7,8),true,(28149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[49, 59, 16, 83, 52, 51],⟨areaIndex (0,2,8),false,(653821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[50, 60, 17, 84, 49, 48],⟨areaIndex (0,8,9),false,(679557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[51, 61, 18, 85, 92, 75, 74],⟨areaIndex (2,3,8),true,(238709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[52, 62, 19, 86, 7, 37],⟨areaIndex (2,5,8),false,(503433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[53, 63, 20, 87, 90, 12],⟨areaIndex (3,4,8),true,(99859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[54, 64, 21, 88, 89, 67, 26],⟨areaIndex (3,8,9),true,(146303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[53, 62, 87, 12, 92, 14, 68],⟨areaIndex (3,4,7),true,(151011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 19, 88, 12, 103, 87, 86],⟨areaIndex (1,2,7),true,(59227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[54, 30, 84, 0, 99, 95, 91],⟨areaIndex (0,7,8),true,(140117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[52, 2, 85, 86, 87, 19],⟨areaIndex (1,5,7),true,(38617/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(38617/250000)⟩, ⟨areaIndex (0,7,8),true,(140117/1000000)⟩, ⟨areaIndex (1,2,7),true,(59227/500000)⟩,
   ⟨areaIndex (3,4,7),true,(151011/1000000)⟩, ⟨areaIndex (3,8,9),true,(146303/1000000)⟩, ⟨areaIndex (3,4,8),true,(99859/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(503433/1000000)⟩, ⟨areaIndex (2,3,8),true,(238709/1000000)⟩, ⟨areaIndex (0,8,9),false,(679557/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(653821/1000000)⟩, ⟨areaIndex (4,7,8),true,(28149/250000)⟩, ⟨areaIndex (5,7,8),true,(3337/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[52, 23, 0, 87, 89, 80, 75],⟨areaIndex (2,7,9),true,(115559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 24, 78, 34, 107, 106, 104],⟨areaIndex (0,1,7),true,(29297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[46, 71, 21, 31, 16, 23],⟨areaIndex (0,5,8),true,(19123/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 14, 77, 80, 85, 10],⟨areaIndex (2,3,7),true,(132147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 15, 78, 81, 83, 33],⟨areaIndex (2,4,7),true,(3433/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 16, 79, 82, 85, 36, 9],⟨areaIndex (3,7,9),true,(125903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[12, 17, 80, 83, 40, 74, 33],⟨areaIndex (4,7,9),true,(96613/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[46, 76, 78, 12, 112, 111, 110],⟨areaIndex (0,1,8),true,(73973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[47, 77, 79, 13, 108, 107, 22],⟨areaIndex (0,2,8),true,(399047/1000000)⟩⟩, .regular ⟨.polynomial 24,[83, 19],⟨areaIndex (2,4,5),true,(356223/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 105, 97],⟨areaIndex (0,1,3),true,(75797/250000)⟩⟩, .regular ⟨.polynomial 26,[106, 102, 5],⟨areaIndex (0,3,9),true,(311903/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(311903/1000000)⟩, ⟨areaIndex (0,1,3),true,(75797/250000)⟩, ⟨areaIndex (2,4,5),true,(356223/500000)⟩,
   ⟨areaIndex (0,2,8),true,(399047/1000000)⟩, ⟨areaIndex (0,1,8),true,(73973/500000)⟩, ⟨areaIndex (4,7,9),true,(96613/500000)⟩,
   ⟨areaIndex (3,7,9),true,(125903/1000000)⟩, ⟨areaIndex (2,4,7),true,(3433/20000)⟩, ⟨areaIndex (2,3,7),true,(132147/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19123/125000)⟩, ⟨areaIndex (0,1,7),true,(29297/250000)⟩, ⟨areaIndex (2,7,9),true,(115559/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[105, 9, 81],⟨areaIndex (0,4,5),true,(42373/125000)⟩⟩, .regular ⟨.polynomial 28,[100, 99, 16],⟨areaIndex (1,3,4),true,(337011/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[91, 88, 25],⟨areaIndex (2,5,8),true,(7987/25000)⟩⟩, .regular ⟨.polynomial 30,[92, 14, 81],⟨areaIndex (2,5,9),true,(301559/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 87, 85],⟨areaIndex (3,4,5),true,(285859/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 37, 120, 3, 69],⟨areaIndex (0,1,4),true,(234987/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[117, 95, 32, 13, 62],⟨areaIndex (0,2,7),true,(70543/500000)⟩⟩, .regular ⟨.polynomial 1,[102, 3, 99, 9, 32],⟨areaIndex (2,4,9),true,(77189/500000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 94, 49, 97, 26],⟨areaIndex (2,4,7),true,(175057/1000000)⟩⟩, .regular ⟨.polynomial 6,[120, 90, 114, 11, 80],⟨areaIndex (2,4,8),true,(238351/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[118, 91, 115, 5, 81],⟨areaIndex (3,4,8),true,(100031/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 95, 3, 6, 40],⟨areaIndex (2,3,4),true,(153103/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(153103/1000000)⟩, ⟨areaIndex (3,4,8),true,(100031/1000000)⟩, ⟨areaIndex (2,4,8),true,(238351/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(175057/1000000)⟩, ⟨areaIndex (2,4,9),true,(77189/500000)⟩, ⟨areaIndex (0,2,7),true,(70543/500000)⟩,
   ⟨areaIndex (0,1,4),true,(234987/1000000)⟩, ⟨areaIndex (3,4,5),true,(285859/1000000)⟩, ⟨areaIndex (2,5,9),true,(301559/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(7987/25000)⟩, ⟨areaIndex (1,3,4),true,(337011/1000000)⟩, ⟨areaIndex (0,4,5),true,(42373/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[38, 93, 11, 9, 68],⟨areaIndex (0,5,8),true,(2552/15625)⟩⟩, .regular ⟨.polynomial 36,[15, 23, 12, 27, 39, 111, 87],⟨areaIndex (1,5,7),true,(36261/200000)⟩⟩,
   .regular ⟨.polynomial 37,[98, 28, 6, 113, 106, 112, 38],⟨areaIndex (1,7,9),true,(6949/62500)⟩⟩, .regular ⟨.polynomial 38,[123, 104, 30, 41, 122, 17, 40],⟨areaIndex (0,4,7),true,(40397/200000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 123, 15, 24, 42, 31, 90],⟨areaIndex (3,5,7),true,(11831/62500)⟩⟩, .regular ⟨.polynomial 11,[18, 98, 117, 122, 132, 6, 89],⟨areaIndex (1,4,8),true,(8453/62500)⟩⟩,
   .regular ⟨.polynomial 40,[11, 125, 26],⟨areaIndex (0,2,3),true,(366233/1000000)⟩⟩, .regular ⟨.polynomial 14,[124, 6, 100],⟨areaIndex (0,4,5),true,(21833/62500)⟩⟩,
   .regular ⟨.polynomial 41,[4, 123, 25],⟨areaIndex (0,4,9),true,(488211/1000000)⟩⟩, .regular ⟨.polynomial 42,[35, 119, 12],⟨areaIndex (1,2,4),true,(386511/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 118, 103],⟨areaIndex (1,4,5),true,(61829/125000)⟩⟩, .regular ⟨.polynomial 17,[12, 106, 104],⟨areaIndex (3,4,5),true,(286031/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(286031/1000000)⟩, ⟨areaIndex (1,4,5),true,(61829/125000)⟩, ⟨areaIndex (1,2,4),true,(386511/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(488211/1000000)⟩, ⟨areaIndex (0,4,5),true,(21833/62500)⟩, ⟨areaIndex (0,2,3),true,(366233/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(8453/62500)⟩, ⟨areaIndex (3,5,7),true,(11831/62500)⟩, ⟨areaIndex (0,4,7),true,(40397/200000)⟩,
   ⟨areaIndex (1,7,9),true,(6949/62500)⟩, ⟨areaIndex (1,5,7),true,(36261/200000)⟩, ⟨areaIndex (0,5,8),true,(2552/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[16],⟨areaIndex (2,4,5),false,(422811/500000)⟩⟩, .regular ⟨.polynomial 18,[21],⟨areaIndex (4,5,9),false,(698441/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(21833/62500)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(713969/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[30],⟨areaIndex (2,3,4),false,(143777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[104, 37, 136, 22, 134, 19, 18],⟨areaIndex (4,7,8),true,(113651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[105, 38, 137, 23, 17, 27, 113],⟨areaIndex (5,7,8),true,(68103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[105, 22, 15, 24, 31, 123, 115],⟨areaIndex (3,7,9),true,(34473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[53, 118, 45, 25, 11, 24, 71],⟨areaIndex (4,7,9),true,(25243/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[104, 114, 20, 138, 14, 21, 127],⟨areaIndex (2,3,8),true,(245141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[105, 115, 21, 139, 7, 9],⟨areaIndex (2,5,8),false,(99133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[106, 116, 22, 140, 143, 11],⟨areaIndex (3,4,8),true,(100061/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(100061/1000000)⟩, ⟨areaIndex (2,5,8),false,(99133/200000)⟩, ⟨areaIndex (2,3,8),true,(245141/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(25243/125000)⟩, ⟨areaIndex (3,7,9),true,(34473/250000)⟩, ⟨areaIndex (5,7,8),true,(68103/500000)⟩,
   ⟨areaIndex (4,7,8),true,(113651/1000000)⟩, ⟨areaIndex (2,3,4),false,(143777/500000)⟩, ⟨areaIndex (2,3,5),false,(713969/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(21833/62500)⟩, ⟨areaIndex (4,5,9),false,(698441/1000000)⟩, ⟨areaIndex (2,4,5),false,(422811/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[107, 117, 23, 141, 15, 116],⟨areaIndex (4,8,9),true,(3903/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[107, 4, 140, 21, 155, 15, 138],⟨areaIndex (1,2,7),true,(124429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[106, 29, 136, 0, 42, 41, 143],⟨areaIndex (0,7,8),true,(73423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[103, 22, 25, 138, 140, 131, 35],⟨areaIndex (2,7,9),true,(23659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[99, 118, 25, 26, 38, 16, 124],⟨areaIndex (3,4,7),true,(77223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 24, 130, 49, 159, 42, 156],⟨areaIndex (0,1,7),true,(60189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[17, 123, 39, 32, 15, 22],⟨areaIndex (0,5,8),true,(42599/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 129, 132, 137, 9],⟨areaIndex (2,3,7),true,(5417/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 130, 133, 46, 34],⟨areaIndex (2,4,7),true,(89197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 14, 131, 134, 37, 125, 8],⟨areaIndex (4,7,9),true,(102469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[97, 127, 129, 10, 47, 40, 161],⟨areaIndex (0,1,8),true,(7779/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[98, 128, 130, 11, 28, 158, 20],⟨areaIndex (0,2,8),true,(205311/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(205311/500000)⟩, ⟨areaIndex (0,1,8),true,(7779/50000)⟩, ⟨areaIndex (4,7,9),true,(102469/500000)⟩,
   ⟨areaIndex (2,4,7),true,(89197/500000)⟩, ⟨areaIndex (2,3,7),true,(5417/40000)⟩, ⟨areaIndex (0,5,8),true,(42599/250000)⟩,
   ⟨areaIndex (0,1,7),true,(60189/500000)⟩, ⟨areaIndex (3,4,7),true,(77223/500000)⟩, ⟨areaIndex (2,7,9),true,(23659/200000)⟩,
   ⟨areaIndex (0,7,8),true,(73423/500000)⟩, ⟨areaIndex (1,2,7),true,(124429/1000000)⟩, ⟨areaIndex (4,8,9),true,(3903/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[134, 18],⟨areaIndex (2,4,5),true,(713501/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 156, 148],⟨areaIndex (0,1,3),true,(153189/500000)⟩⟩,
   .regular ⟨.polynomial 26,[157, 153, 18],⟨areaIndex (0,3,9),true,(80973/250000)⟩⟩, .regular ⟨.polynomial 27,[156, 8, 132],⟨areaIndex (0,4,5),true,(89099/250000)⟩⟩,
   .regular ⟨.polynomial 44,[36, 155, 6],⟨areaIndex (0,4,9),true,(499923/1000000)⟩⟩, .regular ⟨.polynomial 28,[152, 151, 12],⟨areaIndex (1,3,4),true,(170223/500000)⟩⟩,
   .regular ⟨.polynomial 29,[143, 140, 23],⟨areaIndex (2,5,8),true,(161103/500000)⟩⟩, .regular ⟨.polynomial 30,[144, 15, 133],⟨areaIndex (2,5,9),true,(60859/200000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 139, 137],⟨areaIndex (3,4,5),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 34, 172, 3, 121],⟨areaIndex (0,1,4),true,(23893/100000)⟩⟩,
   .regular ⟨.polynomial 33,[169, 147, 31, 13, 33],⟨areaIndex (0,2,7),true,(148189/1000000)⟩⟩, .regular ⟨.polynomial 1,[47, 3, 151, 10, 31],⟨areaIndex (2,4,9),true,(158191/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(158191/1000000)⟩, ⟨areaIndex (0,2,7),true,(148189/1000000)⟩, ⟨areaIndex (0,1,4),true,(23893/100000)⟩,
   ⟨areaIndex (3,4,5),true,(286061/1000000)⟩, ⟨areaIndex (2,5,9),true,(60859/200000)⟩, ⟨areaIndex (2,5,8),true,(161103/500000)⟩,
   ⟨areaIndex (1,3,4),true,(170223/500000)⟩, ⟨areaIndex (0,4,9),true,(499923/1000000)⟩, ⟨areaIndex (0,4,5),true,(89099/250000)⟩,
   ⟨areaIndex (0,3,9),true,(80973/250000)⟩, ⟨areaIndex (0,1,3),true,(153189/500000)⟩, ⟨areaIndex (2,4,5),true,(713501/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[11, 146, 50, 149, 25],⟨areaIndex (2,4,7),true,(5581/31250)⟩⟩, .regular ⟨.polynomial 6,[172, 142, 166, 12, 132],⟨areaIndex (2,4,8),true,(59633/250000)⟩⟩,
   .regular ⟨.polynomial 7,[170, 143, 167, 5, 133],⟨areaIndex (3,4,8),true,(50033/500000)⟩⟩, .regular ⟨.polynomial 8,[168, 143, 10, 144, 134],⟨areaIndex (4,8,9),true,(9883/62500)⟩⟩,
   .regular ⟨.polynomial 34,[15, 148, 4, 7, 38],⟨areaIndex (2,3,4),true,(31959/200000)⟩⟩, .regular ⟨.polynomial 35,[38, 146, 13, 10, 40],⟨areaIndex (0,5,8),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 24, 14, 28, 39, 164, 140],⟨areaIndex (1,5,7),true,(19063/100000)⟩⟩, .regular ⟨.polynomial 37,[151, 29, 7, 166, 159, 165, 38],⟨areaIndex (1,7,9),true,(60741/500000)⟩⟩,
   .regular ⟨.polynomial 38,[176, 157, 27, 41, 175, 19, 40],⟨areaIndex (0,4,7),true,(103623/500000)⟩⟩, .regular ⟨.polynomial 39,[20, 176, 17, 25, 42, 28, 143],⟨areaIndex (3,5,7),true,(98741/500000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 151, 170, 175, 185, 7, 142],⟨areaIndex (1,4,8),true,(3393/25000)⟩⟩, .regular ⟨.polynomial 45,[155, 16, 11, 154, 163, 152, 42],⟨areaIndex (5,8,9),true,(92723/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(92723/500000)⟩, ⟨areaIndex (1,4,8),true,(3393/25000)⟩, ⟨areaIndex (3,5,7),true,(98741/500000)⟩,
   ⟨areaIndex (0,4,7),true,(103623/500000)⟩, ⟨areaIndex (1,7,9),true,(60741/500000)⟩, ⟨areaIndex (1,5,7),true,(19063/100000)⟩,
   ⟨areaIndex (0,5,8),true,(34843/200000)⟩, ⟨areaIndex (2,3,4),true,(31959/200000)⟩, ⟨areaIndex (4,8,9),true,(9883/62500)⟩,
   ⟨areaIndex (3,4,8),true,(50033/500000)⟩, ⟨areaIndex (2,4,8),true,(59633/250000)⟩, ⟨areaIndex (2,4,7),true,(5581/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[7, 150, 15, 32, 23, 40, 44],⟨areaIndex (4,7,9),true,(51503/250000)⟩⟩, .regular ⟨.polynomial 40,[14, 180, 29],⟨areaIndex (0,2,3),true,(188307/500000)⟩⟩,
   .regular ⟨.polynomial 14,[179, 8, 155],⟨areaIndex (0,4,5),true,(72043/200000)⟩⟩, .regular ⟨.polynomial 41,[6, 178, 2],⟨areaIndex (0,4,9),true,(253129/500000)⟩⟩,
   .regular ⟨.polynomial 42,[38, 174, 15],⟨areaIndex (1,2,4),true,(396021/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 173, 158],⟨areaIndex (1,4,5),true,(7736/15625)⟩⟩,
   .regular ⟨.polynomial 17,[15, 161, 159],⟨areaIndex (3,4,5),true,(143033/500000)⟩⟩, .regular ⟨.polynomial 47,[160, 15, 7],⟨areaIndex (4,5,9),true,(218287/500000)⟩⟩,
   .regular ⟨.polynomial 18,[24],⟨areaIndex (4,5,9),false,(139141/200000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(72043/200000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(356967/500000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (2,4,5),false,(168041/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(168041/200000)⟩, ⟨areaIndex (2,3,5),false,(356967/500000)⟩, ⟨areaIndex (0,2,5),true,(72043/200000)⟩,
   ⟨areaIndex (4,5,9),false,(139141/200000)⟩, ⟨areaIndex (4,5,9),true,(218287/500000)⟩, ⟨areaIndex (3,4,5),true,(143033/500000)⟩,
   ⟨areaIndex (1,4,5),true,(7736/15625)⟩, ⟨areaIndex (1,2,4),true,(396021/1000000)⟩, ⟨areaIndex (0,4,9),true,(253129/500000)⟩,
   ⟨areaIndex (0,4,5),true,(72043/200000)⟩, ⟨areaIndex (0,2,3),true,(188307/500000)⟩, ⟨areaIndex (4,7,9),true,(51503/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[35],⟨areaIndex (2,3,4),false,(286499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[160, 41, 192, 26, 190, 23, 22],⟨areaIndex (4,7,8),true,(56877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[161, 42, 193, 27, 20, 31, 169],⟨areaIndex (5,7,8),true,(69497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[161, 26, 18, 28, 36, 179, 171],⟨areaIndex (3,7,9),true,(141307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[109, 174, 49, 29, 12, 28, 24],⟨areaIndex (4,7,9),true,(10383/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[160, 170, 23, 194, 47, 187, 22],⟨areaIndex (1,7,8),true,(57219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[161, 171, 24, 195, 16, 25, 184],⟨areaIndex (2,3,8),true,(125659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[162, 172, 25, 196, 9, 7],⟨areaIndex (2,5,8),false,(490239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[163, 173, 26, 197, 200, 13],⟨areaIndex (3,4,8),true,(100067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[164, 174, 27, 198, 17, 13],⟨areaIndex (4,8,9),true,(32339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[164, 5, 197, 25, 212, 17, 195],⟨areaIndex (1,2,7),true,(125447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[163, 34, 193, 0, 48, 47, 200],⟨areaIndex (0,7,8),true,(15057/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(15057/100000)⟩, ⟨areaIndex (1,2,7),true,(125447/1000000)⟩, ⟨areaIndex (4,8,9),true,(32339/200000)⟩,
   ⟨areaIndex (3,4,8),true,(100067/1000000)⟩, ⟨areaIndex (2,5,8),false,(490239/1000000)⟩, ⟨areaIndex (2,3,8),true,(125659/500000)⟩,
   ⟨areaIndex (1,7,8),true,(57219/500000)⟩, ⟨areaIndex (4,7,9),true,(10383/50000)⟩, ⟨areaIndex (3,7,9),true,(141307/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(69497/500000)⟩, ⟨areaIndex (4,7,8),true,(56877/500000)⟩, ⟨areaIndex (2,3,4),false,(286499/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[160, 26, 29, 195, 197, 188, 40],⟨areaIndex (2,7,9),true,(118627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[156, 175, 29, 30, 43, 18, 181],⟨areaIndex (3,4,7),true,(157663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 28, 187, 54, 216, 48, 213],⟨areaIndex (0,1,7),true,(24159/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 180, 44, 37, 17, 24],⟨areaIndex (0,5,8),true,(22251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 13, 186, 189, 194, 9],⟨areaIndex (2,3,7),true,(8631/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 14, 187, 190, 52, 39],⟨areaIndex (2,4,7),true,(180603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 15, 188, 191, 42, 22, 8],⟨areaIndex (4,7,9),true,(42333/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[154, 184, 186, 10, 53, 45, 218],⟨areaIndex (0,1,8),true,(9803/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[155, 185, 187, 11, 30, 215, 22],⟨areaIndex (0,2,8),true,(104871/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[156, 186, 188, 12, 17, 2, 183],⟨areaIndex (7,8,9),true,(12267/100000)⟩⟩,
   .regular ⟨.polynomial 24,[192, 20],⟨areaIndex (2,4,5),true,(178401/250000)⟩⟩, .regular ⟨.polynomial 25,[8, 214, 206],⟨areaIndex (0,1,3),true,(61359/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(61359/200000)⟩, ⟨areaIndex (2,4,5),true,(178401/250000)⟩, ⟨areaIndex (7,8,9),true,(12267/100000)⟩,
   ⟨areaIndex (0,2,8),true,(104871/250000)⟩, ⟨areaIndex (0,1,8),true,(9803/62500)⟩, ⟨areaIndex (4,7,9),true,(42333/200000)⟩,
   ⟨areaIndex (2,4,7),true,(180603/1000000)⟩, ⟨areaIndex (2,3,7),true,(8631/62500)⟩, ⟨areaIndex (0,5,8),true,(22251/125000)⟩,
   ⟨areaIndex (0,1,7),true,(24159/200000)⟩, ⟨areaIndex (3,4,7),true,(157663/1000000)⟩, ⟨areaIndex (2,7,9),true,(118627/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[215, 211, 20],⟨areaIndex (0,3,9),true,(327307/1000000)⟩⟩, .regular ⟨.polynomial 27,[214, 9, 190],⟨areaIndex (0,4,5),true,(45501/125000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 213, 7],⟨areaIndex (0,4,9),true,(511911/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 21, 197],⟨areaIndex (1,2,8),true,(66577/200000)⟩⟩,
   .regular ⟨.polynomial 28,[211, 210, 14],⟨areaIndex (1,3,4),true,(343663/1000000)⟩⟩, .regular ⟨.polynomial 29,[202, 199, 26],⟨areaIndex (2,5,8),true,(162497/500000)⟩⟩,
   .regular ⟨.polynomial 30,[203, 17, 192],⟨areaIndex (2,5,9),true,(304627/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 198, 196],⟨areaIndex (3,4,5),true,(286067/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[197, 22, 44],⟨areaIndex (4,5,9),true,(440141/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 39, 232, 4, 181],⟨areaIndex (0,1,4),true,(119889/500000)⟩⟩,
   .regular ⟨.polynomial 33,[229, 207, 36, 16, 34],⟨areaIndex (0,2,7),true,(152403/1000000)⟩⟩, .regular ⟨.polynomial 1,[54, 4, 211, 12, 36],⟨areaIndex (2,4,9),true,(161139/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(161139/1000000)⟩, ⟨areaIndex (0,2,7),true,(152403/1000000)⟩, ⟨areaIndex (0,1,4),true,(119889/500000)⟩,
   ⟨areaIndex (4,5,9),true,(440141/1000000)⟩, ⟨areaIndex (3,4,5),true,(286067/1000000)⟩, ⟨areaIndex (2,5,9),true,(304627/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(162497/500000)⟩, ⟨areaIndex (1,3,4),true,(343663/1000000)⟩, ⟨areaIndex (1,2,8),true,(66577/200000)⟩,
   ⟨areaIndex (0,4,9),true,(511911/1000000)⟩, ⟨areaIndex (0,4,5),true,(45501/125000)⟩, ⟨areaIndex (0,3,9),true,(327307/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[13, 206, 58, 209, 28],⟨areaIndex (2,4,7),true,(180623/1000000)⟩⟩, .regular ⟨.polynomial 50,[232, 5, 11, 56, 37],⟨areaIndex (0,3,4),true,(299851/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[233, 203, 227, 15, 193],⟨areaIndex (2,4,8),true,(238549/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 204, 228, 7, 194],⟨areaIndex (3,4,8),true,(25121/250000)⟩⟩,
   .regular ⟨.polynomial 8,[229, 7, 13, 205, 195],⟨areaIndex (4,8,9),true,(40819/250000)⟩⟩, .regular ⟨.polynomial 34,[18, 209, 5, 9, 44],⟨areaIndex (2,3,4),true,(161651/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[44, 207, 16, 12, 42],⟨areaIndex (0,5,8),true,(18067/100000)⟩⟩, .regular ⟨.polynomial 36,[20, 28, 17, 32, 45, 225, 201],⟨areaIndex (1,5,7),true,(96861/500000)⟩⟩,
   .regular ⟨.polynomial 37,[212, 33, 8, 227, 220, 226, 43],⟨areaIndex (1,7,9),true,(7701/62500)⟩⟩, .regular ⟨.polynomial 38,[7, 218, 31, 47, 236, 22, 46],⟨areaIndex (0,4,7),true,(42313/200000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 237, 20, 29, 48, 32, 204],⟨areaIndex (3,5,7),true,(203167/1000000)⟩⟩, .regular ⟨.polynomial 11,[23, 212, 231, 236, 246, 7, 203],⟨areaIndex (1,4,8),true,(67921/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(67921/500000)⟩, ⟨areaIndex (3,5,7),true,(203167/1000000)⟩, ⟨areaIndex (0,4,7),true,(42313/200000)⟩,
   ⟨areaIndex (1,7,9),true,(7701/62500)⟩, ⟨areaIndex (1,5,7),true,(96861/500000)⟩, ⟨areaIndex (0,5,8),true,(18067/100000)⟩,
   ⟨areaIndex (2,3,4),true,(161651/1000000)⟩, ⟨areaIndex (4,8,9),true,(40819/250000)⟩, ⟨areaIndex (3,4,8),true,(25121/250000)⟩,
   ⟨areaIndex (2,4,8),true,(238549/1000000)⟩, ⟨areaIndex (0,3,4),true,(299851/1000000)⟩, ⟨areaIndex (2,4,7),true,(180623/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[216, 18, 12, 215, 224, 213, 47],⟨areaIndex (5,8,9),true,(187991/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 240, 32],⟨areaIndex (0,2,3),true,(383499/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[239, 7, 215],⟨areaIndex (0,4,5),true,(36667/100000)⟩⟩, .regular ⟨.polynomial 41,[5, 238, 32],⟨areaIndex (0,4,9),true,(51623/100000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 232, 217],⟨areaIndex (1,4,5),true,(247613/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 220, 218],⟨areaIndex (3,4,5),true,(71621/250000)⟩⟩,
   .regular ⟨.polynomial 47,[219, 13, 5],⟨areaIndex (4,5,9),true,(444267/1000000)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (4,5,9),false,(695373/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(36667/100000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(178379/250000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (2,4,5),false,(838349/1000000)⟩⟩, .regular ⟨.polynomial 23,[36],⟨areaIndex (2,3,4),false,(71599/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(71599/250000)⟩, ⟨areaIndex (2,4,5),false,(838349/1000000)⟩, ⟨areaIndex (2,3,5),false,(178379/250000)⟩,
   ⟨areaIndex (0,2,5),true,(36667/100000)⟩, ⟨areaIndex (4,5,9),false,(695373/1000000)⟩, ⟨areaIndex (4,5,9),true,(444267/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(71621/250000)⟩, ⟨areaIndex (1,4,5),true,(247613/500000)⟩, ⟨areaIndex (0,4,9),true,(51623/100000)⟩,
   ⟨areaIndex (0,4,5),true,(36667/100000)⟩, ⟨areaIndex (0,2,3),true,(383499/1000000)⟩, ⟨areaIndex (5,8,9),true,(187991/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[219, 43, 251, 25, 249, 21, 20],⟨areaIndex (4,7,8),true,(113889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[220, 44, 252, 26, 18, 31, 228],⟨areaIndex (5,7,8),true,(7047/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[220, 25, 16, 27, 37, 238, 230],⟨areaIndex (3,7,9),true,(142579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[218, 228, 20, 252, 48, 245, 19],⟨areaIndex (1,7,8),true,(719/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[219, 229, 21, 253, 14, 22, 242],⟨areaIndex (2,3,8),true,(126859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[220, 230, 22, 254, 8, 6],⟨areaIndex (2,5,8),false,(60989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[221, 231, 23, 255, 28, 12],⟨areaIndex (3,4,8),true,(25139/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[222, 232, 24, 256, 15, 12],⟨areaIndex (4,8,9),true,(6589/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[172, 46, 255, 56, 270, 40, 253],⟨areaIndex (1,2,7),true,(125829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[221, 32, 251, 0, 49, 48, 258],⟨areaIndex (0,7,8),true,(152239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[218, 23, 26, 253, 255, 246, 39],⟨areaIndex (2,7,9),true,(118667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[214, 233, 26, 27, 42, 17, 239],⟨areaIndex (3,4,7),true,(158617/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(158617/1000000)⟩, ⟨areaIndex (2,7,9),true,(118667/1000000)⟩, ⟨areaIndex (0,7,8),true,(152239/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125829/1000000)⟩, ⟨areaIndex (4,8,9),true,(6589/40000)⟩, ⟨areaIndex (3,4,8),true,(25139/250000)⟩,
   ⟨areaIndex (2,5,8),false,(60989/125000)⟩, ⟨areaIndex (2,3,8),true,(126859/500000)⟩, ⟨areaIndex (1,7,8),true,(719/6250)⟩,
   ⟨areaIndex (3,7,9),true,(142579/1000000)⟩, ⟨areaIndex (5,7,8),true,(7047/50000)⟩, ⟨areaIndex (4,7,8),true,(113889/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 25, 245, 55, 274, 48, 271],⟨areaIndex (0,1,7),true,(60433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 238, 43, 34, 16, 22],⟨areaIndex (0,5,8),true,(91409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 244, 247, 252, 9],⟨areaIndex (2,3,7),true,(34803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 245, 248, 52, 36],⟨areaIndex (2,4,7),true,(11343/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 14, 246, 249, 40, 21, 8],⟨areaIndex (4,7,9),true,(215789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[212, 242, 244, 10, 53, 43, 276],⟨areaIndex (0,1,8),true,(157073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[213, 243, 245, 11, 28, 273, 21],⟨areaIndex (0,2,8),true,(424869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[214, 244, 246, 12, 16, 2, 241],⟨areaIndex (7,8,9),true,(123629/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[250, 19],⟨areaIndex (2,4,5),true,(713739/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 272, 264],⟨areaIndex (0,1,3),true,(153433/500000)⟩⟩,
   .regular ⟨.polynomial 26,[273, 269, 19],⟨areaIndex (0,3,9),true,(328579/1000000)⟩⟩, .regular ⟨.polynomial 27,[272, 9, 248],⟨areaIndex (0,4,5),true,(184409/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(184409/500000)⟩, ⟨areaIndex (0,3,9),true,(328579/1000000)⟩, ⟨areaIndex (0,1,3),true,(153433/500000)⟩,
   ⟨areaIndex (2,4,5),true,(713739/1000000)⟩, ⟨areaIndex (7,8,9),true,(123629/1000000)⟩, ⟨areaIndex (0,2,8),true,(424869/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(157073/1000000)⟩, ⟨areaIndex (4,7,9),true,(215789/1000000)⟩, ⟨areaIndex (2,4,7),true,(11343/62500)⟩,
   ⟨areaIndex (2,3,7),true,(34803/250000)⟩, ⟨areaIndex (0,5,8),true,(91409/500000)⟩, ⟨areaIndex (0,1,7),true,(60433/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[38, 271, 7],⟨areaIndex (0,4,9),true,(260177/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 21, 255],⟨areaIndex (1,2,8),true,(333869/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[269, 268, 14],⟨areaIndex (1,3,4),true,(344617/1000000)⟩⟩, .regular ⟨.polynomial 29,[260, 257, 25],⟨areaIndex (2,5,8),true,(16347/50000)⟩⟩,
   .regular ⟨.polynomial 30,[261, 17, 250],⟨areaIndex (2,5,9),true,(304667/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 256, 254],⟨areaIndex (3,4,5),true,(71639/250000)⟩⟩,
   .regular ⟨.polynomial 49,[255, 22, 41],⟨areaIndex (4,5,9),true,(111429/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 38, 290, 4, 239],⟨areaIndex (0,1,4),true,(59997/250000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 265, 35, 16, 33],⟨areaIndex (0,2,7),true,(77259/500000)⟩⟩, .regular ⟨.polynomial 1,[51, 4, 269, 12, 35],⟨areaIndex (2,4,9),true,(162053/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 264, 55, 267, 28],⟨areaIndex (2,4,7),true,(181513/1000000)⟩⟩, .regular ⟨.polynomial 50,[290, 5, 11, 53, 36],⟨areaIndex (0,3,4),true,(302643/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(302643/1000000)⟩, ⟨areaIndex (2,4,7),true,(181513/1000000)⟩, ⟨areaIndex (2,4,9),true,(162053/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(77259/500000)⟩, ⟨areaIndex (0,1,4),true,(59997/250000)⟩, ⟨areaIndex (4,5,9),true,(111429/250000)⟩,
   ⟨areaIndex (3,4,5),true,(71639/250000)⟩, ⟨areaIndex (2,5,9),true,(304667/1000000)⟩, ⟨areaIndex (2,5,8),true,(16347/50000)⟩,
   ⟨areaIndex (1,3,4),true,(344617/1000000)⟩, ⟨areaIndex (1,2,8),true,(333869/1000000)⟩, ⟨areaIndex (0,4,9),true,(260177/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[291, 261, 285, 15, 251],⟨areaIndex (2,4,8),true,(238573/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 262, 286, 7, 252],⟨areaIndex (3,4,8),true,(101047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[287, 7, 13, 263, 253],⟨areaIndex (4,8,9),true,(2071/12500)⟩⟩, .regular ⟨.polynomial 34,[18, 267, 5, 9, 43],⟨areaIndex (2,3,4),true,(40559/250000)⟩⟩,
   .regular ⟨.polynomial 35,[43, 265, 16, 12, 41],⟨areaIndex (0,5,8),true,(184507/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 28, 17, 32, 44, 283, 259],⟨areaIndex (1,5,7),true,(12211/62500)⟩⟩,
   .regular ⟨.polynomial 37,[270, 33, 8, 285, 278, 284, 42],⟨areaIndex (1,7,9),true,(123681/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 276, 31, 46, 294, 22, 45],⟨areaIndex (0,4,7),true,(213987/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 295, 20, 29, 47, 32, 262],⟨areaIndex (3,5,7),true,(41209/200000)⟩⟩, .regular ⟨.polynomial 11,[23, 270, 289, 294, 304, 7, 261],⟨areaIndex (1,4,8),true,(27187/200000)⟩⟩,
   .regular ⟨.polynomial 45,[274, 18, 12, 273, 282, 271, 46],⟨areaIndex (5,8,9),true,(188987/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 298, 32],⟨areaIndex (0,2,3),true,(38673/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(38673/100000)⟩, ⟨areaIndex (5,8,9),true,(188987/1000000)⟩, ⟨areaIndex (1,4,8),true,(27187/200000)⟩,
   ⟨areaIndex (3,5,7),true,(41209/200000)⟩, ⟨areaIndex (0,4,7),true,(213987/1000000)⟩, ⟨areaIndex (1,7,9),true,(123681/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12211/62500)⟩, ⟨areaIndex (0,5,8),true,(184507/1000000)⟩, ⟨areaIndex (2,3,4),true,(40559/250000)⟩,
   ⟨areaIndex (4,8,9),true,(2071/12500)⟩, ⟨areaIndex (3,4,8),true,(101047/1000000)⟩, ⟨areaIndex (2,4,8),true,(238573/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[297, 7, 273],⟨areaIndex (0,4,5),true,(370507/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 296, 32],⟨areaIndex (0,4,9),true,(65347/125000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 290, 275],⟨areaIndex (1,4,5),true,(495319/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 278, 276],⟨areaIndex (3,4,5),true,(287047/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[277, 13, 5],⟨areaIndex (4,5,9),true,(447667/1000000)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (4,5,9),false,(695333/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(370507/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(712953/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (2,4,5),false,(209441/250000)⟩⟩, .regular ⟨.polynomial 23,[36],⟨areaIndex (2,3,4),false,(286261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[277, 43, 309, 25, 307, 21, 20],⟨areaIndex (4,7,8),true,(114039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[278, 44, 310, 26, 18, 31, 286],⟨areaIndex (5,7,8),true,(142097/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(142097/1000000)⟩, ⟨areaIndex (4,7,8),true,(114039/1000000)⟩, ⟨areaIndex (2,3,4),false,(286261/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(209441/250000)⟩, ⟨areaIndex (2,3,5),false,(712953/1000000)⟩, ⟨areaIndex (0,2,5),true,(370507/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(695333/1000000)⟩, ⟨areaIndex (4,5,9),true,(447667/1000000)⟩, ⟨areaIndex (3,4,5),true,(287047/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(495319/1000000)⟩, ⟨areaIndex (0,4,9),true,(65347/125000)⟩, ⟨areaIndex (0,4,5),true,(370507/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[278, 25, 16, 27, 37, 296, 288],⟨areaIndex (3,7,9),true,(71547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[276, 286, 20, 310, 48, 303, 19],⟨areaIndex (1,7,8),true,(14417/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[277, 287, 21, 311, 14, 22, 300],⟨areaIndex (2,3,8),true,(3979/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[278, 288, 22, 312, 8, 6],⟨areaIndex (2,5,8),false,(48687/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[279, 289, 23, 313, 28, 12],⟨areaIndex (3,4,8),true,(101131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[280, 290, 24, 314, 15, 12],⟨areaIndex (4,8,9),true,(16643/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[230, 46, 313, 56, 328, 40, 311],⟨areaIndex (1,2,7),true,(125963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[279, 32, 309, 0, 49, 48, 316],⟨areaIndex (0,7,8),true,(30617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[276, 23, 26, 311, 313, 304, 39],⟨areaIndex (2,7,9),true,(7417/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[272, 291, 26, 27, 42, 17, 297],⟨areaIndex (3,4,7),true,(79481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 25, 303, 55, 332, 48, 329],⟨areaIndex (0,1,7),true,(120897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 296, 43, 34, 16, 22],⟨areaIndex (0,5,8),true,(185721/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(185721/1000000)⟩, ⟨areaIndex (0,1,7),true,(120897/1000000)⟩, ⟨areaIndex (3,4,7),true,(79481/500000)⟩,
   ⟨areaIndex (2,7,9),true,(7417/62500)⟩, ⟨areaIndex (0,7,8),true,(30617/200000)⟩, ⟨areaIndex (1,2,7),true,(125963/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(16643/100000)⟩, ⟨areaIndex (3,4,8),true,(101131/1000000)⟩, ⟨areaIndex (2,5,8),false,(48687/100000)⟩,
   ⟨areaIndex (2,3,8),true,(3979/15625)⟩, ⟨areaIndex (1,7,8),true,(14417/125000)⟩, ⟨areaIndex (3,7,9),true,(71547/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 302, 305, 310, 9],⟨areaIndex (2,3,7),true,(139689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 303, 306, 52, 36],⟨areaIndex (2,4,7),true,(90953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 14, 304, 307, 40, 21, 8],⟨areaIndex (4,7,9),true,(43489/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[270, 300, 302, 10, 53, 43, 334],⟨areaIndex (0,1,8),true,(78561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[271, 301, 303, 11, 28, 331, 21],⟨areaIndex (0,2,8),true,(106979/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[272, 302, 304, 12, 16, 2, 299],⟨areaIndex (7,8,9),true,(24803/200000)⟩⟩,
   .regular ⟨.polynomial 24,[308, 19],⟨areaIndex (2,4,5),true,(713889/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 330, 322],⟨areaIndex (0,1,3),true,(306897/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[331, 327, 19],⟨areaIndex (0,3,9),true,(164547/500000)⟩⟩, .regular ⟨.polynomial 27,[330, 9, 306],⟨areaIndex (0,4,5),true,(371721/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 329, 7],⟨areaIndex (0,4,9),true,(32777/62500)⟩⟩, .regular ⟨.polynomial 51,[16, 325, 9],⟨areaIndex (1,2,4),true,(400869/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(400869/1000000)⟩, ⟨areaIndex (0,4,9),true,(32777/62500)⟩, ⟨areaIndex (0,4,5),true,(371721/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(164547/500000)⟩, ⟨areaIndex (0,1,3),true,(306897/1000000)⟩, ⟨areaIndex (2,4,5),true,(713889/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24803/200000)⟩, ⟨areaIndex (0,2,8),true,(106979/250000)⟩, ⟨areaIndex (0,1,8),true,(78561/500000)⟩,
   ⟨areaIndex (4,7,9),true,(43489/200000)⟩, ⟨areaIndex (2,4,7),true,(90953/500000)⟩, ⟨areaIndex (2,3,7),true,(139689/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[17, 22, 314],⟨areaIndex (1,2,8),true,(334299/1000000)⟩⟩, .regular ⟨.polynomial 28,[328, 327, 15],⟨areaIndex (1,3,4),true,(172481/500000)⟩⟩,
   .regular ⟨.polynomial 29,[319, 316, 26],⟨areaIndex (2,5,8),true,(328097/1000000)⟩⟩, .regular ⟨.polynomial 30,[320, 18, 309],⟨areaIndex (2,5,9),true,(9521/31250)⟩⟩,
   .regular ⟨.polynomial 31,[23, 315, 313],⟨areaIndex (3,4,5),true,(287131/1000000)⟩⟩, .regular ⟨.polynomial 49,[314, 23, 42],⟨areaIndex (4,5,9),true,(448417/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 39, 349, 4, 298],⟨areaIndex (0,1,4),true,(240087/1000000)⟩⟩, .regular ⟨.polynomial 52,[353, 12, 36, 7, 309],⟨areaIndex (1,2,5),true,(125887/500000)⟩⟩,
   .regular ⟨.polynomial 33,[347, 325, 37, 18, 35],⟨areaIndex (0,2,7),true,(77821/500000)⟩⟩, .regular ⟨.polynomial 1,[53, 5, 329, 14, 37],⟨areaIndex (2,4,9),true,(162451/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 324, 57, 327, 30],⟨areaIndex (2,4,7),true,(36387/200000)⟩⟩, .regular ⟨.polynomial 50,[350, 6, 13, 55, 38],⟨areaIndex (0,3,4),true,(304139/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(304139/1000000)⟩, ⟨areaIndex (2,4,7),true,(36387/200000)⟩, ⟨areaIndex (2,4,9),true,(162451/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(77821/500000)⟩, ⟨areaIndex (1,2,5),true,(125887/500000)⟩, ⟨areaIndex (0,1,4),true,(240087/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(448417/1000000)⟩, ⟨areaIndex (3,4,5),true,(287131/1000000)⟩, ⟨areaIndex (2,5,9),true,(9521/31250)⟩,
   ⟨areaIndex (2,5,8),true,(328097/1000000)⟩, ⟨areaIndex (1,3,4),true,(172481/500000)⟩, ⟨areaIndex (1,2,8),true,(334299/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 6,[351, 321, 345, 17, 311],⟨areaIndex (2,4,8),true,(119299/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 322, 346, 8, 312],⟨areaIndex (3,4,8),true,(50701/500000)⟩⟩,
   .regular ⟨.polynomial 8,[347, 8, 15, 323, 313],⟨areaIndex (4,8,9),true,(166843/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 327, 5, 10, 45],⟨areaIndex (2,3,4),true,(40641/250000)⟩⟩,
   .regular ⟨.polynomial 35,[45, 325, 18, 13, 43],⟨areaIndex (0,5,8),true,(46677/250000)⟩⟩, .regular ⟨.polynomial 36,[22, 30, 19, 34, 46, 343, 319],⟨areaIndex (1,5,7),true,(24541/125000)⟩⟩,
   .regular ⟨.polynomial 37,[330, 35, 8, 345, 338, 344, 44],⟨areaIndex (1,7,9),true,(123913/1000000)⟩⟩, .regular ⟨.polynomial 53,[23, 336, 346, 48, 354, 11, 47],⟨areaIndex (0,1,7),true,(24241/200000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 337, 34, 49, 355, 25, 48],⟨areaIndex (0,4,7),true,(53851/250000)⟩⟩, .regular ⟨.polynomial 39,[26, 356, 23, 32, 50, 35, 323],⟨areaIndex (3,5,7),true,(41521/200000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 331, 350, 355, 365, 8, 322],⟨areaIndex (1,4,8),true,(135991/1000000)⟩⟩, .regular ⟨.polynomial 45,[335, 20, 13, 334, 343, 332, 49],⟨areaIndex (5,8,9),true,(94791/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(94791/500000)⟩, ⟨areaIndex (1,4,8),true,(135991/1000000)⟩, ⟨areaIndex (3,5,7),true,(41521/200000)⟩,
   ⟨areaIndex (0,4,7),true,(53851/250000)⟩, ⟨areaIndex (0,1,7),true,(24241/200000)⟩, ⟨areaIndex (1,7,9),true,(123913/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(24541/125000)⟩, ⟨areaIndex (0,5,8),true,(46677/250000)⟩, ⟨areaIndex (2,3,4),true,(40641/250000)⟩,
   ⟨areaIndex (4,8,9),true,(166843/1000000)⟩, ⟨areaIndex (3,4,8),true,(50701/500000)⟩, ⟨areaIndex (2,4,8),true,(119299/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 54,[4, 359, 351],⟨areaIndex (0,1,3),true,(61441/200000)⟩⟩, .regular ⟨.polynomial 40,[16, 360, 36],⟨areaIndex (0,2,3),true,(388331/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[359, 9, 335],⟨areaIndex (0,4,5),true,(93177/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 358, 36],⟨areaIndex (0,4,9),true,(525849/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 352, 337],⟨areaIndex (1,4,5),true,(3963/8000)⟩⟩, .regular ⟨.polynomial 17,[15, 340, 338],⟨areaIndex (3,4,5),true,(143701/500000)⟩⟩,
   .regular ⟨.polynomial 47,[339, 15, 6],⟨areaIndex (4,5,9),true,(17977/40000)⟩⟩, .regular ⟨.polynomial 18,[27],⟨areaIndex (4,5,9),false,(21729/31250)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(93177/250000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(356299/500000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,4,5),false,(209359/250000)⟩⟩, .regular ⟨.polynomial 23,[40],⟨areaIndex (2,3,4),false,(286111/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(286111/1000000)⟩, ⟨areaIndex (2,4,5),false,(209359/250000)⟩, ⟨areaIndex (2,3,5),false,(356299/500000)⟩,
   ⟨areaIndex (0,2,5),true,(93177/250000)⟩, ⟨areaIndex (4,5,9),false,(21729/31250)⟩, ⟨areaIndex (4,5,9),true,(17977/40000)⟩,
   ⟨areaIndex (3,4,5),true,(143701/500000)⟩, ⟨areaIndex (1,4,5),true,(3963/8000)⟩, ⟨areaIndex (0,4,9),true,(525849/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93177/250000)⟩, ⟨areaIndex (0,2,3),true,(388331/1000000)⟩, ⟨areaIndex (0,1,3),true,(61441/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[339, 47, 371, 27, 369, 23, 22],⟨areaIndex (4,7,8),true,(114133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[340, 48, 372, 28, 20, 34, 348],⟨areaIndex (5,7,8),true,(571/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[340, 27, 17, 29, 41, 358, 350],⟨areaIndex (3,7,9),true,(3583/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[338, 348, 22, 372, 19, 365, 21],⟨areaIndex (1,7,8),true,(115557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[339, 349, 23, 373, 14, 24, 362],⟨areaIndex (2,3,8),true,(127573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[340, 350, 24, 374, 8, 6],⟨areaIndex (2,5,8),false,(486277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[341, 351, 25, 375, 30, 12],⟨areaIndex (3,4,8),true,(101449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[342, 352, 26, 376, 15, 12],⟨areaIndex (4,8,9),true,(167259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[292, 50, 375, 60, 390, 43, 373],⟨areaIndex (1,2,7),true,(63011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[341, 34, 371, 0, 53, 52, 378],⟨areaIndex (0,7,8),true,(153537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[338, 24, 28, 373, 375, 366, 42],⟨areaIndex (2,7,9),true,(118673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[334, 353, 28, 29, 45, 17, 359],⟨areaIndex (3,4,7),true,(159131/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(159131/1000000)⟩, ⟨areaIndex (2,7,9),true,(118673/1000000)⟩, ⟨areaIndex (0,7,8),true,(153537/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(63011/500000)⟩, ⟨areaIndex (4,8,9),true,(167259/1000000)⟩, ⟨areaIndex (3,4,8),true,(101449/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(486277/1000000)⟩, ⟨areaIndex (2,3,8),true,(127573/500000)⟩, ⟨areaIndex (1,7,8),true,(115557/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3583/25000)⟩, ⟨areaIndex (5,7,8),true,(571/4000)⟩, ⟨areaIndex (4,7,8),true,(114133/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 357, 45, 35, 15, 21],⟨areaIndex (0,5,8),true,(46853/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 363, 366, 371, 8],⟨areaIndex (2,3,7),true,(139953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 364, 367, 55, 37],⟨areaIndex (2,4,7),true,(91081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 13, 365, 368, 41, 20, 7],⟨areaIndex (4,7,9),true,(109127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[331, 361, 363, 9, 27, 45, 395],⟨areaIndex (0,1,8),true,(393/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[332, 362, 364, 10, 27, 392, 20],⟨areaIndex (0,2,8),true,(21481/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[333, 363, 365, 11, 15, 2, 360],⟨areaIndex (7,8,9),true,(124199/1000000)⟩⟩, .regular ⟨.polynomial 24,[369, 18],⟨areaIndex (2,4,5),true,(713983/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[391, 387, 17],⟨areaIndex (0,3,9),true,(8233/25000)⟩⟩, .regular ⟨.polynomial 27,[390, 8, 366],⟨areaIndex (0,4,5),true,(93353/250000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 389, 6],⟨areaIndex (0,4,9),true,(263329/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 385, 8],⟨areaIndex (1,2,4),true,(12537/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(12537/31250)⟩, ⟨areaIndex (0,4,9),true,(263329/500000)⟩, ⟨areaIndex (0,4,5),true,(93353/250000)⟩,
   ⟨areaIndex (0,3,9),true,(8233/25000)⟩, ⟨areaIndex (2,4,5),true,(713983/1000000)⟩, ⟨areaIndex (7,8,9),true,(124199/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(21481/50000)⟩, ⟨areaIndex (0,1,8),true,(393/2500)⟩, ⟨areaIndex (4,7,9),true,(109127/500000)⟩,
   ⟨areaIndex (2,4,7),true,(91081/500000)⟩, ⟨areaIndex (2,3,7),true,(139953/1000000)⟩, ⟨areaIndex (0,5,8),true,(46853/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[15, 20, 374],⟨areaIndex (1,2,8),true,(334579/1000000)⟩⟩, .regular ⟨.polynomial 28,[388, 387, 13],⟨areaIndex (1,3,4),true,(345131/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[379, 376, 24],⟨areaIndex (2,5,8),true,(263/800)⟩⟩, .regular ⟨.polynomial 30,[380, 16, 369],⟨areaIndex (2,5,9),true,(304673/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 375, 373],⟨areaIndex (3,4,5),true,(287449/1000000)⟩⟩, .regular ⟨.polynomial 49,[374, 21, 41],⟨areaIndex (4,5,9),true,(449841/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[41, 37, 409, 4, 358],⟨areaIndex (0,1,4),true,(240329/1000000)⟩⟩, .regular ⟨.polynomial 52,[413, 11, 34, 7, 369],⟨areaIndex (1,2,5),true,(50591/200000)⟩⟩,
   .regular ⟨.polynomial 33,[407, 385, 35, 17, 33],⟨areaIndex (0,2,7),true,(31259/200000)⟩⟩, .regular ⟨.polynomial 1,[53, 5, 389, 13, 35],⟨areaIndex (2,4,9),true,(32537/200000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 384, 57, 387, 28],⟨areaIndex (2,4,7),true,(9109/50000)⟩⟩, .regular ⟨.polynomial 50,[410, 6, 13, 55, 36],⟨areaIndex (0,3,4),true,(304989/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(304989/1000000)⟩, ⟨areaIndex (2,4,7),true,(9109/50000)⟩, ⟨areaIndex (2,4,9),true,(32537/200000)⟩,
   ⟨areaIndex (0,2,7),true,(31259/200000)⟩, ⟨areaIndex (1,2,5),true,(50591/200000)⟩, ⟨areaIndex (0,1,4),true,(240329/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(449841/1000000)⟩, ⟨areaIndex (3,4,5),true,(287449/1000000)⟩, ⟨areaIndex (2,5,9),true,(304673/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(263/800)⟩, ⟨areaIndex (1,3,4),true,(345131/1000000)⟩, ⟨areaIndex (1,2,8),true,(334579/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 6,[411, 381, 405, 16, 371],⟨areaIndex (2,4,8),true,(119307/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 382, 406, 8, 372],⟨areaIndex (3,4,8),true,(101603/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[407, 8, 15, 383, 373],⟨areaIndex (4,8,9),true,(167469/1000000)⟩⟩, .regular ⟨.polynomial 34,[19, 387, 5, 10, 43],⟨areaIndex (2,3,4),true,(162749/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[43, 385, 18, 13, 41],⟨areaIndex (0,5,8),true,(187979/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 57, 19, 32, 44, 403, 379],⟨areaIndex (1,5,7),true,(98557/500000)⟩⟩,
   .regular ⟨.polynomial 37,[390, 33, 8, 405, 398, 404, 42],⟨areaIndex (1,7,9),true,(124073/1000000)⟩⟩, .regular ⟨.polynomial 53,[54, 396, 406, 46, 414, 11, 45],⟨areaIndex (0,1,7),true,(121747/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 397, 32, 47, 415, 24, 46],⟨areaIndex (0,4,7),true,(108107/500000)⟩⟩, .regular ⟨.polynomial 11,[56, 390, 409, 414, 424, 7, 381],⟨areaIndex (1,4,8),true,(68033/500000)⟩⟩,
   .regular ⟨.polynomial 45,[394, 19, 12, 393, 402, 391, 46],⟨areaIndex (5,8,9),true,(189969/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 418, 410],⟨areaIndex (0,1,3),true,(307747/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(307747/1000000)⟩, ⟨areaIndex (5,8,9),true,(189969/1000000)⟩, ⟨areaIndex (1,4,8),true,(68033/500000)⟩,
   ⟨areaIndex (0,4,7),true,(108107/500000)⟩, ⟨areaIndex (0,1,7),true,(121747/1000000)⟩, ⟨areaIndex (1,7,9),true,(124073/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(98557/500000)⟩, ⟨areaIndex (0,5,8),true,(187979/1000000)⟩, ⟨areaIndex (2,3,4),true,(162749/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(167469/1000000)⟩, ⟨areaIndex (3,4,8),true,(101603/1000000)⟩, ⟨areaIndex (2,4,8),true,(119307/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[15, 419, 34],⟨areaIndex (0,2,3),true,(6082/15625)⟩⟩, .regular ⟨.polynomial 14,[418, 8, 394],⟨areaIndex (0,4,5),true,(373979/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 417, 34],⟨areaIndex (0,4,9),true,(131867/250000)⟩⟩, .regular ⟨.polynomial 15,[5, 411, 396],⟨areaIndex (1,4,5),true,(9909/20000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 399, 397],⟨areaIndex (3,4,5),true,(287603/1000000)⟩⟩, .regular ⟨.polynomial 47,[398, 14, 6],⟨areaIndex (4,5,9),true,(225219/500000)⟩⟩,
   .regular ⟨.polynomial 18,[26],⟨areaIndex (4,5,9),false,(695327/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(373979/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(712397/1000000)⟩⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (2,4,5),false,(837251/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[38],⟨areaIndex (2,3,4),false,(286017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[398, 45, 430, 26, 428, 22, 21],⟨areaIndex (4,7,8),true,(28547/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(28547/250000)⟩, ⟨areaIndex (2,3,4),false,(286017/1000000)⟩, ⟨areaIndex (2,4,5),false,(837251/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(712397/1000000)⟩, ⟨areaIndex (0,2,5),true,(373979/1000000)⟩, ⟨areaIndex (4,5,9),false,(695327/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(225219/500000)⟩, ⟨areaIndex (3,4,5),true,(287603/1000000)⟩, ⟨areaIndex (1,4,5),true,(9909/20000)⟩,
   ⟨areaIndex (0,4,9),true,(131867/250000)⟩, ⟨areaIndex (0,4,5),true,(373979/1000000)⟩, ⟨areaIndex (0,2,3),true,(6082/15625)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[399, 46, 431, 27, 19, 33, 407],⟨areaIndex (5,7,8),true,(229/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[399, 26, 16, 28, 40, 417, 409],⟨areaIndex (3,7,9),true,(35859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[397, 407, 21, 431, 18, 424, 20],⟨areaIndex (1,7,8),true,(23157/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[398, 408, 22, 432, 14, 23, 421],⟨areaIndex (2,3,8),true,(10217/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[399, 409, 23, 433, 8, 6],⟨areaIndex (2,5,8),false,(485937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[400, 410, 24, 434, 29, 12],⟨areaIndex (3,4,8),true,(101629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[401, 411, 25, 435, 15, 12],⟨areaIndex (4,8,9),true,(16771/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[351, 48, 434, 57, 449, 42, 432],⟨areaIndex (1,2,7),true,(126061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[400, 33, 430, 0, 51, 50, 437],⟨areaIndex (0,7,8),true,(153803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[392, 411, 26, 27, 43, 16, 417],⟨areaIndex (3,4,7),true,(159231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 415, 43, 33, 14, 20],⟨areaIndex (0,5,8),true,(37677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 421, 424, 429, 7],⟨areaIndex (2,3,7),true,(17513/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(17513/125000)⟩, ⟨areaIndex (0,5,8),true,(37677/200000)⟩, ⟨areaIndex (3,4,7),true,(159231/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(153803/1000000)⟩, ⟨areaIndex (1,2,7),true,(126061/1000000)⟩, ⟨areaIndex (4,8,9),true,(16771/100000)⟩,
   ⟨areaIndex (3,4,8),true,(101629/1000000)⟩, ⟨areaIndex (2,5,8),false,(485937/1000000)⟩, ⟨areaIndex (2,3,8),true,(10217/40000)⟩,
   ⟨areaIndex (1,7,8),true,(23157/200000)⟩, ⟨areaIndex (3,7,9),true,(35859/250000)⟩, ⟨areaIndex (5,7,8),true,(229/1600)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 422, 425, 52, 35],⟨areaIndex (2,4,7),true,(18231/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 12, 423, 426, 39, 19, 6],⟨areaIndex (4,7,9),true,(218717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[389, 419, 421, 8, 26, 43, 453],⟨areaIndex (0,1,8),true,(7867/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[390, 420, 422, 9, 26, 450, 19],⟨areaIndex (0,2,8),true,(215301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[391, 421, 423, 10, 14, 2, 418],⟨areaIndex (7,8,9),true,(62151/500000)⟩⟩, .regular ⟨.polynomial 24,[427, 17],⟨areaIndex (2,4,5),true,(357019/500000)⟩⟩,
   .regular ⟨.polynomial 26,[449, 445, 16],⟨areaIndex (0,3,9),true,(82359/250000)⟩⟩, .regular ⟨.polynomial 27,[448, 8, 424],⟨areaIndex (0,4,5),true,(74877/200000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 447, 6],⟨areaIndex (0,4,9),true,(527931/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 443, 8],⟨areaIndex (1,2,4),true,(401371/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 19, 432],⟨areaIndex (1,2,8),true,(167423/500000)⟩⟩, .regular ⟨.polynomial 28,[446, 445, 13],⟨areaIndex (1,3,4),true,(345231/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(345231/1000000)⟩, ⟨areaIndex (1,2,8),true,(167423/500000)⟩, ⟨areaIndex (1,2,4),true,(401371/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(527931/1000000)⟩, ⟨areaIndex (0,4,5),true,(74877/200000)⟩, ⟨areaIndex (0,3,9),true,(82359/250000)⟩,
   ⟨areaIndex (2,4,5),true,(357019/500000)⟩, ⟨areaIndex (7,8,9),true,(62151/500000)⟩, ⟨areaIndex (0,2,8),true,(215301/500000)⟩,
   ⟨areaIndex (0,1,8),true,(7867/50000)⟩, ⟨areaIndex (4,7,9),true,(218717/1000000)⟩, ⟨areaIndex (2,4,7),true,(18231/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 29,[437, 434, 23],⟨areaIndex (2,5,8),true,(2633/8000)⟩⟩, .regular ⟨.polynomial 31,[19, 432, 430],⟨areaIndex (3,4,5),true,(287629/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[431, 19, 39],⟨areaIndex (4,5,9),true,(450679/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 35, 466, 3, 415],⟨areaIndex (0,1,4),true,(120361/500000)⟩⟩,
   .regular ⟨.polynomial 52,[470, 10, 32, 6, 426],⟨areaIndex (1,2,5),true,(6341/25000)⟩⟩, .regular ⟨.polynomial 33,[464, 442, 33, 16, 31],⟨areaIndex (0,2,7),true,(2448/15625)⟩⟩,
   .regular ⟨.polynomial 1,[50, 62, 446, 12, 33],⟨areaIndex (2,4,9),true,(162817/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 441, 54, 444, 26],⟨areaIndex (2,4,7),true,(182321/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[467, 6, 12, 52, 34],⟨areaIndex (0,3,4),true,(152737/500000)⟩⟩, .regular ⟨.polynomial 6,[468, 438, 462, 15, 428],⟨areaIndex (2,4,8),true,(7457/31250)⟩⟩,
   .regular ⟨.polynomial 7,[1, 439, 463, 8, 429],⟨areaIndex (3,4,8),true,(101717/1000000)⟩⟩, .regular ⟨.polynomial 8,[464, 8, 14, 440, 430],⟨areaIndex (4,8,9),true,(167831/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(167831/1000000)⟩, ⟨areaIndex (3,4,8),true,(101717/1000000)⟩, ⟨areaIndex (2,4,8),true,(7457/31250)⟩,
   ⟨areaIndex (0,3,4),true,(152737/500000)⟩, ⟨areaIndex (2,4,7),true,(182321/1000000)⟩, ⟨areaIndex (2,4,9),true,(162817/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2448/15625)⟩, ⟨areaIndex (1,2,5),true,(6341/25000)⟩, ⟨areaIndex (0,1,4),true,(120361/500000)⟩,
   ⟨areaIndex (4,5,9),true,(450679/1000000)⟩, ⟨areaIndex (3,4,5),true,(287629/1000000)⟩, ⟨areaIndex (2,5,8),true,(2633/8000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 34,[18, 444, 5, 10, 41],⟨areaIndex (2,3,4),true,(162853/1000000)⟩⟩, .regular ⟨.polynomial 35,[41, 442, 17, 12, 39],⟨areaIndex (0,5,8),true,(23589/125000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 54, 18, 30, 42, 460, 436],⟨areaIndex (1,5,7),true,(98937/500000)⟩⟩, .regular ⟨.polynomial 37,[447, 31, 8, 462, 455, 461, 40],⟨areaIndex (1,7,9),true,(124169/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[52, 453, 463, 44, 471, 11, 43],⟨areaIndex (0,1,7),true,(122107/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 454, 31, 45, 472, 23, 44],⟨areaIndex (0,4,7),true,(108341/500000)⟩⟩,
   .regular ⟨.polynomial 11,[54, 447, 466, 471, 481, 7, 438],⟨areaIndex (1,4,8),true,(68081/500000)⟩⟩, .regular ⟨.polynomial 45,[451, 18, 12, 450, 459, 448, 44],⟨areaIndex (5,8,9),true,(190197/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 475, 467],⟨areaIndex (0,1,3),true,(308107/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 476, 33],⟨areaIndex (0,2,3),true,(24361/62500)⟩⟩,
   .regular ⟨.polynomial 14,[475, 8, 451],⟨areaIndex (0,4,5),true,(46839/125000)⟩⟩, .regular ⟨.polynomial 41,[5, 474, 33],⟨areaIndex (0,4,9),true,(528399/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(528399/1000000)⟩, ⟨areaIndex (0,4,5),true,(46839/125000)⟩, ⟨areaIndex (0,2,3),true,(24361/62500)⟩,
   ⟨areaIndex (0,1,3),true,(308107/1000000)⟩, ⟨areaIndex (5,8,9),true,(190197/1000000)⟩, ⟨areaIndex (1,4,8),true,(68081/500000)⟩,
   ⟨areaIndex (0,4,7),true,(108341/500000)⟩, ⟨areaIndex (0,1,7),true,(122107/1000000)⟩, ⟨areaIndex (1,7,9),true,(124169/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(98937/500000)⟩, ⟨areaIndex (0,5,8),true,(23589/125000)⟩, ⟨areaIndex (2,3,4),true,(162853/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 15,[5, 468, 453],⟨areaIndex (1,4,5),true,(247773/500000)⟩⟩, .regular ⟨.polynomial 17,[14, 456, 454],⟨areaIndex (3,4,5),true,(287717/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[455, 14, 6],⟨areaIndex (4,5,9),true,(112757/250000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (0,2,5),true,(46839/125000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(712283/1000000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,4,5),false,(837147/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[36],⟨areaIndex (2,3,4),false,(142981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[454, 43, 486, 25, 484, 21, 20],⟨areaIndex (4,7,8),true,(114219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[455, 44, 487, 26, 18, 31, 463],⟨areaIndex (5,7,8),true,(143341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[455, 25, 15, 27, 38, 473, 465],⟨areaIndex (3,7,9),true,(287/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[453, 463, 20, 487, 17, 480, 19],⟨areaIndex (1,7,8),true,(115977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[454, 464, 21, 488, 13, 22, 477],⟨areaIndex (2,3,8),true,(7987/31250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(7987/31250)⟩, ⟨areaIndex (1,7,8),true,(115977/1000000)⟩, ⟨areaIndex (3,7,9),true,(287/2000)⟩,
   ⟨areaIndex (5,7,8),true,(143341/1000000)⟩, ⟨areaIndex (4,7,8),true,(114219/1000000)⟩, ⟨areaIndex (2,3,4),false,(142981/500000)⟩,
   ⟨areaIndex (2,4,5),false,(837147/1000000)⟩, ⟨areaIndex (2,3,5),false,(712283/1000000)⟩, ⟨areaIndex (0,2,5),true,(46839/125000)⟩,
   ⟨areaIndex (4,5,9),true,(112757/250000)⟩, ⟨areaIndex (3,4,5),true,(287717/1000000)⟩, ⟨areaIndex (1,4,5),true,(247773/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[455, 465, 22, 489, 8, 6],⟨areaIndex (2,5,8),false,(485743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[456, 466, 23, 490, 28, 11],⟨areaIndex (3,4,8),true,(25433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[457, 467, 24, 491, 14, 11],⟨areaIndex (4,8,9),true,(167971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[407, 46, 490, 54, 505, 40, 488],⟨areaIndex (1,2,7),true,(126097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[456, 32, 486, 0, 49, 48, 493],⟨areaIndex (0,7,8),true,(153981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[448, 467, 25, 26, 41, 15, 473],⟨areaIndex (3,4,7),true,(159289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 471, 41, 32, 14, 19],⟨areaIndex (0,5,8),true,(37789/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 477, 480, 485, 7],⟨areaIndex (2,3,7),true,(140191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 478, 481, 50, 34],⟨areaIndex (2,4,7),true,(36479/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 12, 479, 482, 38, 18, 6],⟨areaIndex (4,7,9),true,(27373/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[445, 475, 477, 8, 25, 42, 509],⟨areaIndex (0,1,8),true,(157473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[446, 476, 478, 9, 25, 506, 19],⟨areaIndex (0,2,8),true,(6737/15625)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(6737/15625)⟩, ⟨areaIndex (0,1,8),true,(157473/1000000)⟩, ⟨areaIndex (4,7,9),true,(27373/125000)⟩,
   ⟨areaIndex (2,4,7),true,(36479/200000)⟩, ⟨areaIndex (2,3,7),true,(140191/1000000)⟩, ⟨areaIndex (0,5,8),true,(37789/200000)⟩,
   ⟨areaIndex (3,4,7),true,(159289/1000000)⟩, ⟨areaIndex (0,7,8),true,(153981/1000000)⟩, ⟨areaIndex (1,2,7),true,(126097/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(167971/1000000)⟩, ⟨areaIndex (3,4,8),true,(25433/250000)⟩, ⟨areaIndex (2,5,8),false,(485743/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[447, 477, 479, 10, 14, 2, 474],⟨areaIndex (7,8,9),true,(3109/25000)⟩⟩, .regular ⟨.polynomial 24,[483, 17],⟨areaIndex (2,4,5),true,(714069/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[505, 501, 16],⟨areaIndex (0,3,9),true,(659/2000)⟩⟩, .regular ⟨.polynomial 27,[504, 8, 480],⟨areaIndex (0,4,5),true,(74989/200000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 503, 6],⟨areaIndex (0,4,9),true,(264333/500000)⟩⟩, .regular ⟨.polynomial 51,[13, 499, 8],⟨areaIndex (1,2,4),true,(100373/250000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 19, 488],⟨areaIndex (1,2,8),true,(167537/500000)⟩⟩, .regular ⟨.polynomial 28,[502, 501, 13],⟨areaIndex (1,3,4),true,(345289/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[493, 490, 23],⟨areaIndex (2,5,8),true,(329341/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 488, 486],⟨areaIndex (3,4,5),true,(71933/250000)⟩⟩,
   .regular ⟨.polynomial 49,[487, 19, 38],⟨areaIndex (4,5,9),true,(14099/31250)⟩⟩, .regular ⟨.polynomial 32,[38, 34, 522, 3, 471],⟨areaIndex (0,1,4),true,(241/1000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(241/1000)⟩, ⟨areaIndex (4,5,9),true,(14099/31250)⟩, ⟨areaIndex (3,4,5),true,(71933/250000)⟩,
   ⟨areaIndex (2,5,8),true,(329341/1000000)⟩, ⟨areaIndex (1,3,4),true,(345289/1000000)⟩, ⟨areaIndex (1,2,8),true,(167537/500000)⟩,
   ⟨areaIndex (1,2,4),true,(100373/250000)⟩, ⟨areaIndex (0,4,9),true,(264333/500000)⟩, ⟨areaIndex (0,4,5),true,(74989/200000)⟩,
   ⟨areaIndex (0,3,9),true,(659/2000)⟩, ⟨areaIndex (2,4,5),true,(714069/1000000)⟩, ⟨areaIndex (7,8,9),true,(3109/25000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 52,[526, 10, 32, 6, 482],⟨areaIndex (1,2,5),true,(127021/500000)⟩⟩, .regular ⟨.polynomial 33,[520, 498, 33, 16, 31],⟨areaIndex (0,2,7),true,(156889/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[49, 118, 502, 12, 33],⟨areaIndex (2,4,9),true,(40723/250000)⟩⟩, .regular ⟨.polynomial 3,[13, 497, 53, 500, 26],⟨areaIndex (2,4,7),true,(182401/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[523, 6, 12, 51, 34],⟨areaIndex (0,3,4),true,(305751/1000000)⟩⟩, .regular ⟨.polynomial 6,[524, 494, 518, 15, 484],⟨areaIndex (2,4,8),true,(238629/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 495, 519, 8, 485],⟨areaIndex (3,4,8),true,(50891/500000)⟩⟩, .regular ⟨.polynomial 8,[520, 8, 14, 496, 486],⟨areaIndex (4,8,9),true,(168041/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 500, 5, 10, 97],⟨areaIndex (2,3,4),true,(5091/31250)⟩⟩, .regular ⟨.polynomial 35,[41, 498, 17, 12, 39],⟨areaIndex (0,5,8),true,(94567/500000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 53, 18, 30, 42, 516, 492],⟨areaIndex (1,5,7),true,(99179/500000)⟩⟩, .regular ⟨.polynomial 37,[503, 31, 8, 518, 511, 517, 40],⟨areaIndex (1,7,9),true,(124229/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(124229/1000000)⟩, ⟨areaIndex (1,5,7),true,(99179/500000)⟩, ⟨areaIndex (0,5,8),true,(94567/500000)⟩,
   ⟨areaIndex (2,3,4),true,(5091/31250)⟩, ⟨areaIndex (4,8,9),true,(168041/1000000)⟩, ⟨areaIndex (3,4,8),true,(50891/500000)⟩,
   ⟨areaIndex (2,4,8),true,(238629/1000000)⟩, ⟨areaIndex (0,3,4),true,(305751/1000000)⟩, ⟨areaIndex (2,4,7),true,(182401/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(40723/250000)⟩, ⟨areaIndex (0,2,7),true,(156889/1000000)⟩, ⟨areaIndex (1,2,5),true,(127021/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 53,[51, 509, 519, 44, 527, 11, 43],⟨areaIndex (0,1,7),true,(61161/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 510, 31, 45, 528, 23, 44],⟨areaIndex (0,4,7),true,(216951/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[506, 17, 11, 505, 514, 503, 43],⟨areaIndex (5,8,9),true,(23791/125000)⟩⟩, .regular ⟨.polynomial 54,[2, 530, 522],⟨areaIndex (0,1,3),true,(154161/500000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 531, 32],⟨areaIndex (0,2,3),true,(1219/3125)⟩⟩, .regular ⟨.polynomial 14,[530, 7, 506],⟨areaIndex (0,4,5),true,(187567/500000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 529, 32],⟨areaIndex (0,4,9),true,(105787/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 510, 508],⟨areaIndex (3,4,5),true,(143891/500000)⟩⟩,
   .regular ⟨.polynomial 47,[509, 12, 5],⟨areaIndex (4,5,9),true,(451369/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (0,2,5),true,(187567/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(356109/500000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,4,5),false,(26159/31250)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(26159/31250)⟩, ⟨areaIndex (2,3,5),false,(356109/500000)⟩, ⟨areaIndex (0,2,5),true,(187567/500000)⟩,
   ⟨areaIndex (4,5,9),true,(451369/1000000)⟩, ⟨areaIndex (3,4,5),true,(143891/500000)⟩, ⟨areaIndex (0,4,9),true,(105787/200000)⟩,
   ⟨areaIndex (0,4,5),true,(187567/500000)⟩, ⟨areaIndex (0,2,3),true,(1219/3125)⟩, ⟨areaIndex (0,1,3),true,(154161/500000)⟩,
   ⟨areaIndex (5,8,9),true,(23791/125000)⟩, ⟨areaIndex (0,4,7),true,(216951/1000000)⟩, ⟨areaIndex (0,1,7),true,(61161/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 23,[34],⟨areaIndex (2,3,4),false,(285931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[508, 41, 540, 23, 538, 19, 18],⟨areaIndex (4,7,8),true,(114237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[509, 42, 541, 24, 16, 29, 517],⟨areaIndex (5,7,8),true,(71733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[509, 23, 13, 25, 36, 527, 519],⟨areaIndex (3,7,9),true,(28707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[507, 517, 18, 541, 15, 534, 17],⟨areaIndex (1,7,8),true,(116097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[508, 518, 19, 542, 12, 20, 531],⟨areaIndex (2,3,8),true,(10227/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[509, 519, 20, 543, 8, 6],⟨areaIndex (2,5,8),false,(7588/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[510, 520, 21, 544, 26, 11],⟨areaIndex (3,4,8),true,(10179/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[511, 521, 22, 545, 13, 11],⟨areaIndex (4,8,9),true,(168121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[461, 44, 544, 52, 559, 38, 542],⟨areaIndex (1,2,7),true,(7883/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[510, 30, 540, 0, 47, 46, 547],⟨areaIndex (0,7,8),true,(154097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[502, 521, 23, 24, 39, 15, 527],⟨areaIndex (3,4,7),true,(39831/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(39831/250000)⟩, ⟨areaIndex (0,7,8),true,(154097/1000000)⟩, ⟨areaIndex (1,2,7),true,(7883/62500)⟩,
   ⟨areaIndex (4,8,9),true,(168121/1000000)⟩, ⟨areaIndex (3,4,8),true,(10179/100000)⟩, ⟨areaIndex (2,5,8),false,(7588/15625)⟩,
   ⟨areaIndex (2,3,8),true,(10227/40000)⟩, ⟨areaIndex (1,7,8),true,(116097/1000000)⟩, ⟨areaIndex (3,7,9),true,(28707/200000)⟩,
   ⟨areaIndex (5,7,8),true,(71733/500000)⟩, ⟨areaIndex (4,7,8),true,(114237/1000000)⟩, ⟨areaIndex (2,3,4),false,(285931/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 525, 39, 30, 14, 18],⟨areaIndex (0,5,8),true,(47317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 531, 534, 539, 7],⟨areaIndex (2,3,7),true,(1753/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 532, 535, 48, 32],⟨areaIndex (2,4,7),true,(45611/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 12, 533, 536, 36, 18, 6],⟨areaIndex (4,7,9),true,(219137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[499, 529, 531, 8, 24, 40, 563],⟨areaIndex (0,1,8),true,(157561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[500, 530, 532, 9, 24, 560, 19],⟨areaIndex (0,2,8),true,(215747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[501, 531, 533, 10, 14, 2, 528],⟨areaIndex (7,8,9),true,(62197/500000)⟩⟩, .regular ⟨.polynomial 24,[537, 17],⟨areaIndex (2,4,5),true,(714087/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[557, 7, 533],⟨areaIndex (0,4,5),true,(93817/250000)⟩⟩, .regular ⟨.polynomial 44,[31, 556, 5],⟨areaIndex (0,4,9),true,(8267/15625)⟩⟩,
   .regular ⟨.polynomial 51,[12, 552, 7],⟨areaIndex (1,2,4),true,(100393/250000)⟩⟩, .regular ⟨.polynomial 48,[13, 18, 541],⟨areaIndex (1,2,8),true,(13409/40000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(13409/40000)⟩, ⟨areaIndex (1,2,4),true,(100393/250000)⟩, ⟨areaIndex (0,4,9),true,(8267/15625)⟩,
   ⟨areaIndex (0,4,5),true,(93817/250000)⟩, ⟨areaIndex (2,4,5),true,(714087/1000000)⟩, ⟨areaIndex (7,8,9),true,(62197/500000)⟩,
   ⟨areaIndex (0,2,8),true,(215747/500000)⟩, ⟨areaIndex (0,1,8),true,(157561/1000000)⟩, ⟨areaIndex (4,7,9),true,(219137/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(45611/250000)⟩, ⟨areaIndex (2,3,7),true,(1753/12500)⟩, ⟨areaIndex (0,5,8),true,(47317/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 28,[555, 554, 12],⟨areaIndex (1,3,4),true,(86331/250000)⟩⟩, .regular ⟨.polynomial 29,[546, 543, 22],⟨areaIndex (2,5,8),true,(164733/500000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 541, 539],⟨areaIndex (3,4,5),true,(28779/100000)⟩⟩, .regular ⟨.polynomial 49,[540, 18, 36],⟨areaIndex (4,5,9),true,(451449/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[578, 8, 30, 5, 534],⟨areaIndex (1,2,5),true,(254277/1000000)⟩⟩, .regular ⟨.polynomial 33,[572, 550, 31, 14, 29],⟨areaIndex (0,2,7),true,(78507/500000)⟩⟩,
   .regular ⟨.polynomial 1,[45, 170, 554, 10, 31],⟨areaIndex (2,4,9),true,(81467/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 549, 49, 552, 24],⟨areaIndex (2,4,7),true,(11403/62500)⟩⟩,
   .regular ⟨.polynomial 4,[558, 548, 556, 5, 31],⟨areaIndex (3,5,9),true,(248633/1000000)⟩⟩, .regular ⟨.polynomial 50,[576, 6, 12, 48, 33],⟨areaIndex (0,3,4),true,(305909/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[577, 547, 571, 14, 537],⟨areaIndex (2,4,8),true,(29829/125000)⟩⟩, .regular ⟨.polynomial 7,[1, 548, 572, 8, 538],⟨areaIndex (3,4,8),true,(101819/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101819/1000000)⟩, ⟨areaIndex (2,4,8),true,(29829/125000)⟩, ⟨areaIndex (0,3,4),true,(305909/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(248633/1000000)⟩, ⟨areaIndex (2,4,7),true,(11403/62500)⟩, ⟨areaIndex (2,4,9),true,(81467/500000)⟩,
   ⟨areaIndex (0,2,7),true,(78507/500000)⟩, ⟨areaIndex (1,2,5),true,(254277/1000000)⟩, ⟨areaIndex (4,5,9),true,(451449/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(28779/100000)⟩, ⟨areaIndex (2,5,8),true,(164733/500000)⟩, ⟨areaIndex (1,3,4),true,(86331/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 8,[573, 8, 14, 549, 539],⟨areaIndex (4,8,9),true,(168161/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 553, 6, 10, 150],⟨areaIndex (2,3,4),true,(81473/500000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 11, 17, 564, 38],⟨areaIndex (0,3,5),true,(342649/1000000)⟩⟩, .regular ⟨.polynomial 35,[41, 552, 18, 13, 39],⟨areaIndex (0,5,8),true,(189377/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 153, 180, 13, 20],⟨areaIndex (3,5,9),false,(570719/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 52, 20, 31, 43, 571, 547],⟨areaIndex (1,5,7),true,(24831/125000)⟩⟩,
   .regular ⟨.polynomial 37,[558, 32, 11, 573, 566, 572, 41],⟨areaIndex (1,7,9),true,(62133/500000)⟩⟩, .regular ⟨.polynomial 53,[51, 564, 574, 45, 582, 14, 44],⟨areaIndex (0,1,7),true,(122447/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 565, 32, 46, 583, 24, 45],⟨areaIndex (0,4,7),true,(108553/500000)⟩⟩, .regular ⟨.polynomial 11,[53, 558, 577, 582, 592, 9, 549],⟨areaIndex (1,4,8),true,(136261/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[562, 20, 15, 561, 570, 559, 45],⟨areaIndex (5,8,9),true,(190403/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 586, 578],⟨areaIndex (0,1,3),true,(308447/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(308447/1000000)⟩, ⟨areaIndex (5,8,9),true,(190403/1000000)⟩, ⟨areaIndex (1,4,8),true,(136261/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(108553/500000)⟩, ⟨areaIndex (0,1,7),true,(122447/1000000)⟩, ⟨areaIndex (1,7,9),true,(62133/500000)⟩,
   ⟨areaIndex (1,5,7),true,(24831/125000)⟩, ⟨areaIndex (3,5,9),false,(570719/1000000)⟩, ⟨areaIndex (0,5,8),true,(189377/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(342649/1000000)⟩, ⟨areaIndex (2,3,4),true,(81473/500000)⟩, ⟨areaIndex (4,8,9),true,(168161/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 14,[585, 8, 561],⟨areaIndex (0,4,5),true,(375377/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 584, 33],⟨areaIndex (0,4,9),true,(529243/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 578, 563],⟨areaIndex (1,4,5),true,(99129/200000)⟩⟩, .regular ⟨.polynomial 57,[581, 8, 35],⟨areaIndex (1,4,9),true,(436403/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 9, 562],⟨areaIndex (1,5,9),true,(207957/500000)⟩⟩, .regular ⟨.polynomial 17,[17, 568, 566],⟨areaIndex (3,4,5),true,(287819/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[567, 17, 7],⟨areaIndex (4,5,9),true,(112891/250000)⟩⟩, .regular ⟨.polynomial 43,[35],⟨areaIndex (2,4,9),false,(285913/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(375377/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(712181/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20],⟨areaIndex (2,4,5),false,(418527/500000)⟩⟩, .regular ⟨.polynomial 23,[39],⟨areaIndex (2,3,4),false,(285913/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(285913/1000000)⟩, ⟨areaIndex (2,4,5),false,(418527/500000)⟩, ⟨areaIndex (2,3,5),false,(712181/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(375377/1000000)⟩, ⟨areaIndex (2,4,9),false,(285913/1000000)⟩, ⟨areaIndex (4,5,9),true,(112891/250000)⟩,
   ⟨areaIndex (3,4,5),true,(287819/1000000)⟩, ⟨areaIndex (1,5,9),true,(207957/500000)⟩, ⟨areaIndex (1,4,9),true,(436403/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(99129/200000)⟩, ⟨areaIndex (0,4,9),true,(529243/1000000)⟩, ⟨areaIndex (0,4,5),true,(375377/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[567, 46, 599, 30, 597, 25, 24],⟨areaIndex (4,7,8),true,(114247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[568, 47, 600, 31, 21, 35, 576],⟨areaIndex (5,7,8),true,(71769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[565, 575, 22, 599, 14, 37, 594],⟨areaIndex (1,3,8),true,(357717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[566, 576, 23, 600, 19, 593, 21],⟨areaIndex (1,7,8),true,(14521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[567, 577, 24, 601, 7, 5],⟨areaIndex (2,5,8),false,(7587/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[568, 578, 25, 602, 31, 11],⟨areaIndex (3,4,8),true,(1591/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[569, 579, 26, 603, 16, 11],⟨areaIndex (4,8,9),true,(10513/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[519, 48, 602, 56, 617, 43, 600],⟨areaIndex (1,2,7),true,(126149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[568, 36, 598, 0, 51, 50, 605],⟨areaIndex (0,7,8),true,(154167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[560, 579, 26, 27, 44, 15, 585],⟨areaIndex (3,4,7),true,(31869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[11, 583, 44, 35, 570, 569],⟨areaIndex (1,2,8),false,(290811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[12, 584, 45, 36, 12],⟨areaIndex (2,4,8),false,(103647/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(103647/250000)⟩, ⟨areaIndex (1,2,8),false,(290811/500000)⟩, ⟨areaIndex (3,4,7),true,(31869/200000)⟩,
   ⟨areaIndex (0,7,8),true,(154167/1000000)⟩, ⟨areaIndex (1,2,7),true,(126149/1000000)⟩, ⟨areaIndex (4,8,9),true,(10513/62500)⟩,
   ⟨areaIndex (3,4,8),true,(1591/15625)⟩, ⟨areaIndex (2,5,8),false,(7587/15625)⟩, ⟨areaIndex (1,7,8),true,(14521/125000)⟩,
   ⟨areaIndex (1,3,8),true,(357717/1000000)⟩, ⟨areaIndex (5,7,8),true,(71769/500000)⟩, ⟨areaIndex (4,7,8),true,(114247/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[13, 585, 46, 37, 16, 185],⟨areaIndex (4,8,9),false,(188079/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[14, 586, 47, 38, 213, 186],⟨areaIndex (5,8,9),false,(96499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[9, 12, 592, 595, 580, 25, 611],⟨areaIndex (0,4,7),false,(436921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,8, false⟩,[10, 13, 593, 596, 4, 603],⟨areaIndex (1,7,8),false,(9619/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 14, 594, 597, 17, 556],⟨areaIndex (4,5,7),false,(138887/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[12, 15, 595, 598, 561, 30],⟨areaIndex (5,7,9),false,(149523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[1, 16, 17, 591, 47, 218, 235],⟨areaIndex (2,8,9),true,(168359/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(168359/1000000)⟩, ⟨areaIndex (5,7,9),false,(149523/500000)⟩, ⟨areaIndex (4,5,7),false,(138887/250000)⟩,
   ⟨areaIndex (1,7,8),false,(9619/31250)⟩, ⟨areaIndex (0,4,7),false,(436921/1000000)⟩, ⟨areaIndex (5,8,9),false,(96499/250000)⟩,
   ⟨areaIndex (4,8,9),false,(188079/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(308447/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(122447/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(677359/1000000)⟩, ⟨areaIndex (0,2,4),false,(106701/125000)⟩, ⟨areaIndex (0,2,5),true,(375377/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(135568635447/250000000000)⟩, ⟨areaIndex (0,3,5),true,(342649/1000000)⟩, ⟨areaIndex (0,3,5),false,(1270547/2000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(375377/1000000)⟩, ⟨areaIndex (0,4,7),true,(108553/500000)⟩,
   ⟨areaIndex (0,4,7),false,(436921/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),false,(54281507603/62500000000)⟩,
   ⟨areaIndex (0,7,8),true,(154167/1000000)⟩, ⟨areaIndex (1,2,5),true,(254277/1000000)⟩, ⟨areaIndex (1,2,5),false,(1084554990231/2000000000000)⟩,
   ⟨areaIndex (1,2,7),true,(126149/1000000)⟩, ⟨areaIndex (1,2,8),true,(13409/40000)⟩, ⟨areaIndex (1,2,8),false,(290811/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(309506615941/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(86331/250000)⟩,
   ⟨areaIndex (1,3,4),false,(60902975793/100000000000)⟩, ⟨areaIndex (1,3,5),true,(52064786723/100000000000)⟩, ⟨areaIndex (1,3,5),false,(766774725587/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(357717/1000000)⟩, ⟨areaIndex (1,3,8),false,(7178443183/12500000000)⟩,
   ⟨areaIndex (1,4,5),true,(99129/200000)⟩, ⟨areaIndex (1,4,5),false,(759750129133/1000000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(136261/1000000)⟩, ⟨areaIndex (1,4,9),true,(436403/1000000)⟩, ⟨areaIndex (1,4,9),false,(15675821997/20000000000)⟩,
   ⟨areaIndex (1,5,8),true,(266384995747/1000000000000)⟩, ⟨areaIndex (1,5,8),false,(189093127343/400000000000)⟩, ⟨areaIndex (1,5,9),true,(207957/500000)⟩,
   ⟨areaIndex (1,5,9),false,(1437185366581/2000000000000)⟩, ⟨areaIndex (1,7,8),true,(14521/125000)⟩, ⟨areaIndex (1,7,8),false,(9619/31250)⟩,
   ⟨areaIndex (2,3,4),true,(81473/500000)⟩, ⟨areaIndex (2,3,4),false,(285913/1000000)⟩, ⟨areaIndex (2,3,5),true,(11915992429/25000000000)⟩,
   ⟨areaIndex (2,3,5),false,(712181/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(714087/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(103647/250000)⟩, ⟨areaIndex (2,4,9),true,(81467/500000)⟩, ⟨areaIndex (2,4,9),false,(285913/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(164733/500000)⟩, ⟨areaIndex (2,5,8),false,(7587/15625)⟩,
   ⟨areaIndex (2,5,9),true,(304673/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(118673/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(168359/1000000)⟩, ⟨areaIndex (3,4,5),true,(287819/1000000)⟩, ⟨areaIndex (3,4,5),false,(13084007571/25000000000)⟩,
   ⟨areaIndex (3,4,7),true,(31869/200000)⟩, ⟨areaIndex (3,4,8),true,(1591/15625)⟩, ⟨areaIndex (3,4,8),false,(270373908233/1000000000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(248633/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(570719/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(112891/250000)⟩,
   ⟨areaIndex (4,5,9),false,(695327/1000000)⟩, ⟨areaIndex (4,7,8),true,(114247/1000000)⟩, ⟨areaIndex (4,8,9),true,(10513/62500)⟩,
   ⟨areaIndex (4,8,9),false,(188079/500000)⟩, ⟨areaIndex (5,7,8),true,(71769/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),false,(149523/500000)⟩, ⟨areaIndex (5,8,9),true,(190403/1000000)⟩, ⟨areaIndex (5,8,9),false,(96499/250000)⟩]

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
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphlStage2
