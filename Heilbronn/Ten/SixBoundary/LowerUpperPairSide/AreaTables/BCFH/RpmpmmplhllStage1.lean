module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhllStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((65359/500000),(329823/1000000)), ((72421/500000),(438231/1000000)), ((153611/250000),(171027/200000)), ((435007/1000000),(193199/250000)), ((153611/250000),(171027/200000)), ((573691/1000000),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((24939/62500),(672027/1000000)), ((5363/15625),(10781/20000)), ((845329/2000000),(78831/125000)), ((334379/500000),(220009/250000)), ((792789/1000000),(1)), ((130823/1000000),(840139/2000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(260011171047/500000000000)⟩, ⟨areaIndex (3,4,5),false,(27245127117/50000000000)⟩, ⟨areaIndex (2,8,9),false,(335891102953/800000000000)⟩,
   ⟨areaIndex (2,5,9),false,(69508140707/125000000000)⟩, ⟨areaIndex (2,5,8),false,(623763413343/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(96389/250000)⟩,
   ⟨areaIndex (2,4,8),false,(864941/2000000)⟩, ⟨areaIndex (2,4,5),false,(171027/200000)⟩, ⟨areaIndex (2,3,5),false,(309118371027/400000000000)⟩,
   ⟨areaIndex (2,3,4),false,(96389/250000)⟩, ⟨areaIndex (1,5,9),false,(180426490177/250000000000)⟩, ⟨areaIndex (1,4,9),false,(396861628777/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(190103133783/250000000000)⟩, ⟨areaIndex (1,3,5),false,(1545591438231/2000000000000)⟩, ⟨areaIndex (1,3,4),false,(325438921393/500000000000)⟩,
   ⟨areaIndex (1,2,8),false,(156270852637/250000000000)⟩, ⟨areaIndex (1,2,5),false,(1097822468163/2000000000000)⟩, ⟨areaIndex (1,2,4),false,(710293/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(137227897307/250000000000)⟩, ⟨areaIndex (0,5,9),false,(256831/400000)⟩, ⟨areaIndex (0,4,9),false,(43460874169/50000000000)⟩,
   ⟨areaIndex (0,4,5),false,(43925035437/80000000000)⟩, ⟨areaIndex (0,3,8),false,(1241411683919/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(256831/400000)⟩,
   ⟨areaIndex (0,3,4),false,(170578362421/250000000000)⟩, ⟨areaIndex (0,2,9),false,(162798376311/400000000000)⟩, ⟨areaIndex (0,2,4),false,(171027/200000)⟩,
   ⟨areaIndex (0,1,9),false,(738743627883/2000000000000)⟩, ⟨areaIndex (0,1,5),false,(112551305961/400000000000)⟩, ⟨areaIndex (0,1,3),false,(523947500763/1000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(793711205389/2000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(54189195891/500000000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(194533044079/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(22754872883/50000000000)⟩, ⟨areaIndex (2,3,4),true,(28973/200000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(512497028167/2000000000000)⟩, ⟨areaIndex (1,5,7),true,(240231818847/2000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(128228842999/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(51537173143/500000000000)⟩, ⟨areaIndex (0,5,7),true,(1520456013/15625000000)⟩, ⟨areaIndex (0,4,9),true,(883445225091/2000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(695322101047/2000000000000)⟩, ⟨areaIndex (0,2,7),true,(34961593087/250000000000)⟩, ⟨areaIndex (0,2,4),true,(153611/250000)⟩,
   ⟨areaIndex (0,2,3),true,(79421637579/250000000000)⟩, ⟨areaIndex (0,1,9),true,(6477937557/62500000000)⟩, ⟨areaIndex (0,1,8),true,(133180647791/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(51556858559/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(87395913669/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (260011171047/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (27245127117/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (335891102953/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (69508140707/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (623763413343/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (96389/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (864941/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (171027/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (309118371027/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (96389/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (180426490177/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (396861628777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (190103133783/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1545591438231/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (325438921393/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (156270852637/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (1097822468163/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (710293/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (137227897307/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (256831/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (43460874169/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (43925035437/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (1241411683919/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (256831/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (170578362421/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (162798376311/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (171027/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (738743627883/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (112551305961/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (523947500763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (793711205389/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (54189195891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (194533044079/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (22754872883/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (28973/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (512497028167/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (240231818847/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (128228842999/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (51537173143/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1520456013/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (883445225091/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (695322101047/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (34961593087/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (153611/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (79421637579/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (6477937557/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (133180647791/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (51556858559/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (87395913669/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,5,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 1 2 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 3 1 4 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 3 1 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 2 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 7 2 3 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 4 0 2 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 0 3 5 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 4 2 5 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 7 0 4 5 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 8 0 1 4 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 8 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 7 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 0 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[(4,5,7),(0,4,5)]), ((-1023/1000),[(4,5,7)]), ((-1023/1000),[(0,4,7)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((1),[(3,4,5),(4,5,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(3,4,7)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,2,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,2,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,5,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (3,4,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 3 4 5 7 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 8 2 3 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 9 0 1 3 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,2,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (4,5,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (0,4,9) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (1,4,9) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (4,5,9) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 4 0 3 7 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 7 0 1 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 3 5 7 8 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,1,4,7)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,5,7,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,7,8,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[65, 64, 38],⟨areaIndex (0,3,4),true,(147189/500000)⟩⟩, .regular ⟨.polynomial 1,[66, 62, 37],⟨areaIndex (0,3,5),true,(283309/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 62, 35],⟨areaIndex (0,4,5),true,(144537/500000)⟩⟩, .regular ⟨.polynomial 2,[24, 66, 36],⟨areaIndex (0,5,8),false,(363063/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[60, 59, 42],⟨areaIndex (1,3,4),true,(147189/500000)⟩⟩, .regular ⟨.polynomial 4,[59, 57, 38],⟨areaIndex (1,4,5),true,(55281/125000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 56, 36],⟨areaIndex (1,5,9),true,(61223/200000)⟩⟩, .regular ⟨.polynomial 6,[66, 53, 65, 54, 9],⟨areaIndex (1,2,3),true,(104887/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 49, 54, 53, 16],⟨areaIndex (2,4,9),true,(135817/1000000)⟩⟩, .regular ⟨.polynomial 8,[54, 49, 53, 52, 13],⟨areaIndex (2,4,7),true,(117337/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[85, 46, 75, 67, 33],⟨areaIndex (1,3,7),true,(99609/1000000)⟩⟩, .regular ⟨.polynomial 10,[80, 48, 10, 57, 20],⟨areaIndex (0,3,9),true,(36909/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(36909/250000)⟩, ⟨areaIndex (1,3,7),true,(99609/1000000)⟩, ⟨areaIndex (2,4,7),true,(117337/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(135817/1000000)⟩, ⟨areaIndex (1,2,3),true,(104887/1000000)⟩, ⟨areaIndex (1,5,9),true,(61223/200000)⟩,
   ⟨areaIndex (1,4,5),true,(55281/125000)⟩, ⟨areaIndex (1,3,4),true,(147189/500000)⟩, ⟨areaIndex (0,5,8),false,(363063/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(144537/500000)⟩, ⟨areaIndex (0,3,5),true,(283309/1000000)⟩, ⟨areaIndex (0,3,4),true,(147189/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[4, 49, 7, 58, 21],⟨areaIndex (1,3,9),true,(48153/500000)⟩⟩, .regular ⟨.polynomial 12,[61, 50, 59, 52, 22],⟨areaIndex (3,5,9),true,(177071/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[88, 4, 82, 69, 31],⟨areaIndex (0,4,7),true,(57259/500000)⟩⟩, .regular ⟨.polynomial 14,[89, 48, 78, 9, 36],⟨areaIndex (1,4,8),true,(54919/500000)⟩⟩,
   .regular ⟨.polynomial 15,[84, 49, 79, 61, 37],⟨areaIndex (2,4,8),true,(221623/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 50, 80, 56, 38],⟨areaIndex (3,4,8),true,(48559/500000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 50, 80, 51, 39],⟨areaIndex (4,8,9),true,(142037/1000000)⟩⟩, .regular ⟨.polynomial 18,[67, 49, 62, 5, 22],⟨areaIndex (3,5,7),true,(1652/15625)⟩⟩,
   .regular ⟨.polynomial 19,[86, 53, 83, 62, 26],⟨areaIndex (0,5,8),true,(134759/1000000)⟩⟩, .regular ⟨.polynomial 20,[61, 96, 72, 90, 80, 86, 43],⟨areaIndex (1,2,7),true,(11559/100000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 87, 56, 97, 77, 20, 46],⟨areaIndex (1,5,7),true,(170367/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 11, 53, 98, 16, 88, 46],⟨areaIndex (1,7,9),true,(27207/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(27207/250000)⟩, ⟨areaIndex (1,5,7),true,(170367/1000000)⟩, ⟨areaIndex (1,2,7),true,(11559/100000)⟩,
   ⟨areaIndex (0,5,8),true,(134759/1000000)⟩, ⟨areaIndex (3,5,7),true,(1652/15625)⟩, ⟨areaIndex (4,8,9),true,(142037/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(48559/500000)⟩, ⟨areaIndex (2,4,8),true,(221623/1000000)⟩, ⟨areaIndex (1,4,8),true,(54919/500000)⟩,
   ⟨areaIndex (0,4,7),true,(57259/500000)⟩, ⟨areaIndex (3,5,9),true,(177071/1000000)⟩, ⟨areaIndex (1,3,9),true,(48153/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[67, 12, 54, 93, 65, 89, 47],⟨areaIndex (2,7,9),true,(107809/1000000)⟩⟩, .regular ⟨.polynomial 24,[62, 92, 16, 90, 71, 10, 34],⟨areaIndex (0,7,9),true,(18823/200000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 10, 66, 100, 92, 81, 43],⟨areaIndex (0,7,8),true,(94147/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 82, 7, 101, 92, 21, 41],⟨areaIndex (0,5,7),true,(137169/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[71, 12, 68, 22, 70, 83, 45],⟨areaIndex (5,7,8),true,(21763/200000)⟩⟩, .regular ⟨.polynomial 28,[26, 69, 62, 96, 92, 72, 25],⟨areaIndex (2,4,7),true,(133691/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 70, 85, 96, 102, 13, 45],⟨areaIndex (0,4,7),true,(5769/50000)⟩⟩, .regular ⟨.polynomial 30,[106, 64, 88, 94, 104, 13, 54],⟨areaIndex (1,4,8),true,(4547/40000)⟩⟩,
   .regular ⟨.polynomial 31,[81, 62, 69, 75, 78, 66, 37],⟨areaIndex (3,5,7),true,(124673/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 63, 2, 19, 98, 65, 52],⟨areaIndex (3,4,7),true,(131939/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[83, 5, 73, 74, 82, 65, 41],⟨areaIndex (3,7,8),true,(9827/100000)⟩⟩, .regular ⟨.polynomial 34,[100, 4, 1],⟨areaIndex (0,3,4),true,(340319/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(340319/1000000)⟩, ⟨areaIndex (3,7,8),true,(9827/100000)⟩, ⟨areaIndex (3,4,7),true,(131939/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(124673/1000000)⟩, ⟨areaIndex (1,4,8),true,(4547/40000)⟩, ⟨areaIndex (0,4,7),true,(5769/50000)⟩,
   ⟨areaIndex (2,4,7),true,(133691/1000000)⟩, ⟨areaIndex (5,7,8),true,(21763/200000)⟩, ⟨areaIndex (0,5,7),true,(137169/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(94147/1000000)⟩, ⟨areaIndex (0,7,9),true,(18823/200000)⟩, ⟨areaIndex (2,7,9),true,(107809/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[101, 8, 3],⟨areaIndex (0,3,5),true,(177421/500000)⟩⟩, .regular ⟨.polynomial 36,[102, 10, 2],⟨areaIndex (0,3,8),true,(285417/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 17, 71],⟨areaIndex (0,4,5),true,(320759/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 94, 9],⟨areaIndex (1,2,4),true,(342281/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 95, 6],⟨areaIndex (1,3,4),true,(81137/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 93, 74],⟨areaIndex (1,4,5),true,(462923/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 18, 72],⟨areaIndex (1,5,9),true,(74439/200000)⟩⟩, .regular ⟨.polynomial 42,[86, 83, 14],⟨areaIndex (2,5,8),true,(58963/200000)⟩⟩,
   .regular ⟨.polynomial 43,[87, 19, 74],⟨areaIndex (2,5,9),true,(293809/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 80, 78],⟨areaIndex (3,4,5),true,(141559/500000)⟩⟩,
   .regular ⟨.polynomial 45,[79, 77, 17],⟨areaIndex (4,5,7),true,(58963/200000)⟩⟩, .regular ⟨.polynomial 46,[92],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(58963/200000)⟩, ⟨areaIndex (3,4,5),true,(141559/500000)⟩,
   ⟨areaIndex (2,5,9),true,(293809/1000000)⟩, ⟨areaIndex (2,5,8),true,(58963/200000)⟩, ⟨areaIndex (1,5,9),true,(74439/200000)⟩,
   ⟨areaIndex (1,4,5),true,(462923/1000000)⟩, ⟨areaIndex (1,3,4),true,(81137/250000)⟩, ⟨areaIndex (1,2,4),true,(342281/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(320759/1000000)⟩, ⟨areaIndex (0,3,8),true,(285417/1000000)⟩, ⟨areaIndex (0,3,5),true,(177421/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[3],⟨areaIndex (4,5,9),false,(706191/1000000)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [4, 68] ⟨areaIndex (0,2,9),true,(54701/500000)⟩,
   .support 49 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [11, 50] ⟨areaIndex (0,5,7),true,(157707/1000000)⟩, .support 50 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [4, 72] ⟨areaIndex (0,4,7),true,(68291/500000)⟩,
   .support 51 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [12, 66] ⟨areaIndex (1,2,3),true,(62253/500000)⟩, .support 52 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [6, 54] ⟨areaIndex (3,5,7),true,(137781/1000000)⟩,
   .support 53 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [8, 54] ⟨areaIndex (3,4,7),true,(87/625)⟩, .regular ⟨.polynomial 54,[16],⟨areaIndex (0,2,5),true,(320759/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10],⟨areaIndex (2,3,5),false,(358441/500000)⟩⟩, .regular ⟨.polynomial 56,[102],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[82, 3, 6, 123, 127, 126],⟨areaIndex (0,2,7),true,(73671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[83, 4, 7, 124, 135, 6, 19],⟨areaIndex (1,2,7),true,(133283/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(133283/1000000)⟩, ⟨areaIndex (0,2,7),true,(73671/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(358441/500000)⟩, ⟨areaIndex (0,2,5),true,(320759/1000000)⟩, ⟨areaIndex (3,4,7),true,(87/625)⟩,
   ⟨areaIndex (3,5,7),true,(137781/1000000)⟩, ⟨areaIndex (1,2,3),true,(62253/500000)⟩, ⟨areaIndex (0,4,7),true,(68291/500000)⟩,
   ⟨areaIndex (0,5,7),true,(157707/1000000)⟩, ⟨areaIndex (0,2,9),true,(54701/500000)⟩, ⟨areaIndex (4,5,9),false,(706191/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[83, 6, 9, 125, 135, 117],⟨areaIndex (1,3,7),true,(111799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[84, 7, 10, 126, 131, 48, 18],⟨areaIndex (1,7,9),true,(137841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[85, 8, 11, 127, 12, 108, 17],⟨areaIndex (2,7,9),true,(25121/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,4,5, true⟩,[86, 9, 12, 128, 84, 64],⟨areaIndex (4,5,7),false,(234257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[85, 97, 43, 127, 84, 83],⟨areaIndex (0,8,9),false,(341759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[86, 98, 44, 128, 137, 120, 42],⟨areaIndex (1,7,8),true,(13263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[87, 99, 45, 129, 10, 73],⟨areaIndex (2,5,8),false,(511121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[88, 100, 46, 130, 31, 21],⟨areaIndex (3,4,8),true,(105597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[89, 101, 47, 131, 56, 105, 54],⟨areaIndex (3,8,9),true,(58247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[88, 99, 43, 18, 33, 23, 106],⟨areaIndex (3,4,7),true,(156689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[89, 100, 44, 19, 32, 105, 1],⟨areaIndex (3,7,8),true,(1583/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[88, 41, 126, 11, 142, 137, 134],⟨areaIndex (0,7,8),true,(66953/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66953/500000)⟩, ⟨areaIndex (3,7,8),true,(1583/12500)⟩, ⟨areaIndex (3,4,7),true,(156689/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(58247/500000)⟩, ⟨areaIndex (3,4,8),true,(105597/1000000)⟩, ⟨areaIndex (2,5,8),false,(511121/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(13263/125000)⟩, ⟨areaIndex (0,8,9),false,(341759/500000)⟩, ⟨areaIndex (4,5,7),false,(234257/500000)⟩,
   ⟨areaIndex (2,7,9),true,(25121/200000)⟩, ⟨areaIndex (1,7,9),true,(137841/1000000)⟩, ⟨areaIndex (1,3,7),true,(111799/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[86, 2, 127, 11, 145, 35, 33],⟨areaIndex (0,5,7),true,(84767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[83, 103, 11, 50, 32, 27, 110],⟨areaIndex (3,4,7),true,(39787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[81, 27, 117, 44, 150, 148, 147],⟨areaIndex (0,1,7),true,(52657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[82, 108, 31, 58, 19, 36],⟨areaIndex (0,5,8),true,(36367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 47, 116, 119, 121, 59],⟨areaIndex (2,4,7),true,(833/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[78, 110, 112, 9, 101, 100],⟨areaIndex (0,3,8),false,(34879/62500)⟩⟩,
   .regular ⟨.polynomial 0,[143, 26, 4],⟨areaIndex (0,3,4),true,(38873/100000)⟩⟩, .regular ⟨.polynomial 1,[144, 6, 25],⟨areaIndex (0,3,5),true,(80063/200000)⟩⟩,
   .regular ⟨.polynomial 57,[145, 8, 9],⟨areaIndex (0,3,8),true,(176773/500000)⟩⟩, .regular ⟨.polynomial 2,[144, 5, 114],⟨areaIndex (0,4,5),true,(82867/250000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 137, 5],⟨areaIndex (1,2,4),true,(392883/1000000)⟩⟩, .regular ⟨.polynomial 59,[23, 17, 123],⟨areaIndex (1,2,8),true,(332387/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(332387/1000000)⟩, ⟨areaIndex (1,2,4),true,(392883/1000000)⟩, ⟨areaIndex (0,4,5),true,(82867/250000)⟩,
   ⟨areaIndex (0,3,8),true,(176773/500000)⟩, ⟨areaIndex (0,3,5),true,(80063/200000)⟩, ⟨areaIndex (0,3,4),true,(38873/100000)⟩,
   ⟨areaIndex (0,3,8),false,(34879/62500)⟩, ⟨areaIndex (2,4,7),true,(833/5000)⟩, ⟨areaIndex (0,5,8),true,(36367/250000)⟩,
   ⟨areaIndex (0,1,7),true,(52657/500000)⟩, ⟨areaIndex (3,4,7),true,(39787/250000)⟩, ⟨areaIndex (0,5,7),true,(84767/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[23, 139, 10],⟨areaIndex (1,3,4),true,(363947/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 23, 115],⟨areaIndex (1,5,9),true,(50151/125000)⟩⟩,
   .regular ⟨.polynomial 60,[129, 23, 116],⟨areaIndex (2,5,9),true,(62321/200000)⟩⟩, .regular ⟨.polynomial 61,[19, 122, 120],⟨areaIndex (3,4,5),true,(291597/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 134, 146, 137, 40],⟨areaIndex (1,2,3),true,(163433/1000000)⟩⟩, .regular ⟨.polynomial 7,[138, 2, 135, 134, 32],⟨areaIndex (2,4,9),true,(152999/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[159, 127, 11, 136, 32],⟨areaIndex (0,3,9),true,(42939/200000)⟩⟩, .regular ⟨.polynomial 11,[2, 128, 6, 137, 33],⟨areaIndex (1,3,9),true,(80141/500000)⟩⟩,
   .regular ⟨.polynomial 12,[140, 129, 138, 4, 34],⟨areaIndex (3,5,9),true,(28367/125000)⟩⟩, .regular ⟨.polynomial 16,[14, 126, 156, 5, 114],⟨areaIndex (3,4,8),true,(115233/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[139, 131, 4, 6, 45],⟨areaIndex (2,3,4),true,(15457/100000)⟩⟩, .regular ⟨.polynomial 64,[39, 128, 13, 51, 102],⟨areaIndex (0,5,8),true,(3729/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(3729/25000)⟩, ⟨areaIndex (2,3,4),true,(15457/100000)⟩, ⟨areaIndex (3,4,8),true,(115233/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(28367/125000)⟩, ⟨areaIndex (1,3,9),true,(80141/500000)⟩, ⟨areaIndex (0,3,9),true,(42939/200000)⟩,
   ⟨areaIndex (2,4,9),true,(152999/1000000)⟩, ⟨areaIndex (1,2,3),true,(163433/1000000)⟩, ⟨areaIndex (3,4,5),true,(291597/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(62321/200000)⟩, ⟨areaIndex (1,5,9),true,(50151/125000)⟩, ⟨areaIndex (1,3,4),true,(363947/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[136, 171, 30, 165, 12, 161, 18],⟨areaIndex (1,2,7),true,(144921/1000000)⟩⟩, .regular ⟨.polynomial 21,[55, 162, 50, 172, 152, 17, 121],⟨areaIndex (1,5,7),true,(6037/31250)⟩⟩,
   .regular ⟨.polynomial 22,[0, 7, 128, 173, 12, 163, 121],⟨areaIndex (1,7,9),true,(5921/40000)⟩⟩, .regular ⟨.polynomial 65,[52, 8, 129, 20, 131, 164, 122],⟨areaIndex (4,7,9),true,(53091/250000)⟩⟩,
   .regular ⟨.polynomial 24,[137, 41, 10, 165, 146, 48, 42],⟨areaIndex (0,7,9),true,(13279/100000)⟩⟩, .regular ⟨.polynomial 27,[144, 69, 141, 59, 57, 156, 118],⟨areaIndex (5,7,8),true,(22819/200000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 135, 159, 165, 175, 8, 125],⟨areaIndex (1,4,8),true,(116299/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 133, 140, 146, 149, 56, 55],⟨areaIndex (3,5,7),true,(82421/500000)⟩⟩,
   .regular ⟨.polynomial 66,[141, 60, 14, 139, 150, 137, 46],⟨areaIndex (5,8,9),true,(32873/200000)⟩⟩, .regular ⟨.polynomial 67,[180, 135, 170, 19, 30, 12, 124],⟨areaIndex (1,3,7),true,(120651/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 136, 54, 13, 171, 138, 125],⟨areaIndex (3,4,7),true,(162059/1000000)⟩⟩, .regular ⟨.polynomial 34,[172, 55, 0],⟨areaIndex (0,3,4),true,(391641/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(391641/1000000)⟩, ⟨areaIndex (3,4,7),true,(162059/1000000)⟩, ⟨areaIndex (1,3,7),true,(120651/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(32873/200000)⟩, ⟨areaIndex (3,5,7),true,(82421/500000)⟩, ⟨areaIndex (1,4,8),true,(116299/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(22819/200000)⟩, ⟨areaIndex (0,7,9),true,(13279/100000)⟩, ⟨areaIndex (4,7,9),true,(53091/250000)⟩,
   ⟨areaIndex (1,7,9),true,(5921/40000)⟩, ⟨areaIndex (1,5,7),true,(6037/31250)⟩, ⟨areaIndex (1,2,7),true,(144921/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[173, 35, 4],⟨areaIndex (0,3,5),true,(26711/62500)⟩⟩, .regular ⟨.polynomial 37,[172, 13, 142],⟨areaIndex (0,4,5),true,(8379/25000)⟩⟩,
   .regular ⟨.polynomial 68,[58, 9, 10],⟨areaIndex (0,4,9),true,(60217/125000)⟩⟩, .regular ⟨.polynomial 69,[14, 45, 151],⟨areaIndex (1,2,8),true,(13761/40000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 164, 145],⟨areaIndex (1,4,5),true,(465547/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 14, 143],⟨areaIndex (1,5,9),true,(434209/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[157, 154, 12],⟨areaIndex (2,5,8),true,(60019/200000)⟩⟩, .regular ⟨.polynomial 44,[21, 150, 148],⟨areaIndex (3,4,5),true,(301233/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[149, 147, 14],⟨areaIndex (4,5,7),true,(60019/200000)⟩⟩, .regular ⟨.polynomial 70,[150, 98, 12],⟨areaIndex (4,5,9),true,(199701/500000)⟩⟩,
   .regular ⟨.polynomial 47,[31],⟨areaIndex (4,5,9),false,(137679/200000)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [32, 138] ⟨areaIndex (0,2,9),true,(29007/250000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(29007/250000)⟩, ⟨areaIndex (4,5,9),false,(137679/200000)⟩, ⟨areaIndex (4,5,9),true,(199701/500000)⟩,
   ⟨areaIndex (4,5,7),true,(60019/200000)⟩, ⟨areaIndex (3,4,5),true,(301233/1000000)⟩, ⟨areaIndex (2,5,8),true,(60019/200000)⟩,
   ⟨areaIndex (1,5,9),true,(434209/1000000)⟩, ⟨areaIndex (1,4,5),true,(465547/1000000)⟩, ⟨areaIndex (1,2,8),true,(13761/40000)⟩,
   ⟨areaIndex (0,4,9),true,(60217/125000)⟩, ⟨areaIndex (0,4,5),true,(8379/25000)⟩, ⟨areaIndex (0,3,5),true,(26711/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 49 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [10, 56] ⟨areaIndex (0,5,7),true,(181663/1000000)⟩, .support 50 ⟨areaIndex (4,5,7), areaIndex (0,4,5), areaIndex (0,4,7), (1023/1000)⟩ [4, 142] ⟨areaIndex (0,4,7),true,(34757/250000)⟩,
   .regular ⟨.polynomial 54,[12],⟨areaIndex (0,2,5),true,(8379/25000)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (2,3,5),false,(698767/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[29],⟨areaIndex (2,4,5),false,(84543/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[148, 21, 4, 190, 195, 33, 11],⟨areaIndex (1,7,9),true,(3351/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[149, 22, 5, 191, 6, 172, 39],⟨areaIndex (2,7,9),true,(5223/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,4,5, true⟩,[150, 23, 6, 192, 148, 128],⟨areaIndex (4,5,7),false,(468359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[50, 57, 56, 193, 204, 39, 16],⟨areaIndex (1,2,7),true,(37933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[150, 162, 33, 192, 54, 184, 31],⟨areaIndex (1,7,8),true,(56027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[151, 163, 34, 193, 7, 5],⟨areaIndex (2,5,8),false,(62783/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[152, 164, 35, 194, 23, 15],⟨areaIndex (3,4,8),true,(58679/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(58679/500000)⟩, ⟨areaIndex (2,5,8),false,(62783/125000)⟩, ⟨areaIndex (1,7,8),true,(56027/500000)⟩,
   ⟨areaIndex (1,2,7),true,(37933/250000)⟩, ⟨areaIndex (4,5,7),false,(468359/1000000)⟩, ⟨areaIndex (2,7,9),true,(5223/40000)⟩,
   ⟨areaIndex (1,7,9),true,(3351/20000)⟩, ⟨areaIndex (2,4,5),false,(84543/100000)⟩, ⟨areaIndex (2,3,5),false,(698767/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(8379/25000)⟩, ⟨areaIndex (0,4,7),true,(34757/250000)⟩, ⟨areaIndex (0,5,7),true,(181663/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[153, 165, 36, 195, 41, 169, 39],⟨areaIndex (3,8,9),true,(68149/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[154, 166, 37, 196, 22, 15],⟨areaIndex (4,8,9),true,(74623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[153, 164, 33, 13, 26, 18, 171],⟨areaIndex (3,4,7),true,(179321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[154, 165, 34, 14, 54, 170, 2],⟨areaIndex (3,7,8),true,(35747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[150, 1, 191, 30, 209, 27, 26],⟨areaIndex (0,5,7),true,(37133/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[151, 2, 192, 31, 208, 56, 200],⟨areaIndex (0,7,8),true,(141297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 21, 181, 61, 214, 212, 211],⟨areaIndex (0,1,7),true,(21091/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 172, 24, 122, 215, 213, 212],⟨areaIndex (0,1,8),true,(133191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 173, 25, 123, 17, 30],⟨areaIndex (0,5,8),true,(155837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 39, 181, 184, 186, 124],⟨areaIndex (2,4,7),true,(84769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 40, 182, 185, 188, 49, 9],⟨areaIndex (3,7,9),true,(15727/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[24, 38, 9, 176, 167, 166, 52],⟨areaIndex (0,3,8),false,(69051/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(69051/125000)⟩, ⟨areaIndex (3,7,9),true,(15727/125000)⟩, ⟨areaIndex (2,4,7),true,(84769/500000)⟩,
   ⟨areaIndex (0,5,8),true,(155837/1000000)⟩, ⟨areaIndex (0,1,8),true,(133191/1000000)⟩, ⟨areaIndex (0,1,7),true,(21091/200000)⟩,
   ⟨areaIndex (0,7,8),true,(141297/1000000)⟩, ⟨areaIndex (0,5,7),true,(37133/200000)⟩, ⟨areaIndex (3,7,8),true,(35747/250000)⟩,
   ⟨areaIndex (3,4,7),true,(179321/1000000)⟩, ⟨areaIndex (4,8,9),true,(74623/500000)⟩, ⟨areaIndex (3,8,9),true,(68149/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[209, 22, 9],⟨areaIndex (0,3,4),true,(411349/1000000)⟩⟩, .regular ⟨.polynomial 1,[210, 8, 41],⟨areaIndex (0,3,5),true,(443507/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[211, 8, 10],⟨areaIndex (0,3,8),true,(75457/200000)⟩⟩, .regular ⟨.polynomial 2,[210, 6, 180],⟨areaIndex (0,4,5),true,(341837/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[26, 47, 48],⟨areaIndex (0,4,9),true,(242091/500000)⟩⟩, .regular ⟨.polynomial 58,[20, 204, 7],⟨areaIndex (1,2,4),true,(41427/100000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 20, 190],⟨areaIndex (1,2,8),true,(178393/500000)⟩⟩, .regular ⟨.polynomial 72,[206, 25, 51],⟨areaIndex (1,4,9),true,(236457/500000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 26, 182],⟨areaIndex (1,5,9),true,(226867/500000)⟩⟩, .regular ⟨.polynomial 60,[196, 26, 183],⟨areaIndex (2,5,9),true,(12663/40000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 189, 187],⟨areaIndex (3,4,5),true,(151679/500000)⟩⟩, .regular ⟨.polynomial 73,[188, 21, 50],⟨areaIndex (4,5,9),true,(406611/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(406611/1000000)⟩, ⟨areaIndex (3,4,5),true,(151679/500000)⟩, ⟨areaIndex (2,5,9),true,(12663/40000)⟩,
   ⟨areaIndex (1,5,9),true,(226867/500000)⟩, ⟨areaIndex (1,4,9),true,(236457/500000)⟩, ⟨areaIndex (1,2,8),true,(178393/500000)⟩,
   ⟨areaIndex (1,2,4),true,(41427/100000)⟩, ⟨areaIndex (0,4,9),true,(242091/500000)⟩, ⟨areaIndex (0,4,5),true,(341837/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(75457/200000)⟩, ⟨areaIndex (0,3,5),true,(443507/1000000)⟩, ⟨areaIndex (0,3,4),true,(411349/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[6, 202, 214, 61, 108],⟨areaIndex (1,2,3),true,(86441/500000)⟩⟩, .regular ⟨.polynomial 7,[62, 3, 203, 202, 33],⟨areaIndex (2,4,9),true,(162393/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[227, 195, 13, 204, 100],⟨areaIndex (0,3,9),true,(221569/1000000)⟩⟩, .regular ⟨.polynomial 12,[207, 196, 205, 4, 101],⟨areaIndex (3,5,9),true,(23051/100000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 193, 223, 5, 181],⟨areaIndex (3,4,8),true,(3783/31250)⟩⟩, .regular ⟨.polynomial 17,[224, 5, 12, 194, 182],⟨areaIndex (4,8,9),true,(75441/500000)⟩⟩,
   .regular ⟨.polynomial 63,[207, 199, 4, 7, 43],⟨areaIndex (2,3,4),true,(165319/1000000)⟩⟩, .regular ⟨.polynomial 64,[40, 196, 15, 48, 38],⟨areaIndex (0,5,8),true,(158207/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[222, 201, 12, 210, 116],⟨areaIndex (1,3,9),true,(171993/1000000)⟩⟩, .regular ⟨.polynomial 20,[205, 240, 35, 234, 14, 230, 21],⟨areaIndex (1,2,7),true,(76967/500000)⟩⟩,
   .regular ⟨.polynomial 21,[53, 231, 49, 241, 221, 20, 190],⟨areaIndex (1,5,7),true,(200781/1000000)⟩⟩, .regular ⟨.polynomial 65,[50, 8, 197, 22, 11, 232, 190],⟨areaIndex (4,7,9),true,(13877/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(13877/62500)⟩, ⟨areaIndex (1,5,7),true,(200781/1000000)⟩, ⟨areaIndex (1,2,7),true,(76967/500000)⟩,
   ⟨areaIndex (1,3,9),true,(171993/1000000)⟩, ⟨areaIndex (0,5,8),true,(158207/1000000)⟩, ⟨areaIndex (2,3,4),true,(165319/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(75441/500000)⟩, ⟨areaIndex (3,4,8),true,(3783/31250)⟩, ⟨areaIndex (3,5,9),true,(23051/100000)⟩,
   ⟨areaIndex (0,3,9),true,(221569/1000000)⟩, ⟨areaIndex (2,4,9),true,(162393/1000000)⟩, ⟨areaIndex (1,2,3),true,(86441/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 75,[233, 16, 25, 242, 9, 223, 182],⟨areaIndex (0,7,9),true,(69547/500000)⟩⟩, .regular ⟨.polynomial 27,[212, 66, 209, 56, 54, 224, 186],⟨areaIndex (5,7,8),true,(57737/500000)⟩⟩,
   .regular ⟨.polynomial 76,[245, 53, 24, 225, 243, 35, 183],⟨areaIndex (0,4,7),true,(35707/250000)⟩⟩, .regular ⟨.polynomial 30,[246, 204, 228, 234, 244, 10, 194],⟨areaIndex (1,4,8),true,(117143/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 202, 209, 215, 218, 55, 124],⟨areaIndex (3,5,7),true,(84857/500000)⟩⟩, .regular ⟨.polynomial 66,[210, 58, 15, 208, 219, 206, 115],⟨areaIndex (5,8,9),true,(21103/125000)⟩⟩,
   .regular ⟨.polynomial 67,[249, 204, 239, 21, 35, 14, 193],⟨areaIndex (1,3,7),true,(2014/15625)⟩⟩, .regular ⟨.polynomial 34,[240, 4, 40],⟨areaIndex (0,3,4),true,(415149/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[241, 39, 3],⟨areaIndex (0,3,5),true,(448379/1000000)⟩⟩, .regular ⟨.polynomial 37,[240, 13, 210],⟨areaIndex (0,4,5),true,(344207/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 9, 10],⟨areaIndex (0,4,9),true,(251977/500000)⟩⟩, .regular ⟨.polynomial 69,[13, 49, 219],⟨areaIndex (1,2,8),true,(89747/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(89747/250000)⟩, ⟨areaIndex (0,4,9),true,(251977/500000)⟩, ⟨areaIndex (0,4,5),true,(344207/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(448379/1000000)⟩, ⟨areaIndex (0,3,4),true,(415149/1000000)⟩, ⟨areaIndex (1,3,7),true,(2014/15625)⟩,
   ⟨areaIndex (5,8,9),true,(21103/125000)⟩, ⟨areaIndex (3,5,7),true,(84857/500000)⟩, ⟨areaIndex (1,4,8),true,(117143/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(35707/250000)⟩, ⟨areaIndex (5,7,8),true,(57737/500000)⟩, ⟨areaIndex (0,7,9),true,(69547/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[8, 232, 213],⟨areaIndex (1,4,5),true,(466391/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 55, 211],⟨areaIndex (1,5,9),true,(461331/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[225, 222, 12],⟨areaIndex (2,5,8),true,(150737/500000)⟩⟩, .regular ⟨.polynomial 44,[22, 218, 216],⟨areaIndex (3,4,5),true,(19191/62500)⟩⟩,
   .regular ⟨.polynomial 45,[217, 215, 14],⟨areaIndex (4,5,7),true,(150737/500000)⟩⟩, .regular ⟨.polynomial 70,[218, 23, 11],⟨areaIndex (4,5,9),true,(206353/500000)⟩⟩,
   .regular ⟨.polynomial 47,[32],⟨areaIndex (4,5,9),false,(27337/40000)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [33, 206] ⟨areaIndex (0,2,9),true,(117879/1000000)⟩,
   .support 49 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [10, 60] ⟨areaIndex (0,5,7),true,(186619/1000000)⟩, .regular ⟨.polynomial 54,[11],⟨areaIndex (0,2,5),true,(344207/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6],⟨areaIndex (2,3,5),false,(43309/62500)⟩⟩, .regular ⟨.polynomial 56,[28],⟨areaIndex (2,4,5),false,(834681/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(834681/1000000)⟩, ⟨areaIndex (2,3,5),false,(43309/62500)⟩, ⟨areaIndex (0,2,5),true,(344207/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(186619/1000000)⟩, ⟨areaIndex (0,2,9),true,(117879/1000000)⟩, ⟨areaIndex (4,5,9),false,(27337/40000)⟩,
   ⟨areaIndex (4,5,9),true,(206353/500000)⟩, ⟨areaIndex (4,5,7),true,(150737/500000)⟩, ⟨areaIndex (3,4,5),true,(19191/62500)⟩,
   ⟨areaIndex (2,5,8),true,(150737/500000)⟩, ⟨areaIndex (1,5,9),true,(461331/1000000)⟩, ⟨areaIndex (1,4,5),true,(466391/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[215, 19, 3, 257, 262, 27, 10],⟨areaIndex (1,7,9),true,(175319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[216, 20, 4, 258, 5, 239, 39],⟨areaIndex (2,7,9),true,(131959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[50, 58, 56, 259, 270, 37, 14],⟨areaIndex (1,2,7),true,(39553/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[216, 228, 31, 258, 56, 250, 28],⟨areaIndex (1,7,8),true,(22673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[217, 229, 32, 259, 6, 4],⟨areaIndex (2,5,8),false,(61703/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[218, 230, 33, 260, 21, 13],⟨areaIndex (3,4,8),true,(61163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[219, 231, 34, 261, 39, 235, 38],⟨areaIndex (3,8,9),true,(34517/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[220, 232, 35, 262, 20, 13],⟨areaIndex (4,8,9),true,(155263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[219, 230, 31, 11, 24, 16, 237],⟨areaIndex (3,4,7),true,(11627/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[220, 231, 32, 12, 54, 236, 2],⟨areaIndex (3,7,8),true,(5891/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[216, 1, 257, 27, 275, 25, 24],⟨areaIndex (0,5,7),true,(7741/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[217, 2, 258, 28, 63, 56, 266],⟨areaIndex (0,7,8),true,(145107/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(145107/1000000)⟩, ⟨areaIndex (0,5,7),true,(7741/40000)⟩, ⟨areaIndex (3,7,8),true,(5891/40000)⟩,
   ⟨areaIndex (3,4,7),true,(11627/62500)⟩, ⟨areaIndex (4,8,9),true,(155263/1000000)⟩, ⟨areaIndex (3,8,9),true,(34517/250000)⟩,
   ⟨areaIndex (3,4,8),true,(61163/500000)⟩, ⟨areaIndex (2,5,8),false,(61703/125000)⟩, ⟨areaIndex (1,7,8),true,(22673/200000)⟩,
   ⟨areaIndex (1,2,7),true,(39553/250000)⟩, ⟨areaIndex (2,7,9),true,(131959/1000000)⟩, ⟨areaIndex (1,7,9),true,(175319/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 19, 247, 62, 280, 278, 277],⟨areaIndex (0,1,7),true,(21123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 238, 22, 188, 281, 279, 278],⟨areaIndex (0,1,8),true,(16737/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 239, 23, 189, 16, 28],⟨areaIndex (0,5,8),true,(162673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 37, 247, 250, 252, 190],⟨areaIndex (2,4,7),true,(34501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 38, 248, 251, 254, 48, 9],⟨areaIndex (3,7,9),true,(63699/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[22, 35, 9, 242, 233, 232, 50],⟨areaIndex (0,3,8),false,(550173/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[275, 39, 9],⟨areaIndex (0,3,4),true,(21093/50000)⟩⟩, .regular ⟨.polynomial 1,[276, 8, 38],⟨areaIndex (0,3,5),true,(456239/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[277, 8, 10],⟨areaIndex (0,3,8),true,(192691/500000)⟩⟩, .regular ⟨.polynomial 2,[276, 6, 246],⟨areaIndex (0,4,5),true,(348673/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 269, 6],⟨areaIndex (1,2,4),true,(423717/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 19, 255],⟨areaIndex (1,2,8),true,(364577/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(364577/1000000)⟩, ⟨areaIndex (1,2,4),true,(423717/1000000)⟩, ⟨areaIndex (0,4,5),true,(348673/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(192691/500000)⟩, ⟨areaIndex (0,3,5),true,(456239/1000000)⟩, ⟨areaIndex (0,3,4),true,(21093/50000)⟩,
   ⟨areaIndex (0,3,8),false,(550173/1000000)⟩, ⟨areaIndex (3,7,9),true,(63699/500000)⟩, ⟨areaIndex (2,4,7),true,(34501/200000)⟩,
   ⟨areaIndex (0,5,8),true,(162673/1000000)⟩, ⟨areaIndex (0,1,8),true,(16737/125000)⟩, ⟨areaIndex (0,1,7),true,(21123/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[41, 271, 15],⟨areaIndex (1,3,4),true,(50991/125000)⟩⟩, .regular ⟨.polynomial 72,[272, 24, 49],⟨areaIndex (1,4,9),true,(490351/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 25, 248],⟨areaIndex (1,5,9),true,(4691/10000)⟩⟩, .regular ⟨.polynomial 60,[262, 25, 249],⟨areaIndex (2,5,9),true,(317959/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 255, 253],⟨areaIndex (3,4,5),true,(154163/500000)⟩⟩, .regular ⟨.polynomial 73,[254, 21, 47],⟨areaIndex (4,5,9),true,(417087/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 268, 280, 59, 174],⟨areaIndex (1,2,3),true,(8951/50000)⟩⟩, .regular ⟨.polynomial 7,[60, 3, 269, 268, 32],⟨areaIndex (2,4,9),true,(84499/500000)⟩⟩,
   .regular ⟨.polynomial 10,[293, 261, 13, 270, 166],⟨areaIndex (0,3,9),true,(56191/250000)⟩⟩, .regular ⟨.polynomial 11,[2, 262, 8, 271, 167],⟨areaIndex (1,3,9),true,(89193/500000)⟩⟩,
   .regular ⟨.polynomial 12,[274, 263, 272, 5, 168],⟨areaIndex (3,5,9),true,(11601/50000)⟩⟩, .regular ⟨.polynomial 16,[16, 260, 290, 6, 248],⟨areaIndex (3,4,8),true,(61839/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(61839/500000)⟩, ⟨areaIndex (3,5,9),true,(11601/50000)⟩, ⟨areaIndex (1,3,9),true,(89193/500000)⟩,
   ⟨areaIndex (0,3,9),true,(56191/250000)⟩, ⟨areaIndex (2,4,9),true,(84499/500000)⟩, ⟨areaIndex (1,2,3),true,(8951/50000)⟩,
   ⟨areaIndex (4,5,9),true,(417087/1000000)⟩, ⟨areaIndex (3,4,5),true,(154163/500000)⟩, ⟨areaIndex (2,5,9),true,(317959/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(4691/10000)⟩, ⟨areaIndex (1,4,9),true,(490351/1000000)⟩, ⟨areaIndex (1,3,4),true,(50991/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[291, 6, 49, 261, 249],⟨areaIndex (4,8,9),true,(31201/200000)⟩⟩, .regular ⟨.polynomial 63,[274, 266, 5, 8, 42],⟨areaIndex (2,3,4),true,(85341/500000)⟩⟩,
   .regular ⟨.polynomial 64,[40, 263, 16, 47, 38],⟨areaIndex (0,5,8),true,(82143/500000)⟩⟩, .regular ⟨.polynomial 21,[50, 296, 46, 306, 286, 19, 255],⟨areaIndex (1,5,7),true,(40597/200000)⟩⟩,
   .regular ⟨.polynomial 65,[47, 7, 262, 21, 10, 297, 255],⟨areaIndex (4,7,9),true,(28381/125000)⟩⟩, .regular ⟨.polynomial 75,[298, 15, 24, 307, 8, 288, 247],⟨areaIndex (0,7,9),true,(142543/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[277, 62, 274, 53, 51, 289, 251],⟨areaIndex (5,7,8),true,(927/8000)⟩⟩, .regular ⟨.polynomial 76,[310, 50, 23, 290, 308, 34, 248],⟨areaIndex (0,4,7),true,(3637/25000)⟩⟩,
   .regular ⟨.polynomial 30,[311, 269, 293, 299, 309, 8, 259],⟨areaIndex (1,4,8),true,(58761/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 267, 274, 280, 283, 52, 189],⟨areaIndex (3,5,7),true,(171763/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[275, 55, 14, 273, 284, 271, 180],⟨areaIndex (5,8,9),true,(171251/1000000)⟩⟩, .regular ⟨.polynomial 67,[314, 269, 304, 20, 34, 12, 258],⟨areaIndex (1,3,7),true,(131427/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(131427/1000000)⟩, ⟨areaIndex (5,8,9),true,(171251/1000000)⟩, ⟨areaIndex (3,5,7),true,(171763/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(58761/500000)⟩, ⟨areaIndex (0,4,7),true,(3637/25000)⟩, ⟨areaIndex (5,7,8),true,(927/8000)⟩,
   ⟨areaIndex (0,7,9),true,(142543/1000000)⟩, ⟨areaIndex (4,7,9),true,(28381/125000)⟩, ⟨areaIndex (1,5,7),true,(40597/200000)⟩,
   ⟨areaIndex (0,5,8),true,(82143/500000)⟩, ⟨areaIndex (2,3,4),true,(85341/500000)⟩, ⟨areaIndex (4,8,9),true,(31201/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[305, 4, 39],⟨areaIndex (0,3,4),true,(6633/15625)⟩⟩, .regular ⟨.polynomial 35,[306, 38, 3],⟨areaIndex (0,3,5),true,(28643/62500)⟩⟩,
   .regular ⟨.polynomial 37,[305, 11, 275],⟨areaIndex (0,4,5),true,(175143/500000)⟩⟩, .regular ⟨.polynomial 68,[7, 9, 10],⟨areaIndex (0,4,9),true,(515071/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 296, 277],⟨areaIndex (1,4,5),true,(46677/100000)⟩⟩, .regular ⟨.polynomial 41,[13, 52, 275],⟨areaIndex (1,5,9),true,(58913/125000)⟩⟩,
   .regular ⟨.polynomial 42,[289, 286, 11],⟨areaIndex (2,5,8),true,(483/1600)⟩⟩, .regular ⟨.polynomial 44,[19, 282, 280],⟨areaIndex (3,4,5),true,(154839/500000)⟩⟩,
   .regular ⟨.polynomial 45,[281, 279, 13],⟨areaIndex (4,5,7),true,(483/1600)⟩⟩, .regular ⟨.polynomial 70,[282, 20, 10],⟨areaIndex (4,5,9),true,(13133/31250)⟩⟩,
   .regular ⟨.polynomial 47,[30],⟨areaIndex (4,5,9),false,(682041/1000000)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [31, 270] ⟨areaIndex (0,2,9),true,(59197/500000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(59197/500000)⟩, ⟨areaIndex (4,5,9),false,(682041/1000000)⟩, ⟨areaIndex (4,5,9),true,(13133/31250)⟩,
   ⟨areaIndex (4,5,7),true,(483/1600)⟩, ⟨areaIndex (3,4,5),true,(154839/500000)⟩, ⟨areaIndex (2,5,8),true,(483/1600)⟩,
   ⟨areaIndex (1,5,9),true,(58913/125000)⟩, ⟨areaIndex (1,4,5),true,(46677/100000)⟩, ⟨areaIndex (0,4,9),true,(515071/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(175143/500000)⟩, ⟨areaIndex (0,3,5),true,(28643/62500)⟩, ⟨areaIndex (0,3,4),true,(6633/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 54,[9],⟨areaIndex (0,2,5),true,(175143/500000)⟩⟩, .regular ⟨.polynomial 55,[5],⟨areaIndex (2,3,5),false,(345161/500000)⟩⟩,
   .regular ⟨.polynomial 56,[24],⟨areaIndex (2,4,5),false,(414659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[278, 17, 52, 320, 325, 29, 9],⟨areaIndex (1,7,9),true,(7177/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[279, 18, 53, 321, 4, 302, 36],⟨areaIndex (2,7,9),true,(16547/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 55, 53, 322, 333, 34, 41],⟨areaIndex (1,2,7),true,(80797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[279, 291, 27, 321, 53, 313, 26],⟨areaIndex (1,7,8),true,(22753/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[280, 292, 28, 322, 6, 4],⟨areaIndex (2,5,8),false,(61131/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[281, 293, 29, 323, 19, 12],⟨areaIndex (3,4,8),true,(31089/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[282, 294, 30, 324, 36, 298, 34],⟨areaIndex (3,8,9),true,(27773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[283, 295, 31, 325, 18, 12],⟨areaIndex (4,8,9),true,(6337/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[282, 293, 29, 60, 22, 15, 300],⟨areaIndex (3,4,7),true,(591/3125)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(591/3125)⟩, ⟨areaIndex (4,8,9),true,(6337/40000)⟩, ⟨areaIndex (3,8,9),true,(27773/200000)⟩,
   ⟨areaIndex (3,4,8),true,(31089/250000)⟩, ⟨areaIndex (2,5,8),false,(61131/125000)⟩, ⟨areaIndex (1,7,8),true,(22753/200000)⟩,
   ⟨areaIndex (1,2,7),true,(80797/500000)⟩, ⟨areaIndex (2,7,9),true,(16547/125000)⟩, ⟨areaIndex (1,7,9),true,(7177/40000)⟩,
   ⟨areaIndex (2,4,5),false,(414659/500000)⟩, ⟨areaIndex (2,3,5),false,(345161/500000)⟩, ⟨areaIndex (0,2,5),true,(175143/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[283, 294, 30, 61, 51, 299, 2],⟨areaIndex (3,7,8),true,(149173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[279, 1, 320, 25, 338, 23, 22],⟨areaIndex (0,5,7),true,(39429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[280, 2, 321, 26, 60, 53, 329],⟨areaIndex (0,7,8),true,(146659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 310, 59, 343, 341, 340],⟨areaIndex (0,1,7),true,(105697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 301, 21, 251, 344, 342, 341],⟨areaIndex (0,1,8),true,(26843/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 302, 22, 252, 16, 26],⟨areaIndex (0,5,8),true,(83393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 35, 310, 313, 315, 253],⟨areaIndex (2,4,7),true,(174119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 36, 311, 314, 317, 44, 9],⟨areaIndex (3,7,9),true,(64079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 33, 9, 305, 296, 295, 47],⟨areaIndex (0,3,8),false,(549283/1000000)⟩⟩, .regular ⟨.polynomial 0,[338, 37, 9],⟨areaIndex (0,3,4),true,(1069/2500)⟩⟩,
   .regular ⟨.polynomial 1,[339, 8, 36],⟨areaIndex (0,3,5),true,(115477/250000)⟩⟩, .regular ⟨.polynomial 57,[340, 8, 10],⟨areaIndex (0,3,8),true,(12151/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(12151/31250)⟩, ⟨areaIndex (0,3,5),true,(115477/250000)⟩, ⟨areaIndex (0,3,4),true,(1069/2500)⟩,
   ⟨areaIndex (0,3,8),false,(549283/1000000)⟩, ⟨areaIndex (3,7,9),true,(64079/500000)⟩, ⟨areaIndex (2,4,7),true,(174119/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(83393/500000)⟩, ⟨areaIndex (0,1,8),true,(26843/200000)⟩, ⟨areaIndex (0,1,7),true,(105697/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(146659/1000000)⟩, ⟨areaIndex (0,5,7),true,(39429/200000)⟩, ⟨areaIndex (3,7,8),true,(149173/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 2,[339, 6, 309],⟨areaIndex (0,4,5),true,(176393/500000)⟩⟩, .regular ⟨.polynomial 58,[19, 332, 6],⟨areaIndex (1,2,4),true,(428713/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 19, 318],⟨areaIndex (1,2,8),true,(368359/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 334, 15],⟨areaIndex (1,3,4),true,(413547/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[335, 24, 47],⟨areaIndex (1,4,9),true,(499473/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 25, 311],⟨areaIndex (1,5,9),true,(47541/100000)⟩⟩,
   .regular ⟨.polynomial 60,[325, 25, 312],⟨areaIndex (2,5,9),true,(39797/125000)⟩⟩, .regular ⟨.polynomial 61,[22, 318, 316],⟨areaIndex (3,4,5),true,(77589/250000)⟩⟩,
   .regular ⟨.polynomial 73,[317, 21, 45],⟨areaIndex (4,5,9),true,(105669/250000)⟩⟩, .regular ⟨.polynomial 62,[7, 331, 343, 55, 237],⟨areaIndex (1,2,3),true,(182169/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 3, 332, 331, 32],⟨areaIndex (2,4,9),true,(172213/1000000)⟩⟩, .regular ⟨.polynomial 10,[356, 324, 13, 333, 229],⟨areaIndex (0,3,9),true,(56627/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(56627/250000)⟩, ⟨areaIndex (2,4,9),true,(172213/1000000)⟩, ⟨areaIndex (1,2,3),true,(182169/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(105669/250000)⟩, ⟨areaIndex (3,4,5),true,(77589/250000)⟩, ⟨areaIndex (2,5,9),true,(39797/125000)⟩,
   ⟨areaIndex (1,5,9),true,(47541/100000)⟩, ⟨areaIndex (1,4,9),true,(499473/1000000)⟩, ⟨areaIndex (1,3,4),true,(413547/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(368359/1000000)⟩, ⟨areaIndex (1,2,4),true,(428713/1000000)⟩, ⟨areaIndex (0,4,5),true,(176393/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[2, 325, 8, 334, 230],⟨areaIndex (1,3,9),true,(3621/20000)⟩⟩, .regular ⟨.polynomial 12,[337, 326, 335, 5, 231],⟨areaIndex (3,5,9),true,(232637/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 323, 353, 6, 311],⟨areaIndex (3,4,8),true,(62497/500000)⟩⟩, .regular ⟨.polynomial 17,[354, 6, 47, 324, 312],⟨areaIndex (4,8,9),true,(31767/200000)⟩⟩,
   .regular ⟨.polynomial 63,[337, 329, 5, 8, 41],⟨areaIndex (2,3,4),true,(86497/500000)⟩⟩, .regular ⟨.polynomial 64,[40, 326, 16, 46, 38],⟨areaIndex (0,5,8),true,(10481/62500)⟩⟩,
   .regular ⟨.polynomial 21,[49, 359, 45, 369, 349, 19, 318],⟨areaIndex (1,5,7),true,(25489/125000)⟩⟩, .regular ⟨.polynomial 65,[46, 7, 325, 21, 10, 360, 318],⟨areaIndex (4,7,9),true,(229649/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[361, 15, 24, 370, 8, 351, 310],⟨areaIndex (0,7,9),true,(144337/1000000)⟩⟩, .regular ⟨.polynomial 27,[340, 60, 337, 52, 50, 352, 314],⟨areaIndex (5,7,8),true,(116027/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[373, 49, 23, 353, 371, 34, 311],⟨areaIndex (0,4,7),true,(2291/15625)⟩⟩, .regular ⟨.polynomial 30,[374, 332, 356, 362, 372, 8, 322],⟨areaIndex (1,4,8),true,(117713/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(117713/1000000)⟩, ⟨areaIndex (0,4,7),true,(2291/15625)⟩, ⟨areaIndex (5,7,8),true,(116027/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(144337/1000000)⟩, ⟨areaIndex (4,7,9),true,(229649/1000000)⟩, ⟨areaIndex (1,5,7),true,(25489/125000)⟩,
   ⟨areaIndex (0,5,8),true,(10481/62500)⟩, ⟨areaIndex (2,3,4),true,(86497/500000)⟩, ⟨areaIndex (4,8,9),true,(31767/200000)⟩,
   ⟨areaIndex (3,4,8),true,(62497/500000)⟩, ⟨areaIndex (3,5,9),true,(232637/1000000)⟩, ⟨areaIndex (1,3,9),true,(3621/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[7, 330, 337, 343, 346, 51, 252],⟨areaIndex (3,5,7),true,(172587/1000000)⟩⟩, .regular ⟨.polynomial 66,[338, 54, 14, 336, 347, 334, 243],⟨areaIndex (5,8,9),true,(3447/20000)⟩⟩,
   .regular ⟨.polynomial 67,[377, 332, 367, 20, 34, 12, 321],⟨areaIndex (1,3,7),true,(16559/125000)⟩⟩, .regular ⟨.polynomial 34,[368, 4, 39],⟨areaIndex (0,3,4),true,(53593/125000)⟩⟩,
   .regular ⟨.polynomial 35,[369, 38, 3],⟨areaIndex (0,3,5),true,(115683/250000)⟩⟩, .regular ⟨.polynomial 37,[368, 11, 338],⟨areaIndex (0,4,5),true,(11053/31250)⟩⟩,
   .regular ⟨.polynomial 68,[7, 9, 10],⟨areaIndex (0,4,9),true,(52061/100000)⟩⟩, .regular ⟨.polynomial 40,[7, 359, 340],⟨areaIndex (1,4,5),true,(466961/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 52, 338],⟨areaIndex (1,5,9),true,(476337/1000000)⟩⟩, .regular ⟨.polynomial 42,[352, 349, 11],⟨areaIndex (2,5,8),true,(302027/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 345, 343],⟨areaIndex (3,4,5),true,(155497/500000)⟩⟩, .regular ⟨.polynomial 45,[344, 342, 13],⟨areaIndex (4,5,7),true,(302027/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(302027/1000000)⟩, ⟨areaIndex (3,4,5),true,(155497/500000)⟩, ⟨areaIndex (2,5,8),true,(302027/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(476337/1000000)⟩, ⟨areaIndex (1,4,5),true,(466961/1000000)⟩, ⟨areaIndex (0,4,9),true,(52061/100000)⟩,
   ⟨areaIndex (0,4,5),true,(11053/31250)⟩, ⟨areaIndex (0,3,5),true,(115683/250000)⟩, ⟨areaIndex (0,3,4),true,(53593/125000)⟩,
   ⟨areaIndex (1,3,7),true,(16559/125000)⟩, ⟨areaIndex (5,8,9),true,(3447/20000)⟩, ⟨areaIndex (3,5,7),true,(172587/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[345, 20, 10],⟨areaIndex (4,5,9),true,(84837/200000)⟩⟩, .regular ⟨.polynomial 47,[30],⟨areaIndex (4,5,9),false,(85203/125000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [31, 333] ⟨areaIndex (0,2,9),true,(118549/1000000)⟩, .regular ⟨.polynomial 54,[9],⟨areaIndex (0,2,5),true,(11053/31250)⟩⟩,
   .regular ⟨.polynomial 55,[5],⟨areaIndex (2,3,5),false,(344503/500000)⟩⟩, .regular ⟨.polynomial 56,[24],⟨areaIndex (2,4,5),false,(413503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[341, 17, 52, 383, 388, 29, 9],⟨areaIndex (1,7,9),true,(90697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[342, 18, 53, 384, 4, 365, 36],⟨areaIndex (2,7,9),true,(132511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 55, 53, 385, 396, 34, 41],⟨areaIndex (1,2,7),true,(163429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[342, 354, 27, 384, 53, 376, 26],⟨areaIndex (1,7,8),true,(7121/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[343, 355, 28, 385, 6, 4],⟨areaIndex (2,5,8),false,(243471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[344, 356, 29, 386, 19, 12],⟨areaIndex (3,4,8),true,(7831/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(7831/62500)⟩, ⟨areaIndex (2,5,8),false,(243471/500000)⟩, ⟨areaIndex (1,7,8),true,(7121/62500)⟩,
   ⟨areaIndex (1,2,7),true,(163429/1000000)⟩, ⟨areaIndex (2,7,9),true,(132511/1000000)⟩, ⟨areaIndex (1,7,9),true,(90697/500000)⟩,
   ⟨areaIndex (2,4,5),false,(413503/500000)⟩, ⟨areaIndex (2,3,5),false,(344503/500000)⟩, ⟨areaIndex (0,2,5),true,(11053/31250)⟩,
   ⟨areaIndex (0,2,9),true,(118549/1000000)⟩, ⟨areaIndex (4,5,9),false,(85203/125000)⟩, ⟨areaIndex (4,5,9),true,(84837/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[345, 357, 30, 387, 36, 361, 34],⟨areaIndex (3,8,9),true,(27853/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[346, 358, 31, 388, 18, 12],⟨areaIndex (4,8,9),true,(40007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[345, 356, 29, 60, 22, 15, 363],⟨areaIndex (3,4,7),true,(95317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[346, 357, 30, 61, 51, 362, 2],⟨areaIndex (3,7,8),true,(75027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[342, 1, 383, 25, 401, 23, 22],⟨areaIndex (0,5,7),true,(198887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[343, 2, 384, 26, 60, 53, 392],⟨areaIndex (0,7,8),true,(147341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 373, 59, 406, 404, 403],⟨areaIndex (0,1,7),true,(26433/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 364, 21, 314, 407, 405, 404],⟨areaIndex (0,1,8),true,(134351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 365, 22, 315, 16, 26],⟨areaIndex (0,5,8),true,(84473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 35, 373, 376, 378, 316],⟨areaIndex (2,4,7),true,(21859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 36, 374, 377, 380, 44, 9],⟨areaIndex (3,7,9),true,(25701/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 33, 9, 368, 359, 358, 47],⟨areaIndex (0,3,8),false,(548869/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(548869/1000000)⟩, ⟨areaIndex (3,7,9),true,(25701/200000)⟩, ⟨areaIndex (2,4,7),true,(21859/125000)⟩,
   ⟨areaIndex (0,5,8),true,(84473/500000)⟩, ⟨areaIndex (0,1,8),true,(134351/1000000)⟩, ⟨areaIndex (0,1,7),true,(26433/250000)⟩,
   ⟨areaIndex (0,7,8),true,(147341/1000000)⟩, ⟨areaIndex (0,5,7),true,(198887/1000000)⟩, ⟨areaIndex (3,7,8),true,(75027/500000)⟩,
   ⟨areaIndex (3,4,7),true,(95317/500000)⟩, ⟨areaIndex (4,8,9),true,(40007/250000)⟩, ⟨areaIndex (3,8,9),true,(27853/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 0,[401, 37, 9],⟨areaIndex (0,3,4),true,(215129/500000)⟩⟩, .regular ⟨.polynomial 1,[402, 8, 36],⟨areaIndex (0,3,5),true,(232237/500000)⟩⟩,
   .regular ⟨.polynomial 57,[403, 8, 10],⟨areaIndex (0,3,8),true,(78079/200000)⟩⟩, .regular ⟨.polynomial 2,[402, 6, 372],⟨areaIndex (0,4,5),true,(177473/500000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 395, 6],⟨areaIndex (1,2,4),true,(431301/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 19, 381],⟨areaIndex (1,2,8),true,(74073/200000)⟩⟩,
   .regular ⟨.polynomial 3,[39, 397, 15],⟨areaIndex (1,3,4),true,(208053/500000)⟩⟩, .regular ⟨.polynomial 72,[398, 24, 47],⟨areaIndex (1,4,9),true,(504043/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[49, 25, 374],⟨areaIndex (1,5,9),true,(239153/500000)⟩⟩, .regular ⟨.polynomial 60,[388, 25, 375],⟨areaIndex (2,5,9),true,(318511/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 381, 379],⟨areaIndex (3,4,5),true,(4864/15625)⟩⟩, .regular ⟨.polynomial 73,[380, 21, 45],⟨areaIndex (4,5,9),true,(212689/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(212689/500000)⟩, ⟨areaIndex (3,4,5),true,(4864/15625)⟩, ⟨areaIndex (2,5,9),true,(318511/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(239153/500000)⟩, ⟨areaIndex (1,4,9),true,(504043/1000000)⟩, ⟨areaIndex (1,3,4),true,(208053/500000)⟩,
   ⟨areaIndex (1,2,8),true,(74073/200000)⟩, ⟨areaIndex (1,2,4),true,(431301/1000000)⟩, ⟨areaIndex (0,4,5),true,(177473/500000)⟩,
   ⟨areaIndex (0,3,8),true,(78079/200000)⟩, ⟨areaIndex (0,3,5),true,(232237/500000)⟩, ⟨areaIndex (0,3,4),true,(215129/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 62,[7, 394, 406, 55, 300],⟨areaIndex (1,2,3),true,(91829/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 3, 395, 394, 32],⟨areaIndex (2,4,9),true,(34729/200000)⟩⟩,
   .regular ⟨.polynomial 10,[419, 387, 13, 396, 292],⟨areaIndex (0,3,9),true,(56829/250000)⟩⟩, .regular ⟨.polynomial 11,[2, 388, 8, 397, 293],⟨areaIndex (1,3,9),true,(182281/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[400, 389, 398, 5, 294],⟨areaIndex (3,5,9),true,(232923/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 386, 416, 6, 374],⟨areaIndex (3,4,8),true,(31401/250000)⟩⟩,
   .regular ⟨.polynomial 17,[417, 6, 47, 387, 375],⟨areaIndex (4,8,9),true,(16023/100000)⟩⟩, .regular ⟨.polynomial 63,[400, 392, 5, 8, 41],⟨areaIndex (2,3,4),true,(173991/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[40, 389, 16, 46, 38],⟨areaIndex (0,5,8),true,(84701/500000)⟩⟩, .regular ⟨.polynomial 21,[49, 422, 45, 432, 412, 19, 381],⟨areaIndex (1,5,7),true,(204327/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[46, 7, 388, 21, 10, 423, 381],⟨areaIndex (4,7,9),true,(230859/1000000)⟩⟩, .regular ⟨.polynomial 75,[424, 15, 24, 433, 8, 414, 373],⟨areaIndex (0,7,9),true,(29043/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(29043/200000)⟩, ⟨areaIndex (4,7,9),true,(230859/1000000)⟩, ⟨areaIndex (1,5,7),true,(204327/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(84701/500000)⟩, ⟨areaIndex (2,3,4),true,(173991/1000000)⟩, ⟨areaIndex (4,8,9),true,(16023/100000)⟩,
   ⟨areaIndex (3,4,8),true,(31401/250000)⟩, ⟨areaIndex (3,5,9),true,(232923/1000000)⟩, ⟨areaIndex (1,3,9),true,(182281/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(56829/250000)⟩, ⟨areaIndex (2,4,9),true,(34729/200000)⟩, ⟨areaIndex (1,2,3),true,(91829/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 27,[403, 60, 400, 52, 50, 415, 377],⟨areaIndex (5,7,8),true,(116097/1000000)⟩⟩, .regular ⟨.polynomial 76,[436, 49, 23, 416, 434, 34, 374],⟨areaIndex (0,4,7),true,(2943/20000)⟩⟩,
   .regular ⟨.polynomial 30,[437, 395, 419, 425, 435, 8, 385],⟨areaIndex (1,4,8),true,(117801/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 393, 400, 406, 409, 51, 315],⟨areaIndex (3,5,7),true,(21617/125000)⟩⟩,
   .regular ⟨.polynomial 66,[401, 54, 14, 399, 410, 397, 306],⟨areaIndex (5,8,9),true,(172831/1000000)⟩⟩, .regular ⟨.polynomial 67,[440, 395, 430, 20, 34, 12, 384],⟨areaIndex (1,3,7),true,(16619/125000)⟩⟩,
   .regular ⟨.polynomial 34,[431, 4, 39],⟨areaIndex (0,3,4),true,(6731/15625)⟩⟩, .regular ⟨.polynomial 35,[432, 38, 3],⟨areaIndex (0,3,5),true,(464823/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[431, 11, 401],⟨areaIndex (0,4,5),true,(177701/500000)⟩⟩, .regular ⟨.polynomial 68,[7, 9, 10],⟨areaIndex (0,4,9),true,(65403/125000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 422, 403],⟨areaIndex (1,4,5),true,(467049/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 52, 401],⟨areaIndex (1,5,9),true,(478721/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(478721/1000000)⟩, ⟨areaIndex (1,4,5),true,(467049/1000000)⟩, ⟨areaIndex (0,4,9),true,(65403/125000)⟩,
   ⟨areaIndex (0,4,5),true,(177701/500000)⟩, ⟨areaIndex (0,3,5),true,(464823/1000000)⟩, ⟨areaIndex (0,3,4),true,(6731/15625)⟩,
   ⟨areaIndex (1,3,7),true,(16619/125000)⟩, ⟨areaIndex (5,8,9),true,(172831/1000000)⟩, ⟨areaIndex (3,5,7),true,(21617/125000)⟩,
   ⟨areaIndex (1,4,8),true,(117801/1000000)⟩, ⟨areaIndex (0,4,7),true,(2943/20000)⟩, ⟨areaIndex (5,7,8),true,(116097/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[415, 412, 11],⟨areaIndex (2,5,8),true,(302097/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 408, 406],⟨areaIndex (3,4,5),true,(77901/250000)⟩⟩,
   .regular ⟨.polynomial 45,[407, 405, 13],⟨areaIndex (4,5,7),true,(302097/1000000)⟩⟩, .regular ⟨.polynomial 70,[408, 20, 10],⟨areaIndex (4,5,9),true,(426061/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[30],⟨areaIndex (4,5,9),false,(681489/1000000)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [31, 396] ⟨areaIndex (0,2,9),true,(593/5000)⟩,
   .regular ⟨.polynomial 54,[9],⟨areaIndex (0,2,5),true,(177701/500000)⟩⟩, .regular ⟨.polynomial 55,[5],⟨areaIndex (2,3,5),false,(172099/250000)⟩⟩,
   .regular ⟨.polynomial 56,[24],⟨areaIndex (2,4,5),false,(826009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[404, 17, 52, 446, 451, 29, 9],⟨areaIndex (1,7,9),true,(18233/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[405, 18, 53, 447, 4, 428, 36],⟨areaIndex (2,7,9),true,(66279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 55, 53, 448, 459, 34, 41],⟨areaIndex (1,2,7),true,(164333/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(164333/1000000)⟩, ⟨areaIndex (2,7,9),true,(66279/500000)⟩, ⟨areaIndex (1,7,9),true,(18233/100000)⟩,
   ⟨areaIndex (2,4,5),false,(826009/1000000)⟩, ⟨areaIndex (2,3,5),false,(172099/250000)⟩, ⟨areaIndex (0,2,5),true,(177701/500000)⟩,
   ⟨areaIndex (0,2,9),true,(593/5000)⟩, ⟨areaIndex (4,5,9),false,(681489/1000000)⟩, ⟨areaIndex (4,5,9),true,(426061/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(302097/1000000)⟩, ⟨areaIndex (3,4,5),true,(77901/250000)⟩, ⟨areaIndex (2,5,8),true,(302097/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[405, 417, 27, 447, 53, 439, 26],⟨areaIndex (1,7,8),true,(114013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[406, 418, 28, 448, 6, 4],⟨areaIndex (2,5,8),false,(242997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[407, 419, 29, 449, 19, 12],⟨areaIndex (3,4,8),true,(25149/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[408, 420, 30, 450, 36, 424, 34],⟨areaIndex (3,8,9),true,(2789/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[409, 421, 31, 451, 18, 12],⟨areaIndex (4,8,9),true,(160789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[408, 419, 29, 60, 22, 15, 426],⟨areaIndex (3,4,7),true,(38273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[409, 420, 30, 61, 51, 425, 2],⟨areaIndex (3,7,8),true,(150463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[405, 1, 446, 25, 464, 23, 22],⟨areaIndex (0,5,7),true,(199727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[406, 2, 447, 26, 60, 53, 455],⟨areaIndex (0,7,8),true,(2953/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 436, 59, 469, 467, 466],⟨areaIndex (0,1,7),true,(26437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 427, 21, 377, 470, 468, 467],⟨areaIndex (0,1,8),true,(13441/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 428, 22, 378, 16, 26],⟨areaIndex (0,5,8),true,(42499/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(42499/250000)⟩, ⟨areaIndex (0,1,8),true,(13441/100000)⟩, ⟨areaIndex (0,1,7),true,(26437/250000)⟩,
   ⟨areaIndex (0,7,8),true,(2953/20000)⟩, ⟨areaIndex (0,5,7),true,(199727/1000000)⟩, ⟨areaIndex (3,7,8),true,(150463/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(38273/200000)⟩, ⟨areaIndex (4,8,9),true,(160789/1000000)⟩, ⟨areaIndex (3,8,9),true,(2789/20000)⟩,
   ⟨areaIndex (3,4,8),true,(25149/200000)⟩, ⟨areaIndex (2,5,8),false,(242997/500000)⟩, ⟨areaIndex (1,7,8),true,(114013/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 35, 436, 439, 441, 379],⟨areaIndex (2,4,7),true,(175213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 36, 437, 440, 443, 44, 9],⟨areaIndex (3,7,9),true,(16083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 33, 9, 431, 422, 421, 47],⟨areaIndex (0,3,8),false,(548687/1000000)⟩⟩, .regular ⟨.polynomial 0,[464, 37, 9],⟨areaIndex (0,3,4),true,(86303/200000)⟩⟩,
   .regular ⟨.polynomial 1,[465, 8, 36],⟨areaIndex (0,3,5),true,(465663/1000000)⟩⟩, .regular ⟨.polynomial 57,[466, 8, 10],⟨areaIndex (0,3,8),true,(391113/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[465, 6, 435],⟨areaIndex (0,4,5),true,(88999/250000)⟩⟩, .regular ⟨.polynomial 58,[19, 458, 6],⟨areaIndex (1,2,4),true,(216273/500000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 19, 444],⟨areaIndex (1,2,8),true,(185673/500000)⟩⟩, .regular ⟨.polynomial 3,[39, 460, 15],⟨areaIndex (1,3,4),true,(417317/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[461, 24, 47],⟨areaIndex (1,4,9),true,(506189/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 25, 437],⟨areaIndex (1,5,9),true,(479657/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(479657/1000000)⟩, ⟨areaIndex (1,4,9),true,(506189/1000000)⟩, ⟨areaIndex (1,3,4),true,(417317/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(185673/500000)⟩, ⟨areaIndex (1,2,4),true,(216273/500000)⟩, ⟨areaIndex (0,4,5),true,(88999/250000)⟩,
   ⟨areaIndex (0,3,8),true,(391113/1000000)⟩, ⟨areaIndex (0,3,5),true,(465663/1000000)⟩, ⟨areaIndex (0,3,4),true,(86303/200000)⟩,
   ⟨areaIndex (0,3,8),false,(548687/1000000)⟩, ⟨areaIndex (3,7,9),true,(16083/125000)⟩, ⟨areaIndex (2,4,7),true,(175213/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 60,[451, 25, 438],⟨areaIndex (2,5,9),true,(159279/500000)⟩⟩, .regular ⟨.polynomial 61,[22, 444, 442],⟨areaIndex (3,4,5),true,(62349/200000)⟩⟩,
   .regular ⟨.polynomial 73,[443, 21, 45],⟨areaIndex (4,5,9),true,(21331/50000)⟩⟩, .regular ⟨.polynomial 62,[7, 457, 469, 55, 363],⟨areaIndex (1,2,3),true,(184339/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 3, 458, 457, 32],⟨areaIndex (2,4,9),true,(2723/15625)⟩⟩, .regular ⟨.polynomial 10,[482, 450, 13, 459, 355],⟨areaIndex (0,3,9),true,(113849/500000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 451, 8, 460, 356],⟨areaIndex (1,3,9),true,(22857/125000)⟩⟩, .regular ⟨.polynomial 12,[463, 452, 461, 5, 357],⟨areaIndex (3,5,9),true,(233059/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 449, 479, 6, 437],⟨areaIndex (3,4,8),true,(31473/250000)⟩⟩, .regular ⟨.polynomial 17,[480, 6, 47, 450, 438],⟨areaIndex (4,8,9),true,(40221/250000)⟩⟩,
   .regular ⟨.polynomial 63,[463, 455, 5, 8, 41],⟨areaIndex (2,3,4),true,(174427/1000000)⟩⟩, .regular ⟨.polynomial 64,[40, 452, 16, 46, 38],⟨areaIndex (0,5,8),true,(170213/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(170213/1000000)⟩, ⟨areaIndex (2,3,4),true,(174427/1000000)⟩, ⟨areaIndex (4,8,9),true,(40221/250000)⟩,
   ⟨areaIndex (3,4,8),true,(31473/250000)⟩, ⟨areaIndex (3,5,9),true,(233059/1000000)⟩, ⟨areaIndex (1,3,9),true,(22857/125000)⟩,
   ⟨areaIndex (0,3,9),true,(113849/500000)⟩, ⟨areaIndex (2,4,9),true,(2723/15625)⟩, ⟨areaIndex (1,2,3),true,(184339/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(21331/50000)⟩, ⟨areaIndex (3,4,5),true,(62349/200000)⟩, ⟨areaIndex (2,5,9),true,(159279/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 21,[49, 485, 45, 495, 475, 19, 444],⟨areaIndex (1,5,7),true,(204519/1000000)⟩⟩, .regular ⟨.polynomial 65,[46, 7, 451, 21, 10, 486, 444],⟨areaIndex (4,7,9),true,(115713/500000)⟩⟩,
   .regular ⟨.polynomial 75,[487, 15, 24, 496, 8, 477, 436],⟨areaIndex (0,7,9),true,(145627/1000000)⟩⟩, .regular ⟨.polynomial 27,[466, 60, 463, 52, 50, 478, 440],⟨areaIndex (5,7,8),true,(116129/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[499, 49, 23, 479, 497, 34, 437],⟨areaIndex (0,4,7),true,(36849/250000)⟩⟩, .regular ⟨.polynomial 30,[500, 458, 482, 488, 498, 8, 448],⟨areaIndex (1,4,8),true,(117843/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 456, 463, 469, 472, 51, 378],⟨areaIndex (3,5,7),true,(17309/100000)⟩⟩, .regular ⟨.polynomial 66,[464, 54, 14, 462, 473, 460, 369],⟨areaIndex (5,8,9),true,(173043/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[503, 458, 493, 20, 34, 12, 447],⟨areaIndex (1,3,7),true,(5327/40000)⟩⟩, .regular ⟨.polynomial 34,[494, 4, 39],⟨areaIndex (0,3,4),true,(431761/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[495, 38, 3],⟨areaIndex (0,3,5),true,(465817/1000000)⟩⟩, .regular ⟨.polynomial 37,[494, 11, 464],⟨areaIndex (0,4,5),true,(356213/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(356213/1000000)⟩, ⟨areaIndex (0,3,5),true,(465817/1000000)⟩, ⟨areaIndex (0,3,4),true,(431761/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(5327/40000)⟩, ⟨areaIndex (5,8,9),true,(173043/1000000)⟩, ⟨areaIndex (3,5,7),true,(17309/100000)⟩,
   ⟨areaIndex (1,4,8),true,(117843/1000000)⟩, ⟨areaIndex (0,4,7),true,(36849/250000)⟩, ⟨areaIndex (5,7,8),true,(116129/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(145627/1000000)⟩, ⟨areaIndex (4,7,9),true,(115713/500000)⟩, ⟨areaIndex (1,5,7),true,(204519/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 68,[7, 9, 10],⟨areaIndex (0,4,9),true,(524449/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 485, 466],⟨areaIndex (1,4,5),true,(467091/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 52, 464],⟨areaIndex (1,5,9),true,(479849/1000000)⟩⟩, .regular ⟨.polynomial 42,[478, 475, 11],⟨areaIndex (2,5,8),true,(302129/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 471, 469],⟨areaIndex (3,4,5),true,(77973/250000)⟩⟩, .regular ⟨.polynomial 45,[470, 468, 13],⟨areaIndex (4,5,7),true,(302129/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[471, 20, 10],⟨areaIndex (4,5,9),true,(426927/1000000)⟩⟩, .regular ⟨.polynomial 47,[30],⟨areaIndex (4,5,9),false,(340721/500000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [31, 459] ⟨areaIndex (0,2,9),true,(118617/1000000)⟩, .regular ⟨.polynomial 54,[9],⟨areaIndex (0,2,5),true,(356213/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5],⟨areaIndex (2,3,5),false,(172027/250000)⟩⟩, .regular ⟨.polynomial 56,[24],⟨areaIndex (2,4,5),false,(825573/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(825573/1000000)⟩, ⟨areaIndex (2,3,5),false,(172027/250000)⟩, ⟨areaIndex (0,2,5),true,(356213/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(118617/1000000)⟩, ⟨areaIndex (4,5,9),false,(340721/500000)⟩, ⟨areaIndex (4,5,9),true,(426927/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(302129/1000000)⟩, ⟨areaIndex (3,4,5),true,(77973/250000)⟩, ⟨areaIndex (2,5,8),true,(302129/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(479849/1000000)⟩, ⟨areaIndex (1,4,5),true,(467091/1000000)⟩, ⟨areaIndex (0,4,9),true,(524449/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[467, 17, 52, 509, 514, 29, 9],⟨areaIndex (1,7,9),true,(22847/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[468, 18, 53, 510, 4, 491, 36],⟨areaIndex (2,7,9),true,(4143/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 55, 53, 511, 522, 34, 41],⟨areaIndex (1,2,7),true,(164757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[468, 480, 27, 510, 53, 502, 26],⟨areaIndex (1,7,8),true,(1782/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[469, 481, 28, 511, 6, 4],⟨areaIndex (2,5,8),false,(7587/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[470, 482, 29, 512, 19, 12],⟨areaIndex (3,4,8),true,(125959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[471, 483, 30, 513, 36, 487, 34],⟨areaIndex (3,8,9),true,(69769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[472, 484, 31, 514, 18, 12],⟨areaIndex (4,8,9),true,(161143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[471, 482, 29, 60, 22, 15, 489],⟨areaIndex (3,4,7),true,(5991/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[472, 483, 30, 61, 51, 488, 2],⟨areaIndex (3,7,8),true,(30131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[468, 1, 509, 25, 527, 23, 22],⟨areaIndex (0,5,7),true,(1601/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[469, 2, 510, 26, 60, 53, 518],⟨areaIndex (0,7,8),true,(9237/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(9237/62500)⟩, ⟨areaIndex (0,5,7),true,(1601/8000)⟩, ⟨areaIndex (3,7,8),true,(30131/200000)⟩,
   ⟨areaIndex (3,4,7),true,(5991/31250)⟩, ⟨areaIndex (4,8,9),true,(161143/1000000)⟩, ⟨areaIndex (3,8,9),true,(69769/500000)⟩,
   ⟨areaIndex (3,4,8),true,(125959/1000000)⟩, ⟨areaIndex (2,5,8),false,(7587/15625)⟩, ⟨areaIndex (1,7,8),true,(1782/15625)⟩,
   ⟨areaIndex (1,2,7),true,(164757/1000000)⟩, ⟨areaIndex (2,7,9),true,(4143/31250)⟩, ⟨areaIndex (1,7,9),true,(22847/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 499, 59, 532, 530, 529],⟨areaIndex (0,1,7),true,(52877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 490, 21, 440, 533, 531, 530],⟨areaIndex (0,1,8),true,(134437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 491, 22, 441, 16, 26],⟨areaIndex (0,5,8),true,(170487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 35, 499, 502, 504, 442],⟨areaIndex (2,4,7),true,(175367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 36, 500, 503, 506, 44, 9],⟨areaIndex (3,7,9),true,(64369/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 33, 9, 494, 485, 484, 47],⟨areaIndex (0,3,8),false,(109721/200000)⟩⟩,
   .regular ⟨.polynomial 0,[527, 37, 9],⟨areaIndex (0,3,4),true,(108027/250000)⟩⟩, .regular ⟨.polynomial 1,[528, 8, 36],⟨areaIndex (0,3,5),true,(93243/200000)⟩⟩,
   .regular ⟨.polynomial 57,[529, 8, 10],⟨areaIndex (0,3,8),true,(391447/1000000)⟩⟩, .regular ⟨.polynomial 2,[528, 6, 498],⟨areaIndex (0,4,5),true,(356487/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 521, 6],⟨areaIndex (1,2,4),true,(108281/250000)⟩⟩, .regular ⟨.polynomial 59,[20, 19, 507],⟨areaIndex (1,2,8),true,(74361/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(74361/200000)⟩, ⟨areaIndex (1,2,4),true,(108281/250000)⟩, ⟨areaIndex (0,4,5),true,(356487/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(391447/1000000)⟩, ⟨areaIndex (0,3,5),true,(93243/200000)⟩, ⟨areaIndex (0,3,4),true,(108027/250000)⟩,
   ⟨areaIndex (0,3,8),false,(109721/200000)⟩, ⟨areaIndex (3,7,9),true,(64369/500000)⟩, ⟨areaIndex (2,4,7),true,(175367/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(170487/1000000)⟩, ⟨areaIndex (0,1,8),true,(134437/1000000)⟩, ⟨areaIndex (0,1,7),true,(52877/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 3,[39, 523, 15],⟨areaIndex (1,3,4),true,(417887/1000000)⟩⟩, .regular ⟨.polynomial 72,[524, 24, 47],⟨areaIndex (1,4,9),true,(253601/500000)⟩⟩,
   .regular ⟨.polynomial 5,[49, 25, 500],⟨areaIndex (1,5,9),true,(96059/200000)⟩⟩, .regular ⟨.polynomial 60,[514, 25, 501],⟨areaIndex (2,5,9),true,(19911/62500)⟩⟩,
   .regular ⟨.polynomial 61,[22, 507, 505],⟨areaIndex (3,4,5),true,(311959/1000000)⟩⟩, .regular ⟨.polynomial 73,[506, 21, 45],⟨areaIndex (4,5,9),true,(213593/500000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 520, 532, 55, 426],⟨areaIndex (1,2,3),true,(184647/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 3, 521, 520, 32],⟨areaIndex (2,4,9),true,(174551/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[545, 513, 13, 522, 418],⟨areaIndex (0,3,9),true,(113939/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 514, 8, 523, 419],⟨areaIndex (1,3,9),true,(183123/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[526, 515, 524, 5, 420],⟨areaIndex (3,5,9),true,(373/1600)⟩⟩, .regular ⟨.polynomial 16,[16, 512, 542, 6, 500],⟨areaIndex (3,4,8),true,(126029/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(126029/1000000)⟩, ⟨areaIndex (3,5,9),true,(373/1600)⟩, ⟨areaIndex (1,3,9),true,(183123/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(113939/500000)⟩, ⟨areaIndex (2,4,9),true,(174551/1000000)⟩, ⟨areaIndex (1,2,3),true,(184647/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(213593/500000)⟩, ⟨areaIndex (3,4,5),true,(311959/1000000)⟩, ⟨areaIndex (2,5,9),true,(19911/62500)⟩,
   ⟨areaIndex (1,5,9),true,(96059/200000)⟩, ⟨areaIndex (1,4,9),true,(253601/500000)⟩, ⟨areaIndex (1,3,4),true,(417887/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 17,[543, 6, 47, 513, 501],⟨areaIndex (4,8,9),true,(161187/1000000)⟩⟩, .regular ⟨.polynomial 63,[526, 518, 5, 8, 41],⟨areaIndex (2,3,4),true,(174621/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[40, 515, 16, 46, 38],⟨areaIndex (0,5,8),true,(42647/250000)⟩⟩, .regular ⟨.polynomial 21,[49, 548, 45, 558, 538, 19, 507],⟨areaIndex (1,5,7),true,(3197/15625)⟩⟩,
   .regular ⟨.polynomial 65,[46, 7, 514, 21, 10, 549, 507],⟨areaIndex (4,7,9),true,(231689/1000000)⟩⟩, .regular ⟨.polynomial 75,[550, 15, 24, 559, 8, 540, 499],⟨areaIndex (0,7,9),true,(145821/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[529, 60, 526, 52, 50, 541, 503],⟨areaIndex (5,7,8),true,(7259/62500)⟩⟩, .regular ⟨.polynomial 76,[562, 49, 23, 542, 560, 34, 500],⟨areaIndex (0,4,7),true,(18439/125000)⟩⟩,
   .regular ⟨.polynomial 30,[563, 521, 545, 551, 561, 8, 511],⟨areaIndex (1,4,8),true,(117863/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 519, 526, 532, 535, 51, 441],⟨areaIndex (3,5,7),true,(173159/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[527, 54, 14, 525, 536, 523, 432],⟨areaIndex (5,8,9),true,(86569/500000)⟩⟩, .regular ⟨.polynomial 67,[566, 521, 556, 20, 34, 12, 510],⟨areaIndex (1,3,7),true,(133281/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(133281/1000000)⟩, ⟨areaIndex (5,8,9),true,(86569/500000)⟩, ⟨areaIndex (3,5,7),true,(173159/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(117863/1000000)⟩, ⟨areaIndex (0,4,7),true,(18439/125000)⟩, ⟨areaIndex (5,7,8),true,(7259/62500)⟩,
   ⟨areaIndex (0,7,9),true,(145821/1000000)⟩, ⟨areaIndex (4,7,9),true,(231689/1000000)⟩, ⟨areaIndex (1,5,7),true,(3197/15625)⟩,
   ⟨areaIndex (0,5,8),true,(42647/250000)⟩, ⟨areaIndex (2,3,4),true,(174621/1000000)⟩, ⟨areaIndex (4,8,9),true,(161187/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 34,[557, 4, 39],⟨areaIndex (0,3,4),true,(13507/31250)⟩⟩, .regular ⟨.polynomial 35,[558, 38, 3],⟨areaIndex (0,3,5),true,(116571/250000)⟩⟩,
   .regular ⟨.polynomial 37,[557, 11, 527],⟨areaIndex (0,4,5),true,(89147/250000)⟩⟩, .regular ⟨.polynomial 68,[7, 9, 10],⟨areaIndex (0,4,9),true,(262511/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 548, 529],⟨areaIndex (1,4,5),true,(467111/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 52, 527],⟨areaIndex (1,5,9),true,(7506/15625)⟩⟩,
   .regular ⟨.polynomial 42,[541, 538, 11],⟨areaIndex (2,5,8),true,(4721/15625)⟩⟩, .regular ⟨.polynomial 44,[19, 534, 532],⟨areaIndex (3,4,5),true,(312029/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[533, 531, 13],⟨areaIndex (4,5,7),true,(4721/15625)⟩⟩, .regular ⟨.polynomial 70,[534, 20, 10],⟨areaIndex (4,5,9),true,(17093/40000)⟩⟩,
   .regular ⟨.polynomial 47,[30],⟨areaIndex (4,5,9),false,(42589/62500)⟩⟩, .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [31, 522] ⟨areaIndex (0,2,9),true,(3707/31250)⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(3707/31250)⟩, ⟨areaIndex (4,5,9),false,(42589/62500)⟩, ⟨areaIndex (4,5,9),true,(17093/40000)⟩,
   ⟨areaIndex (4,5,7),true,(4721/15625)⟩, ⟨areaIndex (3,4,5),true,(312029/1000000)⟩, ⟨areaIndex (2,5,8),true,(4721/15625)⟩,
   ⟨areaIndex (1,5,9),true,(7506/15625)⟩, ⟨areaIndex (1,4,5),true,(467111/1000000)⟩, ⟨areaIndex (0,4,9),true,(262511/500000)⟩,
   ⟨areaIndex (0,4,5),true,(89147/250000)⟩, ⟨areaIndex (0,3,5),true,(116571/250000)⟩, ⟨areaIndex (0,3,4),true,(13507/31250)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 54,[9],⟨areaIndex (0,2,5),true,(89147/250000)⟩⟩, .regular ⟨.polynomial 55,[5],⟨areaIndex (2,3,5),false,(687971/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24],⟨areaIndex (2,4,5),false,(825379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[530, 17, 52, 572, 577, 29, 9],⟨areaIndex (1,7,9),true,(36597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[531, 18, 53, 573, 4, 554, 36],⟨areaIndex (2,7,9),true,(132583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[47, 55, 53, 574, 585, 34, 41],⟨areaIndex (1,2,7),true,(20619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[531, 543, 27, 573, 53, 565, 26],⟨areaIndex (1,7,8),true,(7129/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[532, 544, 28, 574, 6, 4],⟨areaIndex (2,5,8),false,(7584/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[533, 545, 29, 575, 19, 12],⟨areaIndex (3,4,8),true,(126061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[534, 546, 30, 576, 36, 550, 34],⟨areaIndex (3,8,9),true,(139579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[535, 547, 31, 577, 18, 12],⟨areaIndex (4,8,9),true,(40327/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[534, 545, 29, 60, 22, 15, 552],⟨areaIndex (3,4,7),true,(191877/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(191877/1000000)⟩, ⟨areaIndex (4,8,9),true,(40327/250000)⟩, ⟨areaIndex (3,8,9),true,(139579/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(126061/1000000)⟩, ⟨areaIndex (2,5,8),false,(7584/15625)⟩, ⟨areaIndex (1,7,8),true,(7129/62500)⟩,
   ⟨areaIndex (1,2,7),true,(20619/125000)⟩, ⟨areaIndex (2,7,9),true,(132583/1000000)⟩, ⟨areaIndex (1,7,9),true,(36597/200000)⟩,
   ⟨areaIndex (2,4,5),false,(825379/1000000)⟩, ⟨areaIndex (2,3,5),false,(687971/1000000)⟩, ⟨areaIndex (0,2,5),true,(89147/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[535, 546, 30, 61, 51, 551, 2],⟨areaIndex (3,7,8),true,(30149/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[531, 1, 572, 25, 590, 23, 22],⟨areaIndex (0,5,7),true,(200311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[532, 2, 573, 26, 60, 53, 581],⟨areaIndex (0,7,8),true,(73929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 18, 562, 59, 595, 593, 592],⟨areaIndex (0,1,7),true,(105757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 553, 21, 503, 596, 594, 593],⟨areaIndex (0,1,8),true,(8403/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 554, 22, 504, 16, 26],⟨areaIndex (0,5,8),true,(170713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 35, 562, 565, 567, 505],⟨areaIndex (2,4,7),true,(175437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 36, 563, 566, 569, 44, 9],⟨areaIndex (3,7,9),true,(128773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[21, 33, 9, 557, 548, 547, 47],⟨areaIndex (0,3,8),false,(548567/1000000)⟩⟩, .regular ⟨.polynomial 0,[590, 37, 9],⟨areaIndex (0,3,4),true,(432389/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[591, 8, 36],⟨areaIndex (0,3,5),true,(46647/100000)⟩⟩, .regular ⟨.polynomial 57,[592, 8, 10],⟨areaIndex (0,3,8),true,(391603/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(391603/1000000)⟩, ⟨areaIndex (0,3,5),true,(46647/100000)⟩, ⟨areaIndex (0,3,4),true,(432389/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(548567/1000000)⟩, ⟨areaIndex (3,7,9),true,(128773/1000000)⟩, ⟨areaIndex (2,4,7),true,(175437/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(170713/1000000)⟩, ⟨areaIndex (0,1,8),true,(8403/62500)⟩, ⟨areaIndex (0,1,7),true,(105757/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(73929/500000)⟩, ⟨areaIndex (0,5,7),true,(200311/1000000)⟩, ⟨areaIndex (3,7,8),true,(30149/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 2,[591, 6, 561],⟨areaIndex (0,4,5),true,(356713/1000000)⟩⟩, .regular ⟨.polynomial 58,[19, 584, 6],⟨areaIndex (1,2,4),true,(433389/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 19, 570],⟨areaIndex (1,2,8),true,(23251/62500)⟩⟩, .regular ⟨.polynomial 3,[39, 586, 15],⟨areaIndex (1,3,4),true,(209079/500000)⟩⟩,
   .regular ⟨.polynomial 72,[587, 24, 47],⟨areaIndex (1,4,9),true,(253837/500000)⟩⟩, .regular ⟨.polynomial 5,[49, 25, 563],⟨areaIndex (1,5,9),true,(480593/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[577, 25, 564],⟨areaIndex (2,5,9),true,(318583/1000000)⟩⟩, .regular ⟨.polynomial 61,[22, 570, 568],⟨areaIndex (3,4,5),true,(312061/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[569, 21, 45],⟨areaIndex (4,5,9),true,(213723/500000)⟩⟩, .regular ⟨.polynomial 62,[7, 583, 595, 55, 489],⟨areaIndex (1,2,3),true,(184787/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 3, 584, 583, 32],⟨areaIndex (2,4,9),true,(174677/1000000)⟩⟩, .regular ⟨.polynomial 10,[608, 576, 13, 585, 481],⟨areaIndex (0,3,9),true,(56991/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(56991/250000)⟩, ⟨areaIndex (2,4,9),true,(174677/1000000)⟩, ⟨areaIndex (1,2,3),true,(184787/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(213723/500000)⟩, ⟨areaIndex (3,4,5),true,(312061/1000000)⟩, ⟨areaIndex (2,5,9),true,(318583/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(480593/1000000)⟩, ⟨areaIndex (1,4,9),true,(253837/500000)⟩, ⟨areaIndex (1,3,4),true,(209079/500000)⟩,
   ⟨areaIndex (1,2,8),true,(23251/62500)⟩, ⟨areaIndex (1,2,4),true,(433389/1000000)⟩, ⟨areaIndex (0,4,5),true,(356713/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 11,[2, 577, 8, 586, 482],⟨areaIndex (1,3,9),true,(183247/1000000)⟩⟩, .regular ⟨.polynomial 12,[589, 578, 587, 5, 483],⟨areaIndex (3,5,9),true,(58289/250000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 575, 605, 6, 563],⟨areaIndex (3,4,8),true,(63047/500000)⟩⟩, .regular ⟨.polynomial 17,[606, 6, 47, 576, 564],⟨areaIndex (4,8,9),true,(10083/62500)⟩⟩,
   .regular ⟨.polynomial 63,[589, 581, 5, 8, 41],⟨areaIndex (2,3,4),true,(17471/100000)⟩⟩, .regular ⟨.polynomial 64,[40, 578, 16, 46, 38],⟨areaIndex (0,5,8),true,(170759/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[49, 611, 45, 621, 601, 19, 570],⟨areaIndex (1,5,7),true,(204649/1000000)⟩⟩, .regular ⟨.polynomial 65,[46, 7, 577, 21, 10, 612, 570],⟨areaIndex (4,7,9),true,(115907/500000)⟩⟩,
   .regular ⟨.polynomial 75,[613, 15, 24, 622, 8, 603, 562],⟨areaIndex (0,7,9),true,(145911/1000000)⟩⟩, .regular ⟨.polynomial 27,[592, 60, 589, 52, 50, 604, 566],⟨areaIndex (5,7,8),true,(14519/125000)⟩⟩,
   .regular ⟨.polynomial 76,[625, 49, 23, 605, 623, 34, 563],⟨areaIndex (0,4,7),true,(73783/500000)⟩⟩, .regular ⟨.polynomial 30,[626, 584, 608, 614, 624, 8, 574],⟨areaIndex (1,4,8),true,(7367/62500)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(7367/62500)⟩, ⟨areaIndex (0,4,7),true,(73783/500000)⟩, ⟨areaIndex (5,7,8),true,(14519/125000)⟩,
   ⟨areaIndex (0,7,9),true,(145911/1000000)⟩, ⟨areaIndex (4,7,9),true,(115907/500000)⟩, ⟨areaIndex (1,5,7),true,(204649/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(170759/1000000)⟩, ⟨areaIndex (2,3,4),true,(17471/100000)⟩, ⟨areaIndex (4,8,9),true,(10083/62500)⟩,
   ⟨areaIndex (3,4,8),true,(63047/500000)⟩, ⟨areaIndex (3,5,9),true,(58289/250000)⟩, ⟨areaIndex (1,3,9),true,(183247/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 31,[7, 582, 589, 595, 598, 51, 504],⟨areaIndex (3,5,7),true,(17319/100000)⟩⟩, .regular ⟨.polynomial 66,[590, 54, 14, 588, 599, 586, 495],⟨areaIndex (5,8,9),true,(8659/50000)⟩⟩,
   .regular ⟨.polynomial 67,[629, 584, 619, 20, 34, 12, 573],⟨areaIndex (1,3,7),true,(13333/100000)⟩⟩, .regular ⟨.polynomial 34,[620, 4, 39],⟨areaIndex (0,3,4),true,(432443/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[621, 38, 3],⟨areaIndex (0,3,5),true,(466501/1000000)⟩⟩, .regular ⟨.polynomial 37,[620, 11, 590],⟨areaIndex (0,4,5),true,(356759/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 9, 10],⟨areaIndex (0,4,9),true,(525291/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 611, 592],⟨areaIndex (1,4,5),true,(5839/12500)⟩⟩,
   .regular ⟨.polynomial 41,[13, 52, 590],⟨areaIndex (1,5,9),true,(240317/500000)⟩⟩, .regular ⟨.polynomial 42,[604, 601, 11],⟨areaIndex (2,5,8),true,(37769/125000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 597, 595],⟨areaIndex (3,4,5),true,(156047/500000)⟩⟩, .regular ⟨.polynomial 45,[596, 594, 13],⟨areaIndex (4,5,7),true,(37769/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(37769/125000)⟩, ⟨areaIndex (3,4,5),true,(156047/500000)⟩, ⟨areaIndex (2,5,8),true,(37769/125000)⟩,
   ⟨areaIndex (1,5,9),true,(240317/500000)⟩, ⟨areaIndex (1,4,5),true,(5839/12500)⟩, ⟨areaIndex (0,4,9),true,(525291/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(356759/1000000)⟩, ⟨areaIndex (0,3,5),true,(466501/1000000)⟩, ⟨areaIndex (0,3,4),true,(432443/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(13333/100000)⟩, ⟨areaIndex (5,8,9),true,(8659/50000)⟩, ⟨areaIndex (3,5,7),true,(17319/100000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 70,[597, 20, 10],⟨areaIndex (4,5,9),true,(106877/250000)⟩⟩, .regular ⟨.polynomial 47,[30],⟨areaIndex (4,5,9),false,(681417/1000000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [31, 585] ⟨areaIndex (0,2,9),true,(118627/1000000)⟩, .regular ⟨.polynomial 54,[9],⟨areaIndex (0,2,5),true,(356759/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5],⟨areaIndex (2,3,5),false,(343953/500000)⟩⟩, .regular ⟨.polynomial 56,[24],⟨areaIndex (2,4,5),false,(82529/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[593, 17, 52, 635, 594, 12],⟨areaIndex (0,4,7),false,(347769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[594, 18, 53, 636, 641, 30, 10],⟨areaIndex (1,7,9),true,(183083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[595, 19, 54, 637, 5, 618, 37],⟨areaIndex (2,7,9),true,(66293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[48, 56, 54, 638, 649, 35, 42],⟨areaIndex (1,2,7),true,(82521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[595, 607, 28, 637, 54, 629, 27],⟨areaIndex (1,7,8),true,(114071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[596, 608, 29, 638, 7, 5],⟨areaIndex (2,5,8),false,(60661/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(60661/125000)⟩, ⟨areaIndex (1,7,8),true,(114071/1000000)⟩, ⟨areaIndex (1,2,7),true,(82521/500000)⟩,
   ⟨areaIndex (2,7,9),true,(66293/500000)⟩, ⟨areaIndex (1,7,9),true,(183083/1000000)⟩, ⟨areaIndex (0,4,7),false,(347769/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(82529/100000)⟩, ⟨areaIndex (2,3,5),false,(343953/500000)⟩, ⟨areaIndex (0,2,5),true,(356759/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(118627/1000000)⟩, ⟨areaIndex (4,5,9),false,(681417/1000000)⟩, ⟨areaIndex (4,5,9),true,(106877/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[597, 609, 30, 639, 20, 13],⟨areaIndex (3,4,8),true,(126109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[598, 610, 31, 640, 37, 614, 35],⟨areaIndex (3,8,9),true,(139599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[599, 611, 32, 641, 19, 13],⟨areaIndex (4,8,9),true,(20173/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[598, 609, 30, 61, 607, 606],⟨areaIndex (0,1,7),false,(2367/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[599, 610, 31, 62, 24, 17, 617],⟨areaIndex (3,4,7),true,(95977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[600, 611, 32, 63, 53, 616, 3],⟨areaIndex (3,7,8),true,(150787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[596, 1, 637, 27, 655, 25, 24],⟨areaIndex (0,5,7),true,(200397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[597, 2, 638, 28, 62, 55, 646],⟨areaIndex (0,7,8),true,(147889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 20, 627, 61, 660, 658, 657],⟨areaIndex (0,1,7),true,(105759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 618, 23, 568, 661, 659, 658],⟨areaIndex (0,1,8),true,(67227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[16, 619, 24, 569, 18, 28],⟨areaIndex (0,5,8),true,(170817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, true⟩,[17, 620, 25, 570, 604, 603],⟨areaIndex (1,2,8),false,(117383/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(117383/200000)⟩, ⟨areaIndex (0,5,8),true,(170817/1000000)⟩, ⟨areaIndex (0,1,8),true,(67227/500000)⟩,
   ⟨areaIndex (0,1,7),true,(105759/1000000)⟩, ⟨areaIndex (0,7,8),true,(147889/1000000)⟩, ⟨areaIndex (0,5,7),true,(200397/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(150787/1000000)⟩, ⟨areaIndex (3,4,7),true,(95977/500000)⟩, ⟨areaIndex (0,1,7),false,(2367/8000)⟩,
   ⟨areaIndex (4,8,9),true,(20173/125000)⟩, ⟨areaIndex (3,8,9),true,(139599/1000000)⟩, ⟨areaIndex (3,4,8),true,(126109/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 38, 628, 631, 633, 571],⟨areaIndex (2,4,7),true,(43867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 39, 629, 632, 635, 47, 11],⟨areaIndex (3,7,9),true,(128789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[24, 36, 11, 623, 614, 613, 50],⟨areaIndex (0,3,8),false,(10971/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,3, true⟩,[25, 37, 12, 624, 605, 604, 50],⟨areaIndex (1,3,8),false,(61133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[26, 38, 13, 625, 603, 602],⟨areaIndex (1,8,9),false,(33417/50000)⟩⟩, .regular ⟨.polynomial 0,[658, 42, 12],⟨areaIndex (0,3,4),true,(10813/25000)⟩⟩,
   .regular ⟨.polynomial 1,[659, 11, 41],⟨areaIndex (0,3,5),true,(466587/1000000)⟩⟩, .regular ⟨.polynomial 57,[660, 11, 13],⟨areaIndex (0,3,8),true,(97919/250000)⟩⟩,
   .regular ⟨.polynomial 2,[659, 9, 629],⟨areaIndex (0,4,5),true,(356817/1000000)⟩⟩, .regular ⟨.polynomial 58,[23, 652, 8],⟨areaIndex (1,2,4),true,(43351/100000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 23, 638],⟨areaIndex (1,2,8),true,(372113/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 654, 18],⟨areaIndex (1,3,4),true,(104571/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(104571/250000)⟩, ⟨areaIndex (1,2,8),true,(372113/1000000)⟩, ⟨areaIndex (1,2,4),true,(43351/100000)⟩,
   ⟨areaIndex (0,4,5),true,(356817/1000000)⟩, ⟨areaIndex (0,3,8),true,(97919/250000)⟩, ⟨areaIndex (0,3,5),true,(466587/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(10813/25000)⟩, ⟨areaIndex (1,8,9),false,(33417/50000)⟩, ⟨areaIndex (1,3,8),false,(61133/100000)⟩,
   ⟨areaIndex (0,3,8),false,(10971/20000)⟩, ⟨areaIndex (3,7,9),true,(128789/1000000)⟩, ⟨areaIndex (2,4,7),true,(43867/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 72,[655, 28, 52],⟨areaIndex (1,4,9),true,(507897/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 29, 631],⟨areaIndex (1,5,9),true,(120183/250000)⟩⟩,
   .regular ⟨.polynomial 60,[645, 29, 632],⟨areaIndex (2,5,9),true,(159293/500000)⟩⟩, .regular ⟨.polynomial 61,[26, 638, 636],⟨areaIndex (3,4,5),true,(312109/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[637, 25, 50],⟨areaIndex (4,5,9),true,(106891/250000)⟩⟩, .regular ⟨.polynomial 77,[681, 650, 37, 7, 631],⟨areaIndex (1,2,5),true,(128167/500000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 652, 664, 61, 558],⟨areaIndex (1,2,3),true,(184851/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 4, 653, 652, 38],⟨areaIndex (2,4,9),true,(10921/62500)⟩⟩,
   .regular ⟨.polynomial 10,[677, 645, 14, 654, 550],⟨areaIndex (0,3,9),true,(228003/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 646, 9, 655, 551],⟨areaIndex (1,3,9),true,(36661/200000)⟩⟩,
   .regular ⟨.polynomial 12,[658, 647, 656, 6, 552],⟨areaIndex (3,5,9),true,(23317/100000)⟩⟩, .regular ⟨.polynomial 16,[17, 644, 674, 7, 632],⟨areaIndex (3,4,8),true,(31531/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(31531/250000)⟩, ⟨areaIndex (3,5,9),true,(23317/100000)⟩, ⟨areaIndex (1,3,9),true,(36661/200000)⟩,
   ⟨areaIndex (0,3,9),true,(228003/1000000)⟩, ⟨areaIndex (2,4,9),true,(10921/62500)⟩, ⟨areaIndex (1,2,3),true,(184851/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(128167/500000)⟩, ⟨areaIndex (4,5,9),true,(106891/250000)⟩, ⟨areaIndex (3,4,5),true,(312109/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(159293/500000)⟩, ⟨areaIndex (1,5,9),true,(120183/250000)⟩, ⟨areaIndex (1,4,9),true,(507897/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 17,[675, 7, 53, 645, 633],⟨areaIndex (4,8,9),true,(80697/500000)⟩⟩, .regular ⟨.polynomial 63,[658, 650, 5, 9, 47],⟨areaIndex (2,3,4),true,(174751/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[46, 647, 17, 52, 44],⟨areaIndex (0,5,8),true,(85419/500000)⟩⟩, .regular ⟨.polynomial 78,[46, 49, 12, 11, 660],⟨areaIndex (3,5,9),false,(266079/500000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 681, 52, 691, 671, 21, 640],⟨areaIndex (1,5,7),true,(204669/1000000)⟩⟩, .regular ⟨.polynomial 65,[53, 8, 647, 23, 12, 682, 640],⟨areaIndex (4,7,9),true,(231871/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[68, 9, 64, 683, 648, 22, 641],⟨areaIndex (7,8,9),true,(6153/50000)⟩⟩, .regular ⟨.polynomial 75,[684, 18, 29, 693, 10, 674, 633],⟨areaIndex (0,7,9),true,(72977/500000)⟩⟩,
   .regular ⟨.polynomial 27,[663, 68, 660, 60, 58, 675, 637],⟨areaIndex (5,7,8),true,(23231/200000)⟩⟩, .regular ⟨.polynomial 76,[696, 57, 26, 676, 694, 40, 634],⟨areaIndex (0,4,7),true,(147591/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[697, 655, 679, 685, 695, 10, 645],⟨areaIndex (1,4,8),true,(117877/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 653, 660, 666, 669, 59, 575],⟨areaIndex (3,5,7),true,(34641/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(34641/200000)⟩, ⟨areaIndex (1,4,8),true,(117877/1000000)⟩, ⟨areaIndex (0,4,7),true,(147591/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(23231/200000)⟩, ⟨areaIndex (0,7,9),true,(72977/500000)⟩, ⟨areaIndex (7,8,9),true,(6153/50000)⟩,
   ⟨areaIndex (4,7,9),true,(231871/1000000)⟩, ⟨areaIndex (1,5,7),true,(204669/1000000)⟩, ⟨areaIndex (3,5,9),false,(266079/500000)⟩,
   ⟨areaIndex (0,5,8),true,(85419/500000)⟩, ⟨areaIndex (2,3,4),true,(174751/1000000)⟩, ⟨areaIndex (4,8,9),true,(80697/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 66,[661, 62, 16, 659, 670, 657, 566],⟨areaIndex (5,8,9),true,(173201/1000000)⟩⟩, .regular ⟨.polynomial 67,[700, 655, 690, 23, 40, 14, 644],⟨areaIndex (1,3,7),true,(133353/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[46, 55, 681],⟨areaIndex (0,1,4),false,(137661/250000)⟩⟩, .regular ⟨.polynomial 34,[692, 5, 46],⟨areaIndex (0,3,4),true,(86509/200000)⟩⟩,
   .regular ⟨.polynomial 35,[693, 45, 4],⟨areaIndex (0,3,5),true,(233301/500000)⟩⟩, .regular ⟨.polynomial 35,[652, 694, 5],⟨areaIndex (0,5,7),false,(375873/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[693, 15, 663],⟨areaIndex (0,4,5),true,(178419/500000)⟩⟩, .regular ⟨.polynomial 68,[9, 11, 13],⟨areaIndex (0,4,9),true,(65677/125000)⟩⟩,
   .regular ⟨.polynomial 81,[49, 12, 662],⟨areaIndex (0,5,9),true,(439351/1000000)⟩⟩, .regular ⟨.polynomial 82,[49, 13, 14],⟨areaIndex (0,8,9),true,(416903/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 689, 53],⟨areaIndex (1,3,4),true,(418307/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 687, 668],⟨areaIndex (1,4,5),true,(3737/8000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(3737/8000)⟩, ⟨areaIndex (1,3,4),true,(418307/1000000)⟩, ⟨areaIndex (0,8,9),true,(416903/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(439351/1000000)⟩, ⟨areaIndex (0,4,9),true,(65677/125000)⟩, ⟨areaIndex (0,4,5),true,(178419/500000)⟩,
   ⟨areaIndex (0,5,7),false,(375873/1000000)⟩, ⟨areaIndex (0,3,5),true,(233301/500000)⟩, ⟨areaIndex (0,3,4),true,(86509/200000)⟩,
   ⟨areaIndex (0,1,4),false,(137661/250000)⟩, ⟨areaIndex (1,3,7),true,(133353/1000000)⟩, ⟨areaIndex (5,8,9),true,(173201/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 41,[19, 64, 666],⟨areaIndex (1,5,9),true,(30047/62500)⟩⟩, .regular ⟨.polynomial 42,[680, 677, 16],⟨areaIndex (2,5,8),true,(60431/200000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 673, 671],⟨areaIndex (3,4,5),true,(78031/250000)⟩⟩, .regular ⟨.polynomial 45,[672, 670, 18],⟨areaIndex (4,5,7),true,(60431/200000)⟩⟩,
   .regular ⟨.polynomial 70,[673, 27, 15],⟨areaIndex (4,5,9),true,(85519/200000)⟩⟩, .regular ⟨.polynomial 47,[38],⟨areaIndex (4,5,9),false,(340707/500000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [39, 661] ⟨areaIndex (0,2,9),true,(29657/250000)⟩, .regular ⟨.polynomial 54,[12],⟨areaIndex (0,2,5),true,(178419/500000)⟩⟩,
   .regular ⟨.polynomial 55,[5],⟨areaIndex (2,3,5),false,(171969/250000)⟩⟩, .regular ⟨.polynomial 56,[31],⟨areaIndex (2,4,5),false,(825249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[669, 22, 63, 711, 670, 15],⟨areaIndex (0,4,7),false,(173871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[670, 23, 64, 712, 717, 37, 10],⟨areaIndex (1,7,9),true,(183129/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(183129/1000000)⟩, ⟨areaIndex (0,4,7),false,(173871/500000)⟩, ⟨areaIndex (2,4,5),false,(825249/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(171969/250000)⟩, ⟨areaIndex (0,2,5),true,(178419/500000)⟩, ⟨areaIndex (0,2,9),true,(29657/250000)⟩,
   ⟨areaIndex (4,5,9),false,(340707/500000)⟩, ⟨areaIndex (4,5,9),true,(85519/200000)⟩, ⟨areaIndex (4,5,7),true,(60431/200000)⟩,
   ⟨areaIndex (3,4,5),true,(78031/250000)⟩, ⟨areaIndex (2,5,8),true,(60431/200000)⟩, ⟨areaIndex (1,5,9),true,(30047/62500)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[671, 24, 65, 713, 5, 694, 45],⟨areaIndex (2,7,9),true,(132587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[58, 67, 65, 714, 725, 42, 50],⟨areaIndex (1,2,7),true,(165083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[671, 683, 35, 713, 65, 705, 33],⟨areaIndex (1,7,8),true,(4563/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[672, 684, 36, 714, 720, 37, 699],⟨areaIndex (2,3,8),true,(123223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[673, 685, 37, 715, 8, 6],⟨areaIndex (2,5,8),false,(7582/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[674, 686, 38, 716, 25, 14],⟨areaIndex (3,4,8),true,(126131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[675, 687, 39, 717, 45, 691, 43],⟨areaIndex (3,8,9),true,(17451/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[676, 688, 40, 718, 23, 14],⟨areaIndex (4,8,9),true,(8071/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,5,9, true⟩,[677, 689, 41, 719, 23, 14],⟨areaIndex (5,8,9),false,(188081/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[676, 687, 37, 74, 685, 684],⟨areaIndex (0,1,7),false,(295869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[677, 688, 38, 75, 30, 19, 695],⟨areaIndex (3,4,7),true,(19199/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[678, 689, 39, 76, 63, 694, 4],⟨areaIndex (3,7,8),true,(150807/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(150807/1000000)⟩, ⟨areaIndex (3,4,7),true,(19199/100000)⟩, ⟨areaIndex (0,1,7),false,(295869/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(188081/500000)⟩, ⟨areaIndex (4,8,9),true,(8071/50000)⟩, ⟨areaIndex (3,8,9),true,(17451/125000)⟩,
   ⟨areaIndex (3,4,8),true,(126131/1000000)⟩, ⟨areaIndex (2,5,8),false,(7582/15625)⟩, ⟨areaIndex (2,3,8),true,(123223/500000)⟩,
   ⟨areaIndex (1,7,8),true,(4563/40000)⟩, ⟨areaIndex (1,2,7),true,(165083/1000000)⟩, ⟨areaIndex (2,7,9),true,(132587/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[72, 700, 9, 10, 72],⟨areaIndex (1,2,7),false,(1187/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,9, true⟩,[73, 701, 10, 11, 719, 68],⟨areaIndex (1,7,9),false,(414461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[676, 3, 717, 36, 76, 66, 725],⟨areaIndex (0,7,8),true,(147903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,3, true⟩,[71, 3, 12, 37, 71],⟨areaIndex (1,3,7),false,(21653/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[18, 697, 26, 647, 66, 676],⟨areaIndex (1,4,8),false,(6949/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[19, 698, 27, 648, 607, 20],⟨areaIndex (2,3,8),false,(235269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, true⟩,[667, 699, 701, 12, 731, 19, 36],⟨areaIndex (0,7,8),false,(36381/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[25, 42, 11, 700, 691, 690, 58],⟨areaIndex (0,3,8),false,(274271/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(274271/500000)⟩, ⟨areaIndex (0,7,8),false,(36381/125000)⟩, ⟨areaIndex (2,3,8),false,(235269/500000)⟩,
   ⟨areaIndex (1,4,8),false,(6949/20000)⟩, ⟨areaIndex (1,3,7),false,(21653/62500)⟩, ⟨areaIndex (0,7,8),true,(147903/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(414461/1000000)⟩, ⟨areaIndex (1,2,7),false,(1187/3125)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(87395913669/500000000000)⟩, ⟨areaIndex (0,1,3),false,(523947500763/1000000000000)⟩,
   ⟨areaIndex (0,1,4),true,(51556858559/250000000000)⟩, ⟨areaIndex (0,1,4),false,(137661/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(105759/1000000)⟩, ⟨areaIndex (0,1,7),false,(295869/1000000)⟩, ⟨areaIndex (0,2,3),true,(79421637579/250000000000)⟩,
   ⟨areaIndex (0,2,9),true,(29657/250000)⟩, ⟨areaIndex (0,2,9),false,(162798376311/400000000000)⟩, ⟨areaIndex (0,3,4),true,(86509/200000)⟩,
   ⟨areaIndex (0,3,4),false,(170578362421/250000000000)⟩, ⟨areaIndex (0,3,5),true,(233301/500000)⟩, ⟨areaIndex (0,3,5),false,(256831/400000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(97919/250000)⟩, ⟨areaIndex (0,3,8),false,(274271/500000)⟩,
   ⟨areaIndex (0,3,9),true,(228003/1000000)⟩, ⟨areaIndex (0,4,7),true,(147591/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(65677/125000)⟩, ⟨areaIndex (0,4,9),false,(43460874169/50000000000)⟩, ⟨areaIndex (0,5,9),true,(439351/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(256831/400000)⟩, ⟨areaIndex (0,7,8),true,(147903/1000000)⟩, ⟨areaIndex (0,7,8),false,(36381/125000)⟩,
   ⟨areaIndex (0,8,9),true,(416903/1000000)⟩, ⟨areaIndex (0,8,9),false,(341759/500000)⟩, ⟨areaIndex (1,2,3),true,(184851/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(137227897307/250000000000)⟩, ⟨areaIndex (1,2,4),true,(43351/100000)⟩, ⟨areaIndex (1,2,4),false,(710293/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(128167/500000)⟩, ⟨areaIndex (1,2,5),false,(1097822468163/2000000000000)⟩, ⟨areaIndex (1,2,7),false,(1187/3125)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(418307/1000000)⟩, ⟨areaIndex (1,3,4),false,(325438921393/500000000000)⟩,
   ⟨areaIndex (1,3,5),true,(128228842999/250000000000)⟩, ⟨areaIndex (1,3,5),false,(1545591438231/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(133353/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(21653/62500)⟩, ⟨areaIndex (1,3,9),true,(36661/200000)⟩, ⟨areaIndex (1,4,5),true,(3737/8000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(117877/1000000)⟩, ⟨areaIndex (1,4,8),false,(6949/20000)⟩,
   ⟨areaIndex (1,5,9),true,(30047/62500)⟩, ⟨areaIndex (1,5,9),false,(180426490177/250000000000)⟩, ⟨areaIndex (1,7,8),true,(4563/40000)⟩,
   ⟨areaIndex (1,7,9),true,(183129/1000000)⟩, ⟨areaIndex (1,7,9),false,(414461/1000000)⟩, ⟨areaIndex (2,3,4),true,(174751/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,8),true,(123223/500000)⟩, ⟨areaIndex (2,3,8),false,(235269/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(10921/62500)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(60431/200000)⟩,
   ⟨areaIndex (2,5,8),false,(7582/15625)⟩, ⟨areaIndex (2,5,9),true,(159293/500000)⟩, ⟨areaIndex (2,5,9),false,(69508140707/125000000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(132587/1000000)⟩, ⟨areaIndex (3,4,5),true,(78031/250000)⟩,
   ⟨areaIndex (3,4,7),true,(19199/100000)⟩, ⟨areaIndex (3,4,8),true,(126131/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(34641/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(23317/100000)⟩,
   ⟨areaIndex (3,5,9),false,(266079/500000)⟩, ⟨areaIndex (3,7,8),true,(150807/1000000)⟩, ⟨areaIndex (3,8,9),true,(17451/125000)⟩,
   ⟨areaIndex (4,5,7),true,(60431/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(85519/200000)⟩,
   ⟨areaIndex (4,5,9),false,(340707/500000)⟩, ⟨areaIndex (4,8,9),true,(8071/50000)⟩, ⟨areaIndex (5,7,8),true,(23231/200000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(173201/1000000)⟩, ⟨areaIndex (5,8,9),false,(188081/500000)⟩]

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
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhllStage1
