module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((63949/500000),(953339/4000000)), ((54387/500000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((140059/200000),(907/1000)), ((108773/1000000),(268273/1000000)), ((52401/62500),(245699/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((541393/1000000),(669089/1000000)), ((167963/500000),(232941/500000)), ((274461/500000),(69159/100000)), ((315557/500000),(848191/1000000)), ((449419/500000),(1)), ((680741/2000000),(69291/125000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,4,6) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(942361261/1600000000)⟩, ⟨areaIndex (2,4,8),false,(49701910747/100000000000)⟩, ⟨areaIndex (2,4,5),false,(22499244801/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(232928454093/250000000000)⟩, ⟨areaIndex (2,3,4),false,(83866619/100000000)⟩, ⟨areaIndex (1,5,8),false,(66505036137/100000000000)⟩,
   ⟨areaIndex (1,4,8),false,(582816848191/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(504994942767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(121818920737/125000000000)⟩,
   ⟨areaIndex (1,3,4),false,(891226907/1000000000)⟩, ⟨areaIndex (1,2,8),false,(308358989859/500000000000)⟩, ⟨areaIndex (1,2,5),false,(89323625751/125000000000)⟩,
   ⟨areaIndex (1,2,4),false,(363549/500000)⟩, ⟨areaIndex (1,2,3),false,(329738943/500000000)⟩, ⟨areaIndex (0,5,9),false,(427449/500000)⟩,
   ⟨areaIndex (0,5,8),false,(29561945391/50000000000)⟩, ⟨areaIndex (0,4,9),false,(339596291503/400000000000)⟩, ⟨areaIndex (0,4,8),false,(137100177053/250000000000)⟩,
   ⟨areaIndex (0,4,7),false,(280443012717/500000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(427449/500000)⟩,
   ⟨areaIndex (0,3,4),false,(809840661119/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(172631432079/250000000000)⟩, ⟨areaIndex (0,2,5),false,(11165395329/15625000000)⟩,
   ⟨areaIndex (0,2,4),false,(381638611549/500000000000)⟩, ⟨areaIndex (0,2,3),false,(99656663731/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(94886654249/500000000000)⟩,
   ⟨areaIndex (2,3,7),true,(3529070491/31250000000)⟩, ⟨areaIndex (2,3,5),true,(22592641359/31250000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(27193254301/250000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(801361864967/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(6813755021/50000000000)⟩,
   ⟨areaIndex (1,2,4),true,(40567/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(175657725647/500000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(516307873183/2000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(1582152054889/4000000000000)⟩, ⟨areaIndex (0,2,7),true,(389607410211/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(215697339737/400000000000)⟩,
   ⟨areaIndex (0,2,3),true,(513660951371/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(138071066239/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(6247142157/50000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(435095046661/4000000000000)⟩, ⟨areaIndex (0,1,3),true,(95079955639/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (942361261/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (49701910747/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (22499244801/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (232928454093/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (83866619/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (66505036137/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (582816848191/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (504994942767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (121818920737/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (891226907/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (308358989859/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (89323625751/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (363549/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (329738943/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (427449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (29561945391/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (339596291503/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (137100177053/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (280443012717/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (427449/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (809840661119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (172631432079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (11165395329/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (381638611549/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (99656663731/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (94886654249/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (3529070491/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (22592641359/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (27193254301/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (801361864967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (731727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (27615620147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (6813755021/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (40567/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (175657725647/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (516307873183/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1582152054889/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (389607410211/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (215697339737/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (513660951371/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (138071066239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (6247142157/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (435095046661/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (95079955639/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,6) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,6⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 4 5 6

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 4 5 6

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 2 4 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 1 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 2 4 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 4 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 0 2 6 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 3 5 6

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 2 3 5 6

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 3 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 0 3 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 4 1 2 5 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 1 2 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 5 2 4 6 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 9 2 4 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 6 0 1 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 6 0 2 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 6 1 2 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 0 1 6 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 0 1 3 4

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,6,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,5,6,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,4,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,4,6,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,4,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,5,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,8) 6

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,2,5) 6

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,4,7) 6

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨0,5,6,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 6 1 2 5 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 3 4 5 7 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 6 0 2 3 4

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 6 0 2 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,4,6,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .six 1 6 0 4 5 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,5,6)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,4,7) 6

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,2,4) 6

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,5,8) 6

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (0,3,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 58, 48],⟨areaIndex (1,2,3),true,(68441/200000)⟩⟩, .regular ⟨.polynomial 1,[63, 53, 41],⟨areaIndex (1,2,8),true,(12891/40000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 44, 36],⟨areaIndex (2,3,6),true,(29893/100000)⟩⟩, .regular ⟨.polynomial 3,[76, 68, 74, 72, 20],⟨areaIndex (0,3,6),true,(66731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[81, 50, 78, 54, 29],⟨areaIndex (2,4,9),true,(287623/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 45, 52, 50, 6],⟨areaIndex (2,3,7),true,(165367/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[91, 44, 79, 64, 15],⟨areaIndex (0,3,7),true,(131949/1000000)⟩⟩, .regular ⟨.polynomial 7,[92, 42, 78, 66, 27],⟨areaIndex (1,3,8),true,(53931/500000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 2, 66, 57, 21],⟨areaIndex (3,5,7),true,(302897/1000000)⟩⟩, .regular ⟨.polynomial 9,[86, 48, 79, 59, 30],⟨areaIndex (2,4,5),true,(70811/500000)⟩⟩,
   .regular ⟨.polynomial 10,[80, 38, 77, 39, 27],⟨areaIndex (4,5,9),true,(66731/500000)⟩⟩, .regular ⟨.polynomial 11,[60, 42, 54, 50, 13],⟨areaIndex (3,5,6),true,(210797/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(210797/1000000)⟩, ⟨areaIndex (4,5,9),true,(66731/500000)⟩, ⟨areaIndex (2,4,5),true,(70811/500000)⟩,
   ⟨areaIndex (3,5,7),true,(302897/1000000)⟩, ⟨areaIndex (1,3,8),true,(53931/500000)⟩, ⟨areaIndex (0,3,7),true,(131949/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(165367/1000000)⟩, ⟨areaIndex (2,4,9),true,(287623/1000000)⟩, ⟨areaIndex (0,3,6),true,(66731/500000)⟩,
   ⟨areaIndex (2,3,6),true,(29893/100000)⟩, ⟨areaIndex (1,2,8),true,(12891/40000)⟩, ⟨areaIndex (1,2,3),true,(68441/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 8, 43, 97, 67, 84, 33],⟨areaIndex (1,5,6),true,(5973/50000)⟩⟩, .regular ⟨.polynomial 13,[3, 9, 44, 91, 56, 86, 33],⟨areaIndex (2,4,6),true,(38371/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 85, 43, 92, 58, 86, 35],⟨areaIndex (2,5,8),true,(157171/500000)⟩⟩, .regular ⟨.polynomial 15,[78, 80, 1, 95, 70, 90, 32],⟨areaIndex (1,2,6),true,(4271/25000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 80, 10, 95, 74, 90, 35],⟨areaIndex (1,2,7),true,(138831/1000000)⟩⟩, .regular ⟨.polynomial 17,[76, 81, 8, 96, 75, 83, 36],⟨areaIndex (1,5,7),true,(159619/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 82, 48, 92, 63, 84, 34],⟨areaIndex (2,5,7),true,(59907/500000)⟩⟩, .regular ⟨.polynomial 19,[64, 11, 59, 79, 63, 77, 32],⟨areaIndex (4,7,8),true,(9859/62500)⟩⟩,
   .regular ⟨.polynomial 20,[1, 12, 60, 79, 5, 78, 33],⟨areaIndex (5,7,8),true,(176933/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 78, 49, 80, 10, 13, 30],⟨areaIndex (5,8,9),true,(16111/125000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 106, 87, 85, 97, 77, 28],⟨areaIndex (0,2,6),true,(179919/1000000)⟩⟩, .regular ⟨.polynomial 23,[95, 78, 11, 107, 19, 79, 32],⟨areaIndex (0,5,6),true,(22887/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(22887/200000)⟩, ⟨areaIndex (0,2,6),true,(179919/1000000)⟩, ⟨areaIndex (5,8,9),true,(16111/125000)⟩,
   ⟨areaIndex (5,7,8),true,(176933/1000000)⟩, ⟨areaIndex (4,7,8),true,(9859/62500)⟩, ⟨areaIndex (2,5,7),true,(59907/500000)⟩,
   ⟨areaIndex (1,5,7),true,(159619/500000)⟩, ⟨areaIndex (1,2,7),true,(138831/1000000)⟩, ⟨areaIndex (1,2,6),true,(4271/25000)⟩,
   ⟨areaIndex (2,5,8),true,(157171/500000)⟩, ⟨areaIndex (2,4,6),true,(38371/250000)⟩, ⟨areaIndex (1,5,6),true,(5973/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 79, 67, 84, 21, 80, 36],⟨areaIndex (3,5,6),true,(115391/500000)⟩⟩, .regular ⟨.polynomial 25,[64, 101, 95, 19, 97, 70, 46],⟨areaIndex (2,5,7),true,(60529/500000)⟩⟩,
   .regular ⟨.polynomial 26,[99, 66, 63, 102, 97, 71, 43],⟨areaIndex (2,3,7),true,(83249/500000)⟩⟩, .regular ⟨.polynomial 27,[70, 87, 14, 77, 11, 66, 38],⟨areaIndex (3,4,6),true,(116741/500000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 63, 72, 87, 26, 67, 31],⟨areaIndex (1,4,8),true,(156313/500000)⟩⟩, .regular ⟨.polynomial 29,[15, 64, 70, 68, 73, 4, 32],⟨areaIndex (4,6,8),true,(28069/250000)⟩⟩,
   .regular ⟨.polynomial 30,[75, 62, 10, 76, 70, 66, 31],⟨areaIndex (3,7,9),true,(99123/1000000)⟩⟩, .regular ⟨.polynomial 31,[116, 62, 103, 86, 114, 3, 39],⟨areaIndex (0,4,6),true,(53327/500000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 8, 99, 75, 106, 63, 56],⟨areaIndex (5,6,9),true,(31827/200000)⟩⟩, .regular ⟨.polynomial 33,[77, 20, 4, 76, 31, 64, 45],⟨areaIndex (5,6,8),true,(63523/500000)⟩⟩,
   .regular ⟨.polynomial 34,[116, 12, 99, 87, 114, 1, 48],⟨areaIndex (1,6,8),true,(4511/40000)⟩⟩, .regular ⟨.polynomial 35,[120, 15, 108, 87, 119, 68, 44],⟨areaIndex (0,7,8),true,(117427/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(117427/1000000)⟩, ⟨areaIndex (1,6,8),true,(4511/40000)⟩, ⟨areaIndex (5,6,8),true,(63523/500000)⟩,
   ⟨areaIndex (5,6,9),true,(31827/200000)⟩, ⟨areaIndex (0,4,6),true,(53327/500000)⟩, ⟨areaIndex (3,7,9),true,(99123/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(28069/250000)⟩, ⟨areaIndex (1,4,8),true,(156313/500000)⟩, ⟨areaIndex (3,4,6),true,(116741/500000)⟩,
   ⟨areaIndex (2,3,7),true,(83249/500000)⟩, ⟨areaIndex (2,5,7),true,(60529/500000)⟩, ⟨areaIndex (3,5,6),true,(115391/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[112, 0, 76],⟨areaIndex (0,2,8),true,(40523/100000)⟩⟩, .regular ⟨.polynomial 37,[30, 101, 6],⟨areaIndex (0,3,9),true,(40509/125000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 103, 8],⟨areaIndex (0,4,8),true,(31193/100000)⟩⟩, .regular ⟨.polynomial 39,[15, 104, 5],⟨areaIndex (0,5,8),true,(334481/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 104, 66],⟨areaIndex (0,8,9),true,(303427/1000000)⟩⟩, .regular ⟨.polynomial 41,[24, 99, 14],⟨areaIndex (1,2,3),true,(398329/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 97, 28],⟨areaIndex (1,2,4),true,(104331/250000)⟩⟩, .regular ⟨.polynomial 43,[26, 95, 83],⟨areaIndex (1,2,8),true,(324831/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[99, 9, 14],⟨areaIndex (1,4,8),true,(318051/1000000)⟩⟩, .regular ⟨.polynomial 45,[90, 85, 25],⟨areaIndex (2,4,8),true,(5371/15625)⟩⟩,
   .regular ⟨.polynomial 46,[20, 86, 25],⟨areaIndex (2,5,8),true,(390991/1000000)⟩⟩, .regular ⟨.polynomial 47,[84, 80, 27],⟨areaIndex (3,4,7),true,(5371/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5371/15625)⟩, ⟨areaIndex (2,5,8),true,(390991/1000000)⟩, ⟨areaIndex (2,4,8),true,(5371/15625)⟩,
   ⟨areaIndex (1,4,8),true,(318051/1000000)⟩, ⟨areaIndex (1,2,8),true,(324831/1000000)⟩, ⟨areaIndex (1,2,4),true,(104331/250000)⟩,
   ⟨areaIndex (1,2,3),true,(398329/1000000)⟩, ⟨areaIndex (0,8,9),true,(303427/1000000)⟩, ⟨areaIndex (0,5,8),true,(334481/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(31193/100000)⟩, ⟨areaIndex (0,3,9),true,(40509/125000)⟩, ⟨areaIndex (0,2,8),true,(40523/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[83, 80, 26],⟨areaIndex (3,5,9),true,(39361/125000)⟩⟩, .regular ⟨.polynomial 49,[88],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[75, 23, 43, 126, 120, 40, 89],⟨areaIndex (4,5,7),true,(101047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[74, 94, 27, 28, 119, 96, 0],⟨areaIndex (4,6,7),true,(32161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[75, 95, 28, 29, 13, 6, 81],⟨areaIndex (4,6,8),true,(161647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[75, 93, 17, 129, 15, 99, 85],⟨areaIndex (3,7,9),true,(3103/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[74, 89, 14, 125, 135, 112, 36],⟨areaIndex (1,7,8),true,(117611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[74, 1, 119, 48, 141, 13, 116],⟨areaIndex (1,2,7),true,(15361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[73, 3, 121, 24, 129, 127],⟨areaIndex (0,3,6),true,(67889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,9, false⟩,[74, 4, 122, 25, 124, 16],⟨areaIndex (0,6,9),true,(88351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[75, 5, 123, 26, 144, 15, 14],⟨areaIndex (1,2,6),true,(193087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[76, 6, 124, 27, 144, 119, 51],⟨areaIndex (1,3,6),true,(237917/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(237917/1000000)⟩, ⟨areaIndex (1,2,6),true,(193087/1000000)⟩, ⟨areaIndex (0,6,9),true,(88351/500000)⟩,
   ⟨areaIndex (0,3,6),true,(67889/500000)⟩, ⟨areaIndex (1,2,7),true,(15361/100000)⟩, ⟨areaIndex (1,7,8),true,(117611/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3103/25000)⟩, ⟨areaIndex (4,6,8),true,(161647/1000000)⟩, ⟨areaIndex (4,6,7),true,(32161/250000)⟩,
   ⟨areaIndex (4,5,7),true,(101047/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(39361/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[75, 26, 125, 36, 141, 42, 5],⟨areaIndex (1,6,7),true,(2667/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[74, 34, 119, 5, 141, 24, 132],⟨areaIndex (0,7,8),true,(29019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[73, 105, 49, 3, 122, 112, 101],⟨areaIndex (3,4,6),true,(276597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[74, 106, 50, 4, 18, 17, 92],⟨areaIndex (4,6,8),true,(82103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[74, 104, 9, 8, 120, 54, 93],⟨areaIndex (4,5,7),true,(2093/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[74, 2, 120, 5, 148, 137, 135],⟨areaIndex (0,5,6),true,(77857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[73, 12, 117, 124, 148, 9, 8],⟨areaIndex (0,6,7),true,(29073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[71, 19, 112, 40, 153, 152, 151],⟨areaIndex (0,1,7),true,(21381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[72, 105, 22, 115, 154, 153, 152],⟨areaIndex (0,1,8),true,(17049/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[69, 48, 109, 43, 115, 20, 101],⟨areaIndex (3,7,9),true,(32009/250000)⟩⟩,
   .regular ⟨.polynomial 50,[146, 8, 110],⟨areaIndex (0,2,8),true,(216449/500000)⟩⟩, .regular ⟨.polynomial 51,[39, 136, 7],⟨areaIndex (0,4,8),true,(18193/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(18193/50000)⟩, ⟨areaIndex (0,2,8),true,(216449/500000)⟩, ⟨areaIndex (3,7,9),true,(32009/250000)⟩,
   ⟨areaIndex (0,1,8),true,(17049/125000)⟩, ⟨areaIndex (0,1,7),true,(21381/200000)⟩, ⟨areaIndex (0,6,7),true,(29073/250000)⟩,
   ⟨areaIndex (0,5,6),true,(77857/500000)⟩, ⟨areaIndex (4,5,7),true,(2093/20000)⟩, ⟨areaIndex (4,6,8),true,(82103/500000)⟩,
   ⟨areaIndex (3,4,6),true,(276597/1000000)⟩, ⟨areaIndex (0,7,8),true,(29019/200000)⟩, ⟨areaIndex (1,6,7),true,(2667/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[10, 136, 98],⟨areaIndex (0,8,9),true,(66219/200000)⟩⟩, .regular ⟨.polynomial 0,[17, 131, 46],⟨areaIndex (1,2,3),true,(103277/250000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 61, 117],⟨areaIndex (1,2,5),true,(405547/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 20, 115],⟨areaIndex (1,2,8),true,(364221/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[131, 15, 24],⟨areaIndex (1,4,7),true,(177497/500000)⟩⟩, .regular ⟨.polynomial 55,[22, 128, 103],⟨areaIndex (1,8,9),true,(303611/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 5, 144, 143, 93],⟨areaIndex (0,6,9),true,(49091/250000)⟩⟩, .regular ⟨.polynomial 6,[164, 31, 152, 137, 88],⟨areaIndex (0,3,7),true,(145763/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[157, 109, 150, 34, 97],⟨areaIndex (2,4,5),true,(7487/50000)⟩⟩, .regular ⟨.polynomial 12,[137, 24, 112, 166, 136, 153, 102],⟨areaIndex (1,5,6),true,(119771/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 147, 35, 164, 6, 16, 87],⟨areaIndex (0,2,6),true,(39333/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 147, 18, 157, 128, 149, 99],⟨areaIndex (2,5,7),true,(24849/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(24849/200000)⟩, ⟨areaIndex (0,2,6),true,(39333/200000)⟩, ⟨areaIndex (1,5,6),true,(119771/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(7487/50000)⟩, ⟨areaIndex (0,3,7),true,(145763/1000000)⟩, ⟨areaIndex (0,6,9),true,(49091/250000)⟩,
   ⟨areaIndex (1,8,9),true,(303611/1000000)⟩, ⟨areaIndex (1,4,7),true,(177497/500000)⟩, ⟨areaIndex (1,2,8),true,(364221/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(405547/1000000)⟩, ⟨areaIndex (1,2,3),true,(103277/250000)⟩, ⟨areaIndex (0,8,9),true,(66219/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[129, 76, 124, 144, 38, 142, 97],⟨areaIndex (4,7,8),true,(83437/500000)⟩⟩, .regular ⟨.polynomial 20,[1, 77, 125, 144, 38, 143, 98],⟨areaIndex (5,7,8),true,(188467/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 132, 113, 136, 75, 59, 36],⟨areaIndex (4,7,9),true,(106389/1000000)⟩⟩, .regular ⟨.polynomial 31,[172, 118, 159, 142, 170, 24, 95],⟨areaIndex (0,4,6),true,(110769/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[166, 119, 138, 22, 161, 131, 112],⟨areaIndex (3,5,6),true,(144363/500000)⟩⟩, .regular ⟨.polynomial 61,[43, 23, 17, 132, 18, 120, 113],⟨areaIndex (5,6,8),true,(33441/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 154, 20],⟨areaIndex (0,3,9),true,(366799/1000000)⟩⟩, .regular ⟨.polynomial 62,[3, 24, 39],⟨areaIndex (0,4,7),true,(71141/200000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 157, 28],⟨areaIndex (0,4,8),true,(14719/40000)⟩⟩, .regular ⟨.polynomial 45,[138, 133, 8],⟨areaIndex (2,4,8),true,(176437/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 134, 8],⟨areaIndex (2,5,8),true,(25357/62500)⟩⟩, .regular ⟨.polynomial 47,[132, 128, 10],⟨areaIndex (3,4,7),true,(176437/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(176437/500000)⟩, ⟨areaIndex (2,5,8),true,(25357/62500)⟩, ⟨areaIndex (2,4,8),true,(176437/500000)⟩,
   ⟨areaIndex (0,4,8),true,(14719/40000)⟩, ⟨areaIndex (0,4,7),true,(71141/200000)⟩, ⟨areaIndex (0,3,9),true,(366799/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(33441/200000)⟩, ⟨areaIndex (3,5,6),true,(144363/500000)⟩, ⟨areaIndex (0,4,6),true,(110769/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(106389/1000000)⟩, ⟨areaIndex (5,7,8),true,(188467/1000000)⟩, ⟨areaIndex (4,7,8),true,(83437/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[22],⟨areaIndex (1,2,5),true,(103277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[120, 140, 31, 14, 170, 147, 136],⟨areaIndex (3,4,6),true,(15109/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[121, 141, 32, 15, 5, 4, 127],⟨areaIndex (4,6,8),true,(37083/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[121, 139, 37, 175, 8, 145, 131],⟨areaIndex (3,7,9),true,(1039/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[121, 137, 7, 171, 32, 158, 23],⟨areaIndex (1,7,8),true,(124683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[120, 1, 165, 21, 187, 27, 162],⟨areaIndex (1,2,7),true,(78567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[119, 3, 167, 14, 175, 173],⟨areaIndex (0,3,6),true,(5459/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[120, 4, 168, 15, 35, 26, 2],⟨areaIndex (1,6,7),true,(152567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[120, 17, 168, 12, 183, 158],⟨areaIndex (1,7,9),true,(23331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[120, 15, 170, 39, 191, 8, 29],⟨areaIndex (1,2,6),true,(214783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[121, 16, 171, 40, 185, 159, 28],⟨areaIndex (1,6,9),true,(53823/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[120, 80, 165, 5, 38, 36, 178],⟨areaIndex (0,7,8),true,(151887/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(151887/1000000)⟩, ⟨areaIndex (1,6,9),true,(53823/200000)⟩, ⟨areaIndex (1,2,6),true,(214783/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23331/250000)⟩, ⟨areaIndex (1,6,7),true,(152567/1000000)⟩, ⟨areaIndex (0,3,6),true,(5459/40000)⟩,
   ⟨areaIndex (1,2,7),true,(78567/500000)⟩, ⟨areaIndex (1,7,8),true,(124683/1000000)⟩, ⟨areaIndex (3,7,9),true,(1039/8000)⟩,
   ⟨areaIndex (4,6,8),true,(37083/200000)⟩, ⟨areaIndex (3,4,6),true,(15109/50000)⟩, ⟨areaIndex (1,2,5),true,(103277/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[121, 81, 166, 6, 164, 27, 147],⟨areaIndex (4,5,7),true,(104983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[120, 152, 27, 3, 32, 154, 0],⟨areaIndex (4,6,7),true,(65349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[120, 150, 9, 8, 166, 29, 139],⟨areaIndex (4,5,7),true,(106849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[118, 11, 6, 169, 193, 8, 32],⟨areaIndex (0,6,7),true,(120069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[116, 149, 18, 159, 198, 197, 196],⟨areaIndex (0,1,8),true,(137449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[117, 150, 19, 160, 156, 24, 144],⟨areaIndex (5,6,8),true,(21919/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[64, 149, 19, 161, 127, 125],⟨areaIndex (1,2,8),false,(616667/1000000)⟩⟩, .regular ⟨.polynomial 50,[191, 7, 155],⟨areaIndex (0,2,8),true,(43969/100000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 180, 142],⟨areaIndex (0,8,9),true,(337887/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 175, 90],⟨areaIndex (1,2,3),true,(52079/125000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 36, 161],⟨areaIndex (1,2,5),true,(213777/500000)⟩⟩, .regular ⟨.polynomial 1,[17, 18, 159],⟨areaIndex (1,2,8),true,(374817/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(374817/1000000)⟩, ⟨areaIndex (1,2,5),true,(213777/500000)⟩, ⟨areaIndex (1,2,3),true,(52079/125000)⟩,
   ⟨areaIndex (0,8,9),true,(337887/1000000)⟩, ⟨areaIndex (0,2,8),true,(43969/100000)⟩, ⟨areaIndex (1,2,8),false,(616667/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(21919/125000)⟩, ⟨areaIndex (0,1,8),true,(137449/1000000)⟩, ⟨areaIndex (0,6,7),true,(120069/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(106849/1000000)⟩, ⟨areaIndex (4,6,7),true,(65349/500000)⟩, ⟨areaIndex (4,5,7),true,(104983/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 54,[175, 16, 10],⟨areaIndex (1,4,7),true,(75253/200000)⟩⟩, .regular ⟨.polynomial 55,[20, 16, 147],⟨areaIndex (1,8,9),true,(311007/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[56, 5, 188, 187, 137],⟨areaIndex (0,6,9),true,(24769/125000)⟩⟩, .regular ⟨.polynomial 6,[208, 27, 196, 181, 132],⟨areaIndex (0,3,7),true,(147711/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[201, 153, 194, 30, 141],⟨areaIndex (2,4,5),true,(18911/125000)⟩⟩, .regular ⟨.polynomial 13,[0, 22, 156, 203, 168, 198, 145],⟨areaIndex (2,4,6),true,(77763/500000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 191, 31, 208, 6, 60, 131],⟨areaIndex (0,2,6),true,(102141/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 191, 16, 201, 172, 193, 143],⟨areaIndex (2,5,7),true,(31271/250000)⟩⟩,
   .regular ⟨.polynomial 19,[173, 120, 168, 188, 34, 186, 141],⟨areaIndex (4,7,8),true,(168161/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 121, 169, 188, 34, 187, 142],⟨areaIndex (5,7,8),true,(4767/25000)⟩⟩,
   .regular ⟨.polynomial 64,[200, 23, 119, 212, 196, 185, 146],⟨areaIndex (1,5,6),true,(120121/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 177, 158, 181, 120, 104, 81],⟨areaIndex (4,7,9),true,(21323/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(21323/200000)⟩, ⟨areaIndex (1,5,6),true,(120121/1000000)⟩, ⟨areaIndex (5,7,8),true,(4767/25000)⟩,
   ⟨areaIndex (4,7,8),true,(168161/1000000)⟩, ⟨areaIndex (2,5,7),true,(31271/250000)⟩, ⟨areaIndex (0,2,6),true,(102141/500000)⟩,
   ⟨areaIndex (2,4,6),true,(77763/500000)⟩, ⟨areaIndex (2,4,5),true,(18911/125000)⟩, ⟨areaIndex (0,3,7),true,(147711/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(24769/125000)⟩, ⟨areaIndex (1,8,9),true,(311007/1000000)⟩, ⟨areaIndex (1,4,7),true,(75253/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[217, 163, 204, 187, 215, 34, 140],⟨areaIndex (0,4,6),true,(11321/100000)⟩⟩, .regular ⟨.polynomial 37,[9, 197, 33],⟨areaIndex (0,3,9),true,(185293/500000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 22, 24],⟨areaIndex (0,4,7),true,(363977/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 200, 36],⟨areaIndex (0,4,8),true,(3133/8000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 5, 179],⟨areaIndex (1,2,5),true,(6686/15625)⟩⟩, .regular ⟨.polynomial 45,[182, 177, 8],⟨areaIndex (2,4,8),true,(354161/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 178, 8],⟨areaIndex (2,5,8),true,(102191/250000)⟩⟩, .regular ⟨.polynomial 47,[176, 172, 10],⟨areaIndex (3,4,7),true,(354161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[163, 183, 74, 13, 4, 2, 169],⟨areaIndex (4,6,8),true,(188773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[163, 181, 33, 217, 7, 187, 173],⟨areaIndex (3,7,9),true,(26077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[163, 179, 6, 213, 74, 200, 21],⟨areaIndex (1,7,8),true,(63563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[162, 1, 207, 19, 229, 25, 204],⟨areaIndex (1,2,7),true,(39467/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(39467/250000)⟩, ⟨areaIndex (1,7,8),true,(63563/500000)⟩, ⟨areaIndex (3,7,9),true,(26077/200000)⟩,
   ⟨areaIndex (4,6,8),true,(188773/1000000)⟩, ⟨areaIndex (3,4,7),true,(354161/1000000)⟩, ⟨areaIndex (2,5,8),true,(102191/250000)⟩,
   ⟨areaIndex (2,4,8),true,(354161/1000000)⟩, ⟨areaIndex (1,2,5),true,(6686/15625)⟩, ⟨areaIndex (0,4,8),true,(3133/8000)⟩,
   ⟨areaIndex (0,4,7),true,(363977/1000000)⟩, ⟨areaIndex (0,3,9),true,(185293/500000)⟩, ⟨areaIndex (0,4,6),true,(11321/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[161, 3, 209, 11, 217, 215],⟨areaIndex (0,3,6),true,(136889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[162, 4, 210, 12, 77, 24, 2],⟨areaIndex (1,6,7),true,(78379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[162, 14, 210, 11, 225, 200],⟨areaIndex (1,7,9),true,(1167/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[162, 33, 212, 81, 233, 10, 27],⟨areaIndex (1,2,6),true,(219901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[163, 34, 213, 82, 227, 201, 26],⟨areaIndex (1,6,9),true,(135531/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[162, 122, 207, 5, 36, 33, 220],⟨areaIndex (0,7,8),true,(19139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[161, 193, 19, 2, 29, 195, 39],⟨areaIndex (4,6,7),true,(134127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[36, 191, 8, 7, 207, 26, 180],⟨areaIndex (4,5,7),true,(53697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[159, 10, 5, 210, 234, 7, 29],⟨areaIndex (0,6,7),true,(60239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[157, 190, 15, 200, 239, 238, 237],⟨areaIndex (0,1,8),true,(137599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[158, 191, 16, 201, 197, 65, 185],⟨areaIndex (5,6,8),true,(175653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[105, 190, 16, 202, 168, 166],⟨areaIndex (1,2,8),false,(616481/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(616481/1000000)⟩, ⟨areaIndex (5,6,8),true,(175653/1000000)⟩, ⟨areaIndex (0,1,8),true,(137599/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(60239/500000)⟩, ⟨areaIndex (4,5,7),true,(53697/500000)⟩, ⟨areaIndex (4,6,7),true,(134127/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19139/125000)⟩, ⟨areaIndex (1,6,9),true,(135531/500000)⟩, ⟨areaIndex (1,2,6),true,(219901/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1167/12500)⟩, ⟨areaIndex (1,6,7),true,(78379/500000)⟩, ⟨areaIndex (0,3,6),true,(136889/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[232, 6, 196],⟨areaIndex (0,2,8),true,(88183/200000)⟩⟩, .regular ⟨.polynomial 66,[24, 4, 6],⟨areaIndex (0,4,7),true,(73563/200000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 223, 17],⟨areaIndex (0,4,8),true,(394983/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 223, 185],⟨areaIndex (0,8,9),true,(42389/125000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 215, 34],⟨areaIndex (1,2,4),true,(468427/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 30, 204],⟨areaIndex (1,2,5),true,(216511/500000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 19, 202],⟨areaIndex (1,2,8),true,(188997/500000)⟩⟩, .regular ⟨.polynomial 54,[218, 17, 12],⟨areaIndex (1,4,7),true,(76777/200000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 17, 190],⟨areaIndex (1,8,9),true,(156743/500000)⟩⟩, .regular ⟨.polynomial 56,[99, 5, 231, 230, 180],⟨areaIndex (0,6,9),true,(7939/40000)⟩⟩,
   .regular ⟨.polynomial 68,[5, 206, 3, 211, 167],⟨areaIndex (1,2,7),true,(79189/500000)⟩⟩, .regular ⟨.polynomial 6,[252, 27, 240, 225, 176],⟨areaIndex (0,3,7),true,(73993/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(73993/500000)⟩, ⟨areaIndex (1,2,7),true,(79189/500000)⟩, ⟨areaIndex (0,6,9),true,(7939/40000)⟩,
   ⟨areaIndex (1,8,9),true,(156743/500000)⟩, ⟨areaIndex (1,4,7),true,(76777/200000)⟩, ⟨areaIndex (1,2,8),true,(188997/500000)⟩,
   ⟨areaIndex (1,2,5),true,(216511/500000)⟩, ⟨areaIndex (1,2,4),true,(468427/1000000)⟩, ⟨areaIndex (0,8,9),true,(42389/125000)⟩,
   ⟨areaIndex (0,4,8),true,(394983/1000000)⟩, ⟨areaIndex (0,4,7),true,(73563/200000)⟩, ⟨areaIndex (0,2,8),true,(88183/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 57,[245, 197, 238, 30, 185],⟨areaIndex (2,4,5),true,(151507/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 24, 200, 247, 212, 242, 189],⟨areaIndex (2,4,6),true,(31127/200000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 235, 31, 252, 7, 104, 175],⟨areaIndex (0,2,6),true,(206217/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 235, 19, 245, 216, 237, 187],⟨areaIndex (2,5,7),true,(125273/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[217, 164, 212, 232, 34, 230, 185],⟨areaIndex (4,7,8),true,(168343/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 165, 213, 232, 34, 231, 186],⟨areaIndex (5,7,8),true,(191141/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[244, 25, 163, 256, 240, 229, 190],⟨areaIndex (1,5,6),true,(60167/500000)⟩⟩, .regular ⟨.polynomial 59,[23, 221, 202, 225, 164, 148, 125],⟨areaIndex (4,7,9),true,(106671/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 240, 34],⟨areaIndex (0,3,9),true,(371371/1000000)⟩⟩, .regular ⟨.polynomial 42,[29, 232, 7],⟨areaIndex (1,2,4),true,(58567/125000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 3, 221],⟨areaIndex (1,2,5),true,(86647/200000)⟩⟩, .regular ⟨.polynomial 43,[12, 36, 219],⟨areaIndex (1,2,8),true,(47313/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(47313/125000)⟩, ⟨areaIndex (1,2,5),true,(86647/200000)⟩, ⟨areaIndex (1,2,4),true,(58567/125000)⟩,
   ⟨areaIndex (0,3,9),true,(371371/1000000)⟩, ⟨areaIndex (4,7,9),true,(106671/1000000)⟩, ⟨areaIndex (1,5,6),true,(60167/500000)⟩,
   ⟨areaIndex (5,7,8),true,(191141/1000000)⟩, ⟨areaIndex (4,7,8),true,(168343/1000000)⟩, ⟨areaIndex (2,5,7),true,(125273/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(206217/1000000)⟩, ⟨areaIndex (2,4,6),true,(31127/200000)⟩, ⟨areaIndex (2,4,5),true,(151507/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[225, 220, 7],⟨areaIndex (2,4,8),true,(354343/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 221, 7],⟨areaIndex (2,5,8),true,(204707/500000)⟩⟩,
   .regular ⟨.polynomial 47,[219, 215, 9],⟨areaIndex (3,4,7),true,(354343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[206, 226, 117, 12, 24, 2, 212],⟨areaIndex (4,6,8),true,(757/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[206, 224, 34, 260, 7, 230, 216],⟨areaIndex (3,7,9),true,(130491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[206, 222, 26, 256, 117, 243, 21],⟨areaIndex (1,7,8),true,(128001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[203, 2, 251, 53, 118, 22, 0],⟨areaIndex (1,6,7),true,(158231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[203, 11, 251, 29, 266, 241],⟨areaIndex (1,7,9),true,(93369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[203, 33, 253, 122, 274, 9, 8],⟨areaIndex (1,2,6),true,(22171/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[204, 34, 254, 123, 268, 242, 24],⟨areaIndex (1,6,9),true,(54343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[203, 163, 248, 23, 36, 33, 261],⟨areaIndex (0,7,8),true,(153323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[202, 234, 16, 2, 27, 236, 39],⟨areaIndex (4,6,7),true,(135323/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(135323/1000000)⟩, ⟨areaIndex (0,7,8),true,(153323/1000000)⟩, ⟨areaIndex (1,6,9),true,(54343/200000)⟩,
   ⟨areaIndex (1,2,6),true,(22171/100000)⟩, ⟨areaIndex (1,7,9),true,(93369/1000000)⟩, ⟨areaIndex (1,6,7),true,(158231/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(128001/1000000)⟩, ⟨areaIndex (3,7,9),true,(130491/1000000)⟩, ⟨areaIndex (4,6,8),true,(757/4000)⟩,
   ⟨areaIndex (3,4,7),true,(354343/1000000)⟩, ⟨areaIndex (2,5,8),true,(204707/500000)⟩, ⟨areaIndex (2,4,8),true,(354343/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[36, 232, 6, 25, 248, 23, 221],⟨areaIndex (4,5,7),true,(107527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[200, 8, 5, 251, 275, 48, 27],⟨areaIndex (0,6,7),true,(60269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[198, 231, 13, 241, 280, 279, 278],⟨areaIndex (0,1,8),true,(6881/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[199, 232, 14, 242, 238, 106, 226],⟨areaIndex (5,6,8),true,(35139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[146, 231, 14, 243, 209, 207],⟨areaIndex (1,2,8),false,(308221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[198, 24, 237, 242, 19, 17],⟨areaIndex (1,2,7),true,(79247/500000)⟩⟩,
   .regular ⟨.polynomial 50,[274, 7, 238],⟨areaIndex (0,2,8),true,(220563/500000)⟩⟩, .regular ⟨.polynomial 66,[66, 5, 7],⟨areaIndex (0,4,7),true,(369071/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[67, 265, 16],⟨areaIndex (0,4,8),true,(19773/50000)⟩⟩, .regular ⟨.polynomial 67,[12, 256, 31],⟨areaIndex (1,2,4),true,(94069/200000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 27, 245],⟨areaIndex (1,2,5),true,(108761/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 17, 243],⟨areaIndex (1,2,8),true,(75899/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(75899/200000)⟩, ⟨areaIndex (1,2,5),true,(108761/250000)⟩, ⟨areaIndex (1,2,4),true,(94069/200000)⟩,
   ⟨areaIndex (0,4,8),true,(19773/50000)⟩, ⟨areaIndex (0,4,7),true,(369071/1000000)⟩, ⟨areaIndex (0,2,8),true,(220563/500000)⟩,
   ⟨areaIndex (1,2,7),true,(79247/500000)⟩, ⟨areaIndex (1,2,8),false,(308221/500000)⟩, ⟨areaIndex (5,6,8),true,(35139/200000)⟩,
   ⟨areaIndex (0,1,8),true,(6881/50000)⟩, ⟨areaIndex (0,6,7),true,(60269/500000)⟩, ⟨areaIndex (4,5,7),true,(107527/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[259, 17, 12],⟨areaIndex (1,4,7),true,(193277/500000)⟩⟩, .regular ⟨.polynomial 55,[19, 17, 231],⟨areaIndex (1,8,9),true,(31437/100000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 246, 2, 251, 207],⟨areaIndex (1,2,7),true,(79509/500000)⟩⟩, .regular ⟨.polynomial 6,[292, 24, 280, 265, 216],⟨areaIndex (0,3,7),true,(18503/125000)⟩⟩,
   .regular ⟨.polynomial 57,[285, 237, 278, 27, 225],⟨areaIndex (2,4,5),true,(151537/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 64, 240, 287, 252, 282, 229],⟨areaIndex (2,4,6),true,(155639/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 275, 28, 292, 6, 144, 215],⟨areaIndex (0,2,6),true,(103471/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 275, 18, 285, 256, 277, 227],⟨areaIndex (2,5,7),true,(125317/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[257, 204, 252, 272, 31, 270, 225],⟨areaIndex (4,7,8),true,(168369/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 205, 253, 272, 31, 271, 226],⟨areaIndex (5,7,8),true,(4781/25000)⟩⟩,
   .regular ⟨.polynomial 64,[284, 24, 203, 296, 280, 269, 230],⟨areaIndex (1,5,6),true,(24081/200000)⟩⟩, .regular ⟨.polynomial 59,[22, 261, 242, 265, 204, 188, 165],⟨areaIndex (4,7,9),true,(26671/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(26671/250000)⟩, ⟨areaIndex (1,5,6),true,(24081/200000)⟩, ⟨areaIndex (5,7,8),true,(4781/25000)⟩,
   ⟨areaIndex (4,7,8),true,(168369/1000000)⟩, ⟨areaIndex (2,5,7),true,(125317/1000000)⟩, ⟨areaIndex (0,2,6),true,(103471/500000)⟩,
   ⟨areaIndex (2,4,6),true,(155639/1000000)⟩, ⟨areaIndex (2,4,5),true,(151537/1000000)⟩, ⟨areaIndex (0,3,7),true,(18503/125000)⟩,
   ⟨areaIndex (1,2,7),true,(79509/500000)⟩, ⟨areaIndex (1,8,9),true,(31437/100000)⟩, ⟨areaIndex (1,4,7),true,(193277/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[8, 280, 31],⟨areaIndex (0,3,9),true,(74303/200000)⟩⟩, .regular ⟨.polynomial 42,[28, 272, 7],⟨areaIndex (1,2,4),true,(470349/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[29, 3, 261],⟨areaIndex (1,2,5),true,(87023/200000)⟩⟩, .regular ⟨.polynomial 43,[12, 33, 259],⟨areaIndex (1,2,8),true,(380019/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[265, 260, 7],⟨areaIndex (2,4,8),true,(354369/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 261, 7],⟨areaIndex (2,5,8),true,(409557/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[259, 255, 9],⟨areaIndex (3,4,7),true,(354369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[246, 266, 157, 12, 22, 2, 252],⟨areaIndex (4,6,8),true,(94659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[246, 264, 33, 300, 7, 270, 256],⟨areaIndex (3,7,9),true,(13051/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[246, 262, 24, 296, 157, 283, 20],⟨areaIndex (1,7,8),true,(128307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[243, 2, 291, 93, 158, 21, 0],⟨areaIndex (1,6,7),true,(158747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[243, 11, 291, 27, 306, 281],⟨areaIndex (1,7,9),true,(23343/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(23343/250000)⟩, ⟨areaIndex (1,6,7),true,(158747/1000000)⟩, ⟨areaIndex (1,7,8),true,(128307/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(13051/100000)⟩, ⟨areaIndex (4,6,8),true,(94659/500000)⟩, ⟨areaIndex (3,4,7),true,(354369/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(409557/1000000)⟩, ⟨areaIndex (2,4,8),true,(354369/1000000)⟩, ⟨areaIndex (1,2,8),true,(380019/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(87023/200000)⟩, ⟨areaIndex (1,2,4),true,(470349/1000000)⟩, ⟨areaIndex (0,3,9),true,(74303/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[243, 32, 293, 162, 314, 9, 8],⟨areaIndex (1,2,6),true,(44481/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[244, 33, 294, 163, 308, 282, 23],⟨areaIndex (1,6,9),true,(67987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[243, 203, 288, 23, 35, 31, 301],⟨areaIndex (0,7,8),true,(76679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[242, 274, 16, 2, 26, 276, 38],⟨areaIndex (4,6,7),true,(5429/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[35, 272, 6, 25, 288, 23, 261],⟨areaIndex (4,5,7),true,(107563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[237, 270, 12, 280, 319, 318, 317],⟨areaIndex (0,1,8),true,(137623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[238, 271, 13, 281, 277, 145, 265],⟨areaIndex (5,6,8),true,(175701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[185, 270, 13, 282, 248, 246],⟨areaIndex (1,2,8),false,(616433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[237, 23, 276, 281, 18, 16],⟨areaIndex (1,2,7),true,(159117/1000000)⟩⟩, .regular ⟨.polynomial 50,[313, 6, 277],⟨areaIndex (0,2,8),true,(441161/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[105, 303, 14],⟨areaIndex (0,4,8),true,(49441/125000)⟩⟩, .regular ⟨.polynomial 52,[8, 303, 265],⟨areaIndex (0,8,9),true,(169679/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(169679/500000)⟩, ⟨areaIndex (0,4,8),true,(49441/125000)⟩, ⟨areaIndex (0,2,8),true,(441161/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(159117/1000000)⟩, ⟨areaIndex (1,2,8),false,(616433/1000000)⟩, ⟨areaIndex (5,6,8),true,(175701/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(137623/1000000)⟩, ⟨areaIndex (4,5,7),true,(107563/1000000)⟩, ⟨areaIndex (4,6,7),true,(5429/40000)⟩,
   ⟨areaIndex (0,7,8),true,(76679/500000)⟩, ⟨areaIndex (1,6,9),true,(67987/250000)⟩, ⟨areaIndex (1,2,6),true,(44481/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 67,[11, 295, 30],⟨areaIndex (1,2,4),true,(117761/250000)⟩⟩, .regular ⟨.polynomial 53,[12, 26, 284],⟨areaIndex (1,2,5),true,(43581/100000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 16, 282],⟨areaIndex (1,2,8),true,(47553/125000)⟩⟩, .regular ⟨.polynomial 54,[298, 16, 11],⟨areaIndex (1,4,7),true,(24217/62500)⟩⟩,
   .regular ⟨.polynomial 55,[18, 16, 270],⟨areaIndex (1,8,9),true,(314679/1000000)⟩⟩, .regular ⟨.polynomial 56,[179, 5, 311, 310, 260],⟨areaIndex (0,6,9),true,(9927/50000)⟩⟩,
   .regular ⟨.polynomial 68,[5, 286, 3, 291, 247],⟨areaIndex (1,2,7),true,(79661/500000)⟩⟩, .regular ⟨.polynomial 6,[332, 24, 320, 305, 256],⟨areaIndex (0,3,7),true,(14803/100000)⟩⟩,
   .regular ⟨.polynomial 57,[325, 277, 318, 27, 265],⟨areaIndex (2,4,5),true,(75771/500000)⟩⟩, .regular ⟨.polynomial 13,[0, 104, 280, 327, 292, 322, 269],⟨areaIndex (2,4,6),true,(3891/25000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 315, 28, 332, 7, 184, 255],⟨areaIndex (0,2,6),true,(207287/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 315, 18, 325, 296, 317, 267],⟨areaIndex (2,5,7),true,(125329/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(125329/1000000)⟩, ⟨areaIndex (0,2,6),true,(207287/1000000)⟩, ⟨areaIndex (2,4,6),true,(3891/25000)⟩,
   ⟨areaIndex (2,4,5),true,(75771/500000)⟩, ⟨areaIndex (0,3,7),true,(14803/100000)⟩, ⟨areaIndex (1,2,7),true,(79661/500000)⟩,
   ⟨areaIndex (0,6,9),true,(9927/50000)⟩, ⟨areaIndex (1,8,9),true,(314679/1000000)⟩, ⟨areaIndex (1,4,7),true,(24217/62500)⟩,
   ⟨areaIndex (1,2,8),true,(47553/125000)⟩, ⟨areaIndex (1,2,5),true,(43581/100000)⟩, ⟨areaIndex (1,2,4),true,(117761/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[297, 244, 292, 312, 31, 310, 265],⟨areaIndex (4,7,8),true,(42093/250000)⟩⟩, .regular ⟨.polynomial 20,[1, 245, 293, 312, 31, 311, 266],⟨areaIndex (5,7,8),true,(95631/500000)⟩⟩,
   .regular ⟨.polynomial 64,[324, 24, 243, 336, 320, 309, 270],⟨areaIndex (1,5,6),true,(120431/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 319, 30],⟨areaIndex (0,3,9),true,(18577/50000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 311, 6],⟨areaIndex (1,2,4),true,(94209/200000)⟩⟩, .regular ⟨.polynomial 65,[28, 2, 300],⟨areaIndex (1,2,5),true,(108959/250000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 32, 298],⟨areaIndex (1,2,8),true,(380629/1000000)⟩⟩, .regular ⟨.polynomial 45,[304, 299, 6],⟨areaIndex (2,4,8),true,(88593/250000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 300, 6],⟨areaIndex (2,5,8),true,(409591/1000000)⟩⟩, .regular ⟨.polynomial 47,[298, 294, 8],⟨areaIndex (3,4,7),true,(88593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[285, 305, 196, 11, 23, 2, 291],⟨areaIndex (4,6,8),true,(189327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[285, 303, 32, 339, 7, 309, 295],⟨areaIndex (3,7,9),true,(130513/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130513/1000000)⟩, ⟨areaIndex (4,6,8),true,(189327/1000000)⟩, ⟨areaIndex (3,4,7),true,(88593/250000)⟩,
   ⟨areaIndex (2,5,8),true,(409591/1000000)⟩, ⟨areaIndex (2,4,8),true,(88593/250000)⟩, ⟨areaIndex (1,2,8),true,(380629/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(108959/250000)⟩, ⟨areaIndex (1,2,4),true,(94209/200000)⟩, ⟨areaIndex (0,3,9),true,(18577/50000)⟩,
   ⟨areaIndex (1,5,6),true,(120431/1000000)⟩, ⟨areaIndex (5,7,8),true,(95631/500000)⟩, ⟨areaIndex (4,7,8),true,(42093/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[285, 301, 25, 335, 196, 322, 20],⟨areaIndex (1,7,8),true,(128413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[282, 2, 330, 132, 197, 21, 0],⟨areaIndex (1,6,7),true,(39731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[281, 31, 331, 200, 352, 8, 7],⟨areaIndex (1,2,6),true,(222679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[282, 32, 332, 201, 346, 320, 22],⟨areaIndex (1,6,9),true,(272029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[281, 241, 326, 21, 34, 30, 339],⟨areaIndex (0,7,8),true,(153363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[280, 312, 14, 2, 25, 314, 36],⟨areaIndex (4,6,7),true,(67931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[34, 310, 5, 23, 326, 21, 299],⟨areaIndex (4,5,7),true,(53787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[278, 7, 43, 329, 353, 126, 25],⟨areaIndex (0,6,7),true,(120551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[276, 309, 12, 319, 315, 183, 303],⟨areaIndex (5,6,8),true,(87851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[223, 308, 12, 320, 286, 284],⟨areaIndex (1,2,8),false,(616431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[275, 21, 314, 319, 17, 15],⟨areaIndex (1,2,7),true,(159361/1000000)⟩⟩, .regular ⟨.polynomial 51,[142, 340, 12],⟨areaIndex (0,4,8),true,(395537/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(395537/1000000)⟩, ⟨areaIndex (1,2,7),true,(159361/1000000)⟩, ⟨areaIndex (1,2,8),false,(616431/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(87851/500000)⟩, ⟨areaIndex (0,6,7),true,(120551/1000000)⟩, ⟨areaIndex (4,5,7),true,(53787/500000)⟩,
   ⟨areaIndex (4,6,7),true,(67931/500000)⟩, ⟨areaIndex (0,7,8),true,(153363/1000000)⟩, ⟨areaIndex (1,6,9),true,(272029/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(222679/1000000)⟩, ⟨areaIndex (1,6,7),true,(39731/250000)⟩, ⟨areaIndex (1,7,8),true,(128413/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 69,[291, 341, 3],⟨areaIndex (0,5,6),false,(322537/1000000)⟩⟩, .regular ⟨.polynomial 67,[10, 332, 27],⟨areaIndex (1,2,4),true,(471319/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 23, 321],⟨areaIndex (1,2,5),true,(43611/100000)⟩⟩, .regular ⟨.polynomial 1,[4, 14, 319],⟨areaIndex (1,2,8),true,(190387/500000)⟩⟩,
   .regular ⟨.polynomial 54,[335, 14, 10],⟨areaIndex (1,4,7),true,(193893/500000)⟩⟩, .regular ⟨.polynomial 55,[16, 53, 307],⟨areaIndex (1,8,9),true,(62957/200000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 322, 2, 327, 283],⟨areaIndex (1,2,7),true,(159439/1000000)⟩⟩, .regular ⟨.polynomial 6,[368, 21, 356, 341, 292],⟨areaIndex (0,3,7),true,(148031/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 349, 23, 366, 4, 218, 289],⟨areaIndex (0,2,6),true,(41483/200000)⟩⟩, .regular ⟨.polynomial 18,[36, 349, 14, 359, 330, 351, 301],⟨areaIndex (2,5,7),true,(31333/250000)⟩⟩,
   .regular ⟨.polynomial 19,[331, 278, 326, 346, 26, 344, 299],⟨areaIndex (4,7,8),true,(168373/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 279, 327, 346, 26, 345, 300],⟨areaIndex (5,7,8),true,(47817/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(47817/250000)⟩, ⟨areaIndex (4,7,8),true,(168373/1000000)⟩, ⟨areaIndex (2,5,7),true,(31333/250000)⟩,
   ⟨areaIndex (0,2,6),true,(41483/200000)⟩, ⟨areaIndex (0,3,7),true,(148031/1000000)⟩, ⟨areaIndex (1,2,7),true,(159439/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(62957/200000)⟩, ⟨areaIndex (1,4,7),true,(193893/500000)⟩, ⟨areaIndex (1,2,8),true,(190387/500000)⟩,
   ⟨areaIndex (1,2,5),true,(43611/100000)⟩, ⟨areaIndex (1,2,4),true,(471319/1000000)⟩, ⟨areaIndex (0,5,6),false,(322537/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 64,[358, 20, 277, 370, 354, 343, 304],⟨areaIndex (1,5,6),true,(3011/25000)⟩⟩, .regular ⟨.polynomial 37,[5, 353, 25],⟨areaIndex (0,3,9),true,(46443/125000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 1, 333],⟨areaIndex (1,2,5),true,(436119/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 26, 331],⟨areaIndex (1,2,8),true,(95213/250000)⟩⟩,
   .regular ⟨.polynomial 45,[337, 332, 5],⟨areaIndex (2,4,8),true,(354373/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 333, 5],⟨areaIndex (2,5,8),true,(256/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[317, 337, 228, 9, 18, 1, 323],⟨areaIndex (4,6,8),true,(189329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[317, 335, 26, 371, 5, 341, 327],⟨areaIndex (3,7,9),true,(65257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[317, 333, 20, 367, 228, 354, 15],⟨areaIndex (1,7,8),true,(128449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[314, 2, 362, 164, 229, 16, 0],⟨areaIndex (1,6,7),true,(31797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[313, 25, 363, 232, 384, 7, 6],⟨areaIndex (1,2,6),true,(111391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[314, 26, 364, 233, 378, 352, 17],⟨areaIndex (1,6,9),true,(272057/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(272057/1000000)⟩, ⟨areaIndex (1,2,6),true,(111391/500000)⟩, ⟨areaIndex (1,6,7),true,(31797/200000)⟩,
   ⟨areaIndex (1,7,8),true,(128449/1000000)⟩, ⟨areaIndex (3,7,9),true,(65257/500000)⟩, ⟨areaIndex (4,6,8),true,(189329/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(256/625)⟩, ⟨areaIndex (2,4,8),true,(354373/1000000)⟩, ⟨areaIndex (1,2,8),true,(95213/250000)⟩,
   ⟨areaIndex (1,2,5),true,(436119/1000000)⟩, ⟨areaIndex (0,3,9),true,(46443/125000)⟩, ⟨areaIndex (1,5,6),true,(3011/25000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[311, 343, 11, 1, 19, 345, 29],⟨areaIndex (4,6,7),true,(33977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 341, 4, 18, 357, 52, 330],⟨areaIndex (4,5,7),true,(53789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[252, 337, 8, 349, 315, 313],⟨areaIndex (1,2,8),false,(61643/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[304, 16, 343, 348, 25, 11],⟨areaIndex (1,2,7),true,(79727/500000)⟩⟩,
   .regular ⟨.polynomial 70,[20, 368, 8],⟨areaIndex (0,3,9),true,(74309/200000)⟩⟩, .regular ⟨.polynomial 51,[172, 370, 10],⟨areaIndex (0,4,8),true,(395539/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 361, 56],⟨areaIndex (1,2,4),true,(235711/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 10, 347],⟨areaIndex (1,2,8),true,(380903/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[363, 10, 7],⟨areaIndex (1,4,7),true,(387893/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 81, 335],⟨areaIndex (1,8,9),true,(314821/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[3, 350, 2, 355, 311],⟨areaIndex (1,2,7),true,(159483/1000000)⟩⟩, .regular ⟨.polynomial 57,[388, 340, 381, 18, 328],⟨areaIndex (2,4,5),true,(151543/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(151543/1000000)⟩, ⟨areaIndex (1,2,7),true,(159483/1000000)⟩, ⟨areaIndex (1,8,9),true,(314821/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(387893/1000000)⟩, ⟨areaIndex (1,2,8),true,(380903/1000000)⟩, ⟨areaIndex (1,2,4),true,(235711/500000)⟩,
   ⟨areaIndex (0,4,8),true,(395539/1000000)⟩, ⟨areaIndex (0,3,9),true,(74309/200000)⟩, ⟨areaIndex (1,2,7),true,(79727/500000)⟩,
   ⟨areaIndex (1,2,8),false,(61643/100000)⟩, ⟨areaIndex (4,5,7),true,(53789/500000)⟩, ⟨areaIndex (4,6,7),true,(33977/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[382, 12, 301, 394, 378, 367, 328],⟨areaIndex (1,5,6),true,(120443/1000000)⟩⟩, .regular ⟨.polynomial 65,[14, 0, 356],⟨areaIndex (1,2,5),true,(17449/40000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 17, 354],⟨areaIndex (1,2,8),true,(95233/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[336, 352, 9, 386, 247, 373, 6],⟨areaIndex (1,7,8),true,(128461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[333, 21, 381, 183, 248, 7, 0],⟨areaIndex (1,6,7),true,(79503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[332, 44, 382, 251, 403, 3, 2],⟨areaIndex (1,2,6),true,(11141/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[333, 45, 383, 252, 397, 371, 8],⟨areaIndex (1,6,9),true,(272067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[330, 362, 6, 1, 10, 364, 17],⟨areaIndex (4,6,7),true,(33981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[17, 360, 4, 9, 376, 8, 349],⟨areaIndex (4,5,7),true,(107579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[322, 34, 361, 366, 14, 6],⟨areaIndex (1,2,7),true,(2492/15625)⟩⟩,
   .regular ⟨.polynomial 67,[4, 377, 72],⟨areaIndex (1,2,4),true,(23573/50000)⟩⟩, .regular ⟨.polynomial 1,[1, 7, 363],⟨areaIndex (1,2,8),true,(380949/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(380949/1000000)⟩, ⟨areaIndex (1,2,4),true,(23573/50000)⟩, ⟨areaIndex (1,2,7),true,(2492/15625)⟩,
   ⟨areaIndex (4,5,7),true,(107579/1000000)⟩, ⟨areaIndex (4,6,7),true,(33981/250000)⟩, ⟨areaIndex (1,6,9),true,(272067/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(11141/50000)⟩, ⟨areaIndex (1,6,7),true,(79503/500000)⟩, ⟨areaIndex (1,7,8),true,(128461/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(95233/250000)⟩, ⟨areaIndex (1,2,5),true,(17449/40000)⟩, ⟨areaIndex (1,5,6),true,(120443/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[379, 7, 4],⟨areaIndex (1,4,7),true,(38793/100000)⟩⟩, .regular ⟨.polynomial 68,[2, 365, 1, 370, 326],⟨areaIndex (1,2,7),true,(79749/500000)⟩⟩,
   .regular ⟨.polynomial 64,[396, 7, 315, 408, 392, 381, 342],⟨areaIndex (1,5,6),true,(30111/250000)⟩⟩, .regular ⟨.polynomial 65,[9, 0, 370],⟨areaIndex (1,2,5),true,(54533/125000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 12, 368],⟨areaIndex (1,2,8),true,(380959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[350, 366, 23, 400, 261, 387, 4],⟨areaIndex (1,7,8),true,(25693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[347, 35, 395, 197, 262, 5, 0],⟨areaIndex (1,6,7),true,(159013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[346, 58, 396, 265, 417, 3, 2],⟨areaIndex (1,2,6),true,(222833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[343, 375, 5, 0, 7, 377, 11],⟨areaIndex (4,6,7),true,(135929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[334, 46, 373, 378, 10, 4],⟨areaIndex (1,2,7),true,(319/2000)⟩⟩,
   .regular ⟨.polynomial 67,[2, 389, 84],⟨areaIndex (1,2,4),true,(471473/1000000)⟩⟩, .regular ⟨.polynomial 53,[3, 8, 378],⟨areaIndex (1,2,5),true,(436277/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(436277/1000000)⟩, ⟨areaIndex (1,2,4),true,(471473/1000000)⟩, ⟨areaIndex (1,2,7),true,(319/2000)⟩,
   ⟨areaIndex (4,6,7),true,(135929/1000000)⟩, ⟨areaIndex (1,2,6),true,(222833/1000000)⟩, ⟨areaIndex (1,6,7),true,(159013/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25693/200000)⟩, ⟨areaIndex (1,2,8),true,(380959/1000000)⟩, ⟨areaIndex (1,2,5),true,(54533/125000)⟩,
   ⟨areaIndex (1,5,6),true,(30111/250000)⟩, ⟨areaIndex (1,2,7),true,(79749/500000)⟩, ⟨areaIndex (1,4,7),true,(38793/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 1,[2, 6, 376],⟨areaIndex (1,2,8),true,(76193/200000)⟩⟩, .regular ⟨.polynomial 54,[392, 6, 4],⟨areaIndex (1,4,7),true,(193971/500000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 110, 364],⟨areaIndex (1,8,9),true,(314837/1000000)⟩⟩, .regular ⟨.polynomial 68,[4, 379, 2, 384, 340],⟨areaIndex (1,2,7),true,(9969/62500)⟩⟩,
   .regular ⟨.polynomial 43,[0, 10, 380],⟨areaIndex (1,2,8),true,(380969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[362, 378, 35, 412, 273, 399, 3],⟨areaIndex (1,7,8),true,(128467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,3,9, true⟩,[360, 9, 70, 209, 37, 378, 46],⟨areaIndex (3,6,9),true,(220841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[358, 70, 408, 277, 429, 7, 2],⟨areaIndex (1,2,6),true,(111419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,9, false⟩,[359, 71, 409, 278, 423, 397, 5],⟨areaIndex (1,6,9),true,(272071/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(272071/1000000)⟩, ⟨areaIndex (1,2,6),true,(111419/500000)⟩, ⟨areaIndex (3,6,9),true,(220841/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(128467/1000000)⟩, ⟨areaIndex (1,2,8),true,(380969/1000000)⟩, ⟨areaIndex (1,2,7),true,(9969/62500)⟩,
   ⟨areaIndex (1,8,9),true,(314837/1000000)⟩, ⟨areaIndex (1,4,7),true,(193971/500000)⟩, ⟨areaIndex (1,2,8),true,(76193/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(74309/200000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(77857/500000)⟩, ⟨areaIndex (0,5,6),false,(322537/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(363549/500000)⟩,
   ⟨areaIndex (1,2,6),true,(111419/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,6,9),true,(272071/1000000)⟩, ⟨areaIndex (1,7,8),true,(128467/1000000)⟩, ⟨areaIndex (2,4,8),true,(354373/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(15109/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(220841/1000000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhllStage0
