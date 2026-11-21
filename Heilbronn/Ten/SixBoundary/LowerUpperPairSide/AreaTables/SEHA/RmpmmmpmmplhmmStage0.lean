module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLHmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((95517/250000),(117543/200000)), ((150501/1000000),(43931/125000)), ((679773/1000000),(11009/12500)), ((638027/1000000),(907/1000)), ((2503/15625),(78551/200000)), ((83511/100000),(1)), ((111727/500000),(129943/250000)), ((31839/250000),(333007/1000000)), ((373161/500000),(34559/40000)), ((332527/1000000),(163073/250000)), ((49743/200000),(62283/125000)), ((67341/125000),(95833/125000)), ((41767/50000),(1)), ((31839/250000),(222423/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,2,6) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (0,6,9) true, Bracket.fact (1,5,6) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,7,8) true, Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(29286742127/50000000000)⟩, ⟨areaIndex (3,4,9),false,(20939520261/31250000000)⟩, ⟨areaIndex (3,4,5),false,(48459066733/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(311310649979/500000000000)⟩, ⟨areaIndex (2,4,7),false,(130780132413/250000000000)⟩, ⟨areaIndex (2,4,5),false,(9464310977/20000000000)⟩,
   ⟨areaIndex (2,3,5),false,(936781111/1000000000)⟩, ⟨areaIndex (2,3,4),false,(791486967/1000000000)⟩, ⟨areaIndex (1,5,9),false,(458224383923/500000000000)⟩,
   ⟨areaIndex (1,5,7),false,(202911149573/250000000000)⟩, ⟨areaIndex (1,4,9),false,(212066198251/250000000000)⟩, ⟨areaIndex (1,4,7),false,(710251480843/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(78551/200000)⟩, ⟨areaIndex (1,3,5),false,(986003407/1000000000)⟩, ⟨areaIndex (1,3,4),false,(843315880343/1000000000000)⟩,
   ⟨areaIndex (1,2,9),false,(162417500637/500000000000)⟩, ⟨areaIndex (1,2,5),false,(730219/1000000)⟩, ⟨areaIndex (1,2,4),false,(730219/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(662308633/1000000000)⟩, ⟨areaIndex (0,5,9),false,(154483/250000)⟩, ⟨areaIndex (0,4,9),false,(17949285289/25000000000)⟩,
   ⟨areaIndex (0,4,7),false,(110667055031/200000000000)⟩, ⟨areaIndex (0,3,5),false,(154483/250000)⟩, ⟨areaIndex (0,3,4),false,(9014522123/15625000000)⟩,
   ⟨areaIndex (0,2,4),false,(34714209419/50000000000)⟩, ⟨areaIndex (0,2,3),false,(2172289213/2500000000)⟩, ⟨areaIndex (0,1,7),false,(530466524621/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(85832131917/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(288322893999/1000000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(86122969011/200000000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(15859405101/100000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(95730696727/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(4367077091/40000000000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(56466885227/200000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(11475368793/40000000000)⟩, ⟨areaIndex (0,2,7),true,(21387545887/100000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(74881490517/200000000000)⟩, ⟨areaIndex (0,2,3),true,(556062017307/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(370636029/3125000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(38550905247/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(420590085459/1000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (29286742127/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (20939520261/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (48459066733/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (311310649979/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (130780132413/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (9464310977/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (936781111/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (791486967/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (458224383923/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (202911149573/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (212066198251/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (710251480843/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986003407/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (843315880343/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (162417500637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (730219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (730219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (662308633/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (154483/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (17949285289/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (110667055031/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (154483/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (9014522123/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (34714209419/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2172289213/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (530466524621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (85832131917/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (288322893999/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (86122969011/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (15859405101/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (95730696727/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (4367077091/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (56466885227/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (11475368793/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (21387545887/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (74881490517/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (556062017307/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (370636029/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (38550905247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (420590085459/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,6,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,4,5,6,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 2 1 4 6 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 1 2 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 1 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 3 2 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 6 1 2 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 6 1 2 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 6 1 2 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 8 1 3 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 4 0 2 3 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 4 0 3 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 4 5 7 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 9 2 4 6 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 3 1 4 7 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 6 0 1 5 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 6 1 4 7 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 8 1 4 7 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 3 4 1 5 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 5 8 1 4 7 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 0 2 3 4

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 8 9 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,2,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,6,7)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,1,6,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,5,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,2,3,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,5,6)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,3,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,6,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,5,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,4,7,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((-1),[(1,4,7),(0,1,7)]), ((105741/100000),[(1,4,7)]), ((-105741/100000),[(0,4,7)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 7 4 5 0 1 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-105741/100000),[(1,2,4)]), ((105741/100000),[(1,2,7)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 2 9 7 4 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((-1),[(1,4,7),(1,2,4)]), ((105741/100000),[(1,4,7)]), ((-105741/100000),[(2,4,7)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 2 9 7 4 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((105741/100000),[(2,5,9)]), ((-105741/100000),[(2,4,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 2 9 3 4 5 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((1),[(0,1,2),(1,2,8)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((1),[(1,2,4),(0,1,2)]), ((-20164/15625),[(1,2,4)]), ((20164/15625),[(0,2,4)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms66 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms67 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (0,1,2) 6

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,3,4) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,5,7) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (2,3,4) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,5,9) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨1,0,2,5,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨7,2,3,5,6⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 6 1 2 3 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 6 1 2 5 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 0 8 1 3 4 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 1 7 0 2 4 6

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 1 7 4 5 6 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 2 5 1 4 7 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 3 7 0 1 2 4

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 4 7 0 1 3 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 4 8 0 1 5 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 5 8 2 3 4 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 7 9 2 3 4 5

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,1,3,6)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (0,3,5,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,4,7,8)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (1,2,4,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (2,3,5,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (2,3,7,8)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (0,3,5) 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (1,3,5) 6

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (1,5,9) 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .fan (2,3,5) 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (3,8,9) 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨1,2,4,6,7⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 1 4 2 5 7 9

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 2 4 0 1 5 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 2 7 0 1 3 5

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (0,2,3,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (1,2,4,9)

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (1,3,4,7)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (1,3,5,6)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (1,5,8,9)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .fan (1,4,9) 8

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨1,2,4,7,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨1,4,6,7,9⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 2 4 0 1 3 5

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .fan (1,2,5) 6

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .fan (2,3,8) 7

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .six 3 8 0 1 2 5

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 4 8 0 1 3 5

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .affine (2,3,5,8)

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .affine (1,4,7,9)

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .fan (1,4,7) 6

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .plucker ⟨6,1,4,5,7⟩

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .affine (1,3,5,8)

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .affine (1,4,5,7)

def clause132 : Clause := [(relation132.index facts false).getD []]

def terms133 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause133 : Clause := [(terms133.index facts).getD []]

theorem clause133_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause133).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms133 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms133,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation134 : Relation := .plucker ⟨1,4,5,7,9⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .fan (2,3,5) 8

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .six 1 4 2 5 7 8

def clause138 : Clause := [(relation138.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   clause133_holds S hs,
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 57, 45],⟨areaIndex (1,2,3),true,(36897/125000)⟩⟩, .regular ⟨.polynomial 0,[19, 58, 46],⟨areaIndex (1,2,7),false,(476309/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 54, 43],⟨areaIndex (1,2,8),false,(544219/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 36, 33],⟨areaIndex (3,4,7),false,(96813/200000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 58, 67, 62, 18],⟨areaIndex (1,2,6),true,(21817/200000)⟩⟩, .regular ⟨.polynomial 4,[68, 61, 66, 65, 15],⟨areaIndex (1,2,3),true,(76087/250000)⟩⟩,
   .regular ⟨.polynomial 5,[69, 55, 21, 18, 16],⟨areaIndex (1,2,5),true,(417387/1000000)⟩⟩, .regular ⟨.polynomial 6,[65, 58, 63, 61, 21],⟨areaIndex (1,6,9),true,(107301/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[63, 56, 62, 58, 19],⟨areaIndex (1,5,6),true,(55819/500000)⟩⟩, .regular ⟨.polynomial 8,[84, 4, 83, 72, 36],⟨areaIndex (2,4,6),true,(122779/500000)⟩⟩,
   .regular ⟨.polynomial 9,[73, 53, 71, 57, 28],⟨areaIndex (2,4,9),true,(39479/250000)⟩⟩, .regular ⟨.polynomial 10,[92, 56, 87, 68, 29],⟨areaIndex (0,3,7),true,(137139/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(137139/1000000)⟩, ⟨areaIndex (2,4,9),true,(39479/250000)⟩, ⟨areaIndex (2,4,6),true,(122779/500000)⟩,
   ⟨areaIndex (1,5,6),true,(55819/500000)⟩, ⟨areaIndex (1,6,9),true,(107301/1000000)⟩, ⟨areaIndex (1,2,5),true,(417387/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(76087/250000)⟩, ⟨areaIndex (1,2,6),true,(21817/200000)⟩, ⟨areaIndex (3,4,7),false,(96813/200000)⟩,
   ⟨areaIndex (1,2,8),false,(544219/1000000)⟩, ⟨areaIndex (1,2,7),false,(476309/1000000)⟩, ⟨areaIndex (1,2,3),true,(36897/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 57, 69, 59, 30],⟨areaIndex (3,4,7),true,(39479/250000)⟩⟩, .regular ⟨.polynomial 12,[72, 58, 70, 59, 31],⟨areaIndex (3,5,7),true,(51247/250000)⟩⟩,
   .regular ⟨.polynomial 13,[89, 44, 82, 3, 34],⟨areaIndex (2,4,7),true,(27649/250000)⟩⟩, .regular ⟨.polynomial 14,[68, 56, 67, 0, 32],⟨areaIndex (4,7,8),true,(12809/125000)⟩⟩,
   .regular ⟨.polynomial 15,[79, 46, 69, 5, 26],⟨areaIndex (2,4,7),true,(51321/250000)⟩⟩, .regular ⟨.polynomial 16,[72, 4, 70, 53, 31],⟨areaIndex (4,5,7),true,(106231/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 47, 67, 58, 21],⟨areaIndex (1,5,8),true,(83003/500000)⟩⟩, .regular ⟨.polynomial 18,[76, 2, 72, 64, 15],⟨areaIndex (1,2,7),true,(172773/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 3, 73, 65, 18],⟨areaIndex (3,4,7),true,(87793/500000)⟩⟩, .regular ⟨.polynomial 19,[1, 51, 74, 58, 25],⟨areaIndex (1,7,9),true,(77047/500000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 52, 0, 4, 33],⟨areaIndex (5,7,9),true,(113919/1000000)⟩⟩, .regular ⟨.polynomial 21,[77, 96, 71, 98, 76, 97, 50],⟨areaIndex (4,6,7),true,(277873/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(277873/1000000)⟩, ⟨areaIndex (5,7,9),true,(113919/1000000)⟩, ⟨areaIndex (1,7,9),true,(77047/500000)⟩,
   ⟨areaIndex (3,4,7),true,(87793/500000)⟩, ⟨areaIndex (1,2,7),true,(172773/1000000)⟩, ⟨areaIndex (1,5,8),true,(83003/500000)⟩,
   ⟨areaIndex (4,5,7),true,(106231/1000000)⟩, ⟨areaIndex (2,4,7),true,(51321/250000)⟩, ⟨areaIndex (4,7,8),true,(12809/125000)⟩,
   ⟨areaIndex (2,4,7),true,(27649/250000)⟩, ⟨areaIndex (3,5,7),true,(51247/250000)⟩, ⟨areaIndex (3,4,7),true,(39479/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[87, 95, 65, 105, 76, 100, 47],⟨areaIndex (1,2,8),true,(134653/500000)⟩⟩, .regular ⟨.polynomial 23,[78, 96, 9, 106, 77, 13, 48],⟨areaIndex (1,7,8),true,(208681/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 96, 55, 102, 65, 97, 48],⟨areaIndex (2,8,9),true,(41917/250000)⟩⟩, .regular ⟨.polynomial 25,[90, 93, 69, 105, 82, 101, 43],⟨areaIndex (0,4,6),true,(72059/500000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 106, 81, 102, 8, 0, 45],⟨areaIndex (0,6,7),true,(14863/100000)⟩⟩, .regular ⟨.polynomial 27,[68, 107, 78, 103, 90, 95, 45],⟨areaIndex (0,6,9),true,(33941/250000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 107, 83, 101, 87, 97, 44],⟨areaIndex (0,7,8),true,(111483/1000000)⟩⟩, .regular ⟨.polynomial 29,[107, 83, 75, 111, 102, 94, 45],⟨areaIndex (0,2,8),true,(11911/62500)⟩⟩,
   .regular ⟨.polynomial 30,[103, 83, 64, 112, 102, 84, 46],⟨areaIndex (0,8,9),true,(158317/1000000)⟩⟩, .regular ⟨.polynomial 31,[61, 88, 62, 86, 10, 85, 43],⟨areaIndex (5,7,8),true,(26491/250000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 12, 10, 95, 17, 26, 44],⟨areaIndex (2,6,7),true,(101039/1000000)⟩⟩, .regular ⟨.polynomial 33,[88, 78, 65, 29, 86, 80, 42],⟨areaIndex (1,7,9),true,(198851/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(198851/1000000)⟩, ⟨areaIndex (2,6,7),true,(101039/1000000)⟩, ⟨areaIndex (5,7,8),true,(26491/250000)⟩,
   ⟨areaIndex (0,8,9),true,(158317/1000000)⟩, ⟨areaIndex (0,2,8),true,(11911/62500)⟩, ⟨areaIndex (0,7,8),true,(111483/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(33941/250000)⟩, ⟨areaIndex (0,6,7),true,(14863/100000)⟩, ⟨areaIndex (0,4,6),true,(72059/500000)⟩,
   ⟨areaIndex (2,8,9),true,(41917/250000)⟩, ⟨areaIndex (1,7,8),true,(208681/1000000)⟩, ⟨areaIndex (1,2,8),true,(134653/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[115, 1, 86, 110, 101, 31, 62],⟨areaIndex (2,5,6),true,(196757/1000000)⟩⟩, .regular ⟨.polynomial 35,[90, 75, 67, 32, 1, 27, 47],⟨areaIndex (2,6,7),true,(14561/100000)⟩⟩,
   .regular ⟨.polynomial 36,[91, 11, 68, 13, 2, 79, 48],⟨areaIndex (2,7,8),true,(94251/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 99, 13, 75, 20, 18, 48],⟨areaIndex (3,4,8),true,(37607/250000)⟩⟩,
   .regular ⟨.polynomial 38,[93, 69, 70, 21, 4, 71, 50],⟨areaIndex (5,7,8),true,(14511/125000)⟩⟩, .regular ⟨.polynomial 39,[117, 71, 113, 78, 116, 74, 48],⟨areaIndex (0,7,9),true,(143039/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[89, 71, 78, 15, 84, 74, 48],⟨areaIndex (4,8,9),true,(142489/1000000)⟩⟩, .regular ⟨.polynomial 41,[121, 117, 38],⟨areaIndex (0,1,2),true,(59017/200000)⟩⟩,
   .regular ⟨.polynomial 42,[122, 15, 92],⟨areaIndex (0,1,7),true,(33463/100000)⟩⟩, .regular ⟨.polynomial 43,[123, 15, 37],⟨areaIndex (0,1,9),true,(67213/200000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 113, 6],⟨areaIndex (0,3,4),true,(84107/250000)⟩⟩, .regular ⟨.polynomial 45,[35, 5, 80],⟨areaIndex (0,3,9),true,(186589/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(186589/500000)⟩, ⟨areaIndex (0,3,4),true,(84107/250000)⟩, ⟨areaIndex (0,1,9),true,(67213/200000)⟩,
   ⟨areaIndex (0,1,7),true,(33463/100000)⟩, ⟨areaIndex (0,1,2),true,(59017/200000)⟩, ⟨areaIndex (4,8,9),true,(142489/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(143039/1000000)⟩, ⟨areaIndex (5,7,8),true,(14511/125000)⟩, ⟨areaIndex (3,4,8),true,(37607/250000)⟩,
   ⟨areaIndex (2,7,8),true,(94251/500000)⟩, ⟨areaIndex (2,6,7),true,(14561/100000)⟩, ⟨areaIndex (2,5,6),true,(196757/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[115, 15, 5],⟨areaIndex (0,4,9),true,(196903/500000)⟩⟩, .regular ⟨.polynomial 47,[113, 18, 8],⟨areaIndex (0,5,7),true,(320571/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[114, 17, 79],⟨areaIndex (0,5,9),true,(344317/1000000)⟩⟩, .regular ⟨.polynomial 49,[31, 108, 96],⟨areaIndex (1,2,3),true,(358773/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[47, 43, 15],⟨areaIndex (1,2,5),true,(10437/25000)⟩⟩, .regular ⟨.polynomial 51,[110, 17, 86],⟨areaIndex (1,3,9),true,(384851/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[99, 37, 33],⟨areaIndex (2,3,4),true,(47387/100000)⟩⟩, .regular ⟨.polynomial 53,[100, 17, 90],⟨areaIndex (2,3,6),true,(33161/100000)⟩⟩,
   .regular ⟨.polynomial 54,[96, 17, 15],⟨areaIndex (2,5,7),true,(39759/100000)⟩⟩, .regular ⟨.polynomial 55,[97, 30, 86],⟨areaIndex (2,5,9),true,(88417/250000)⟩⟩,
   .regular ⟨.polynomial 56,[37, 91, 88],⟨areaIndex (3,4,9),true,(180793/500000)⟩⟩, .support 57 ⟨areaIndex (1,4,7), areaIndex (0,1,7), areaIndex (0,4,7), (105741/100000)⟩ [112, 85] ⟨areaIndex (0,4,7),true,(345843/1000000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(345843/1000000)⟩, ⟨areaIndex (3,4,9),true,(180793/500000)⟩, ⟨areaIndex (2,5,9),true,(88417/250000)⟩,
   ⟨areaIndex (2,5,7),true,(39759/100000)⟩, ⟨areaIndex (2,3,6),true,(33161/100000)⟩, ⟨areaIndex (2,3,4),true,(47387/100000)⟩,
   ⟨areaIndex (1,3,9),true,(384851/1000000)⟩, ⟨areaIndex (1,2,5),true,(10437/25000)⟩, ⟨areaIndex (1,2,3),true,(358773/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(344317/1000000)⟩, ⟨areaIndex (0,5,7),true,(320571/1000000)⟩, ⟨areaIndex (0,4,9),true,(196903/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 58 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (105741/100000)⟩ [123, 71] ⟨areaIndex (1,2,7),true,(227847/1000000)⟩, .support 59 ⟨areaIndex (1,4,7), areaIndex (1,2,4), areaIndex (2,4,7), (105741/100000)⟩ [114, 78] ⟨areaIndex (2,4,7),true,(107371/500000)⟩,
   .support 60 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (105741/100000)⟩ [4, 67] ⟨areaIndex (2,4,9),true,(195393/1000000)⟩, .support 61 ⟨areaIndex (0,1,2), areaIndex (1,2,8), areaIndex (0,1,8), (1023/1000)⟩ [19, 60] ⟨areaIndex (0,1,8),true,(17263/125000)⟩,
   .support 62 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [5, 64] ⟨areaIndex (3,4,8),true,(77277/500000)⟩, .regular ⟨.polynomial 63,[101],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 64,[108],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[94, 62, 141, 145, 20, 127, 12],⟨areaIndex (3,4,6),true,(221849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[95, 63, 142, 146, 137, 123, 110],⟨areaIndex (4,5,6),true,(461/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[96, 64, 143, 147, 9, 122, 7],⟨areaIndex (4,6,7),true,(351921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,9, true⟩,[97, 65, 144, 148, 21, 121, 7],⟨areaIndex (4,6,9),true,(2831/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[98, 66, 145, 149, 21, 121, 14],⟨areaIndex (5,6,7),true,(52273/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(52273/125000)⟩, ⟨areaIndex (4,6,9),true,(2831/8000)⟩, ⟨areaIndex (4,6,7),true,(351921/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(461/3125)⟩, ⟨areaIndex (3,4,6),true,(221849/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,8),true,(77277/500000)⟩, ⟨areaIndex (0,1,8),true,(17263/125000)⟩,
   ⟨areaIndex (2,4,9),true,(195393/1000000)⟩, ⟨areaIndex (2,4,7),true,(107371/500000)⟩, ⟨areaIndex (1,2,7),true,(227847/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[99, 67, 146, 150, 21, 121, 14],⟨areaIndex (5,6,9),true,(10553/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[98, 118, 61, 146, 142, 115, 109],⟨areaIndex (4,5,7),true,(24471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[97, 9, 141, 145, 30, 22, 137],⟨areaIndex (1,2,8),true,(73931/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[98, 10, 142, 146, 30, 132, 128],⟨areaIndex (1,7,8),true,(25461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[99, 11, 143, 147, 30, 22, 127],⟨areaIndex (1,8,9),true,(401627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[96, 106, 44, 141, 17, 3, 107],⟨areaIndex (4,7,8),true,(69287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[96, 123, 135, 17, 14, 46, 149],⟨areaIndex (0,7,8),true,(56517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[97, 124, 136, 18, 96, 93],⟨areaIndex (1,4,7),false,(709019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[98, 125, 137, 19, 96, 93],⟨areaIndex (1,5,7),false,(162327/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[99, 126, 138, 20, 144, 14],⟨areaIndex (2,4,7),false,(105267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[100, 127, 139, 21, 29, 16],⟨areaIndex (2,5,7),false,(593661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[101, 128, 140, 22, 138, 125, 119],⟨areaIndex (4,5,7),true,(16041/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(16041/125000)⟩, ⟨areaIndex (2,5,7),false,(593661/1000000)⟩, ⟨areaIndex (2,4,7),false,(105267/250000)⟩,
   ⟨areaIndex (1,5,7),false,(162327/200000)⟩, ⟨areaIndex (1,4,7),false,(709019/1000000)⟩, ⟨areaIndex (0,7,8),true,(56517/500000)⟩,
   ⟨areaIndex (4,7,8),true,(69287/500000)⟩, ⟨areaIndex (1,8,9),true,(401627/1000000)⟩, ⟨areaIndex (1,7,8),true,(25461/100000)⟩,
   ⟨areaIndex (1,2,8),true,(73931/200000)⟩, ⟨areaIndex (4,5,7),true,(24471/200000)⟩, ⟨areaIndex (5,6,9),true,(10553/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[98, 16, 138, 142, 30, 135],⟨areaIndex (1,6,9),true,(59487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,0,5, true⟩,[5, 15, 133, 139, 164, 154, 35],⟨areaIndex (0,5,6),true,(122849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 6,1,2, false⟩,[6, 16, 134, 140, 149, 25],⟨areaIndex (1,2,6),true,(30229/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,1,5, true⟩,[7, 17, 135, 141, 142, 137],⟨areaIndex (1,5,6),true,(13979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 10, 12, 140, 167, 157, 38],⟨areaIndex (0,5,8),true,(122849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[99, 18, 4, 143, 107, 22, 132],⟨areaIndex (2,3,6),false,(607273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[9, 18, 138, 2, 151, 32, 127],⟨areaIndex (2,6,9),true,(30717/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[10, 50, 15, 72, 152, 33, 128],⟨areaIndex (2,8,9),true,(174771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[100, 121, 15, 73, 152, 128, 33],⟨areaIndex (3,4,8),true,(2533/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[101, 122, 16, 74, 146, 9, 123],⟨areaIndex (4,7,8),true,(16947/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[27, 73, 32, 139, 111, 108],⟨areaIndex (1,4,7),false,(706997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[29, 81, 38, 140, 39, 58],⟨areaIndex (2,6,7),true,(82769/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(82769/500000)⟩, ⟨areaIndex (1,4,7),false,(706997/1000000)⟩, ⟨areaIndex (4,7,8),true,(16947/100000)⟩,
   ⟨areaIndex (3,4,8),true,(2533/12500)⟩, ⟨areaIndex (2,8,9),true,(174771/1000000)⟩, ⟨areaIndex (2,6,9),true,(30717/250000)⟩,
   ⟨areaIndex (2,3,6),false,(607273/1000000)⟩, ⟨areaIndex (0,5,8),true,(122849/1000000)⟩, ⟨areaIndex (1,5,6),true,(13979/125000)⟩,
   ⟨areaIndex (1,2,6),true,(30229/250000)⟩, ⟨areaIndex (0,5,6),true,(122849/1000000)⟩, ⟨areaIndex (1,6,9),true,(59487/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[30, 82, 39, 141, 29, 98],⟨areaIndex (3,4,7),false,(355861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[31, 83, 40, 142, 31],⟨areaIndex (3,5,7),false,(41641/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[8, 133, 2, 143, 140, 134, 29],⟨areaIndex (4,5,7),true,(64917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[16, 58, 60, 139, 55, 178, 54],⟨areaIndex (0,1,8),true,(170369/1000000)⟩⟩,
   .support 65 ⟨areaIndex (1,2,4), areaIndex (0,1,2), areaIndex (0,2,4), (20164/15625)⟩ [163, 127] ⟨areaIndex (0,2,4),true,(231603/500000)⟩, .support 66 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [43, 106] ⟨areaIndex (2,4,9),true,(11199/50000)⟩,
   .regular ⟨.polynomial 67,[136, 61],⟨areaIndex (2,3,5),true,(357969/500000)⟩⟩, .regular ⟨.polynomial 68,[181, 177, 16],⟨areaIndex (0,1,2),true,(76729/250000)⟩⟩,
   .regular ⟨.polynomial 69,[175, 171, 11],⟨areaIndex (0,3,4),true,(2429/6250)⟩⟩, .regular ⟨.polynomial 70,[16, 26, 64],⟨areaIndex (0,5,7),true,(351971/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[45, 163, 151],⟨areaIndex (1,2,3),true,(413847/1000000)⟩⟩, .regular ⟨.polynomial 71,[152, 45, 86],⟨areaIndex (2,3,4),true,(7552/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(7552/15625)⟩, ⟨areaIndex (1,2,3),true,(413847/1000000)⟩, ⟨areaIndex (0,5,7),true,(351971/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(2429/6250)⟩, ⟨areaIndex (0,1,2),true,(76729/250000)⟩, ⟨areaIndex (2,3,5),true,(357969/500000)⟩,
   ⟨areaIndex (2,4,9),true,(11199/50000)⟩, ⟨areaIndex (0,2,4),true,(231603/500000)⟩, ⟨areaIndex (0,1,8),true,(170369/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(64917/500000)⟩, ⟨areaIndex (3,5,7),false,(41641/100000)⟩, ⟨areaIndex (3,4,7),false,(355861/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[148, 16, 137],⟨areaIndex (2,5,9),true,(360771/1000000)⟩⟩, .regular ⟨.polynomial 73,[5, 164, 188, 172, 125],⟨areaIndex (0,1,4),true,(31009/200000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 163, 0, 49, 127],⟨areaIndex (0,1,7),true,(34007/100000)⟩⟩, .regular ⟨.polynomial 75,[7, 161, 190, 50, 137],⟨areaIndex (1,2,5),true,(220739/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 166, 175, 170, 126],⟨areaIndex (1,2,6),true,(30543/250000)⟩⟩, .regular ⟨.polynomial 7,[168, 161, 167, 163, 18],⟨areaIndex (1,5,6),true,(14019/125000)⟩⟩,
   .regular ⟨.polynomial 15,[177, 144, 167, 12, 124],⟨areaIndex (2,4,7),true,(129667/500000)⟩⟩, .regular ⟨.polynomial 15,[125, 33, 178, 145, 168],⟨areaIndex (2,4,9),false,(84333/200000)⟩⟩,
   .regular ⟨.polynomial 76,[158, 57, 14, 152, 49],⟨areaIndex (4,5,9),true,(16881/100000)⟩⟩, .regular ⟨.polynomial 77,[5, 76, 167, 157, 34],⟨areaIndex (1,5,8),true,(195047/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[175, 3, 171, 163, 21],⟨areaIndex (1,2,7),true,(124571/500000)⟩⟩, .regular ⟨.polynomial 18,[176, 4, 172, 164, 117],⟨areaIndex (3,4,7),true,(186139/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(186139/1000000)⟩, ⟨areaIndex (1,2,7),true,(124571/500000)⟩, ⟨areaIndex (1,5,8),true,(195047/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(16881/100000)⟩, ⟨areaIndex (2,4,9),false,(84333/200000)⟩, ⟨areaIndex (2,4,7),true,(129667/500000)⟩,
   ⟨areaIndex (1,5,6),true,(14019/125000)⟩, ⟨areaIndex (1,2,6),true,(30543/250000)⟩, ⟨areaIndex (1,2,5),true,(220739/500000)⟩,
   ⟨areaIndex (0,1,7),true,(34007/100000)⟩, ⟨areaIndex (0,1,4),true,(31009/200000)⟩, ⟨areaIndex (2,5,9),true,(360771/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 78,[177, 63, 170, 165, 118],⟨areaIndex (3,5,7),true,(106567/500000)⟩⟩, .regular ⟨.polynomial 19,[2, 151, 174, 158, 39],⟨areaIndex (1,7,9),true,(52077/250000)⟩⟩,
   .regular ⟨.polynomial 79,[167, 50, 65, 157, 24],⟨areaIndex (2,6,7),true,(11387/62500)⟩⟩, .regular ⟨.polynomial 24,[163, 75, 152, 199, 14, 194, 145],⟨areaIndex (2,8,9),true,(194149/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[17, 38, 21, 202, 183, 198, 140],⟨areaIndex (0,3,6),true,(129171/500000)⟩⟩, .regular ⟨.polynomial 25,[188, 39, 167, 203, 180, 199, 141],⟨areaIndex (0,4,6),true,(172487/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[69, 204, 176, 200, 7, 40, 142],⟨areaIndex (0,6,7),true,(90469/500000)⟩⟩, .regular ⟨.polynomial 27,[18, 205, 176, 201, 188, 41, 143],⟨areaIndex (0,6,9),true,(7499/50000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 28, 181, 199, 185, 195, 142],⟨areaIndex (0,7,8),true,(124393/1000000)⟩⟩, .regular ⟨.polynomial 82,[70, 29, 180, 200, 75, 196, 143],⟨areaIndex (0,8,9),true,(192023/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[29, 178, 4, 11, 204, 183, 156],⟨areaIndex (2,4,6),true,(283889/1000000)⟩⟩, .regular ⟨.polynomial 84,[62, 9, 58, 184, 14, 179, 50],⟨areaIndex (4,6,9),true,(418143/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(418143/1000000)⟩, ⟨areaIndex (2,4,6),true,(283889/1000000)⟩, ⟨areaIndex (0,8,9),true,(192023/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(124393/1000000)⟩, ⟨areaIndex (0,6,9),true,(7499/50000)⟩, ⟨areaIndex (0,6,7),true,(90469/500000)⟩,
   ⟨areaIndex (0,4,6),true,(172487/1000000)⟩, ⟨areaIndex (0,3,6),true,(129171/500000)⟩, ⟨areaIndex (2,8,9),true,(194149/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(11387/62500)⟩, ⟨areaIndex (1,7,9),true,(52077/250000)⟩, ⟨areaIndex (3,5,7),true,(106567/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[185, 175, 162, 25, 183, 177, 65],⟨areaIndex (1,7,9),true,(46483/200000)⟩⟩, .regular ⟨.polynomial 85,[186, 24, 163, 21, 0, 175, 143],⟨areaIndex (2,5,7),true,(210003/500000)⟩⟩,
   .regular ⟨.polynomial 34,[213, 11, 184, 208, 28, 21, 160],⟨areaIndex (2,5,6),true,(117337/500000)⟩⟩, .regular ⟨.polynomial 35,[188, 44, 165, 22, 2, 4, 145],⟨areaIndex (2,6,7),true,(1917/10000)⟩⟩,
   .regular ⟨.polynomial 36,[189, 12, 166, 61, 3, 177, 146],⟨areaIndex (2,7,8),true,(224849/1000000)⟩⟩, .regular ⟨.polynomial 86,[33, 17, 36, 194, 27, 182, 154],⟨areaIndex (0,3,7),true,(6279/40000)⟩⟩,
   .regular ⟨.polynomial 87,[219, 44, 209, 191, 38, 18, 159],⟨areaIndex (1,3,8),true,(302767/1000000)⟩⟩, .regular ⟨.polynomial 88,[218, 45, 33, 191, 28, 170, 58],⟨areaIndex (0,4,8),true,(49357/500000)⟩⟩,
   .regular ⟨.polynomial 38,[193, 169, 170, 22, 7, 171, 150],⟨areaIndex (5,7,8),true,(15369/125000)⟩⟩, .regular ⟨.polynomial 89,[33, 170, 82, 181, 184, 172, 25],⟨areaIndex (3,5,8),true,(10343/50000)⟩⟩,
   .regular ⟨.polynomial 39,[218, 172, 37, 179, 41, 175, 75],⟨areaIndex (0,7,9),true,(90801/500000)⟩⟩, .regular ⟨.polynomial 90,[179, 180, 185, 176, 40, 173, 76],⟨areaIndex (5,7,9),true,(14033/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(14033/100000)⟩, ⟨areaIndex (0,7,9),true,(90801/500000)⟩, ⟨areaIndex (3,5,8),true,(10343/50000)⟩,
   ⟨areaIndex (5,7,8),true,(15369/125000)⟩, ⟨areaIndex (0,4,8),true,(49357/500000)⟩, ⟨areaIndex (1,3,8),true,(302767/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(6279/40000)⟩, ⟨areaIndex (2,7,8),true,(224849/1000000)⟩, ⟨areaIndex (2,6,7),true,(1917/10000)⟩,
   ⟨areaIndex (2,5,6),true,(117337/500000)⟩, ⟨areaIndex (2,5,7),true,(210003/500000)⟩, ⟨areaIndex (1,7,9),true,(46483/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[222, 218, 31],⟨areaIndex (0,1,2),true,(77043/250000)⟩⟩, .regular ⟨.polynomial 91,[223, 20, 203],⟨areaIndex (0,1,3),true,(222171/500000)⟩⟩,
   .regular ⟨.polynomial 42,[224, 19, 194],⟨areaIndex (0,1,7),true,(183469/500000)⟩⟩, .regular ⟨.polynomial 43,[225, 19, 62],⟨areaIndex (0,1,9),true,(180977/500000)⟩⟩,
   .regular ⟨.polynomial 44,[219, 8, 55],⟨areaIndex (0,3,4),true,(197177/500000)⟩⟩, .regular ⟨.polynomial 92,[220, 60, 7],⟨areaIndex (0,3,5),true,(422709/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 7, 183],⟨areaIndex (0,3,9),true,(431577/1000000)⟩⟩, .regular ⟨.polynomial 93,[11, 22, 57],⟨areaIndex (0,4,7),true,(392577/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[63, 23, 11],⟨areaIndex (0,5,7),true,(185097/500000)⟩⟩, .regular ⟨.polynomial 48,[64, 23, 182],⟨areaIndex (0,5,9),true,(6373/15625)⟩⟩,
   .regular ⟨.polynomial 49,[35, 211, 199],⟨areaIndex (1,2,3),true,(217571/500000)⟩⟩, .regular ⟨.polynomial 94,[172, 208, 73],⟨areaIndex (1,2,7),false,(457287/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(457287/1000000)⟩, ⟨areaIndex (1,2,3),true,(217571/500000)⟩, ⟨areaIndex (0,5,9),true,(6373/15625)⟩,
   ⟨areaIndex (0,5,7),true,(185097/500000)⟩, ⟨areaIndex (0,4,7),true,(392577/1000000)⟩, ⟨areaIndex (0,3,9),true,(431577/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(422709/1000000)⟩, ⟨areaIndex (0,3,4),true,(197177/500000)⟩, ⟨areaIndex (0,1,9),true,(180977/500000)⟩,
   ⟨areaIndex (0,1,7),true,(183469/500000)⟩, ⟨areaIndex (0,1,3),true,(222171/500000)⟩, ⟨areaIndex (0,1,2),true,(77043/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[43, 42, 21],⟨areaIndex (1,2,5),true,(234499/500000)⟩⟩, .regular ⟨.polynomial 51,[214, 24, 190],⟨areaIndex (1,3,9),true,(83683/200000)⟩⟩,
   .regular ⟨.polynomial 52,[203, 43, 38],⟨areaIndex (2,3,4),true,(538473/1000000)⟩⟩, .regular ⟨.polynomial 95,[204, 25, 38],⟨areaIndex (2,3,5),true,(36307/50000)⟩⟩,
   .regular ⟨.polynomial 53,[205, 24, 195],⟨areaIndex (2,3,6),true,(3777/10000)⟩⟩, .regular ⟨.polynomial 96,[206, 24, 195],⟨areaIndex (2,3,8),true,(410849/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[202, 25, 21],⟨areaIndex (2,5,7),true,(440801/1000000)⟩⟩, .regular ⟨.polynomial 55,[203, 39, 192],⟨areaIndex (2,5,9),true,(380149/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 197, 194],⟨areaIndex (3,4,9),true,(372139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[192, 52, 239, 243, 16, 225, 6],⟨areaIndex (3,4,6),true,(245259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[193, 53, 240, 244, 16, 225, 6],⟨areaIndex (3,5,6),true,(562821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[194, 54, 241, 245, 15, 220, 52],⟨areaIndex (4,6,7),true,(195729/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(195729/500000)⟩, ⟨areaIndex (3,5,6),true,(562821/1000000)⟩, ⟨areaIndex (3,4,6),true,(245259/500000)⟩,
   ⟨areaIndex (3,4,9),true,(372139/1000000)⟩, ⟨areaIndex (2,5,9),true,(380149/1000000)⟩, ⟨areaIndex (2,5,7),true,(440801/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(410849/1000000)⟩, ⟨areaIndex (2,3,6),true,(3777/10000)⟩, ⟨areaIndex (2,3,5),true,(36307/50000)⟩,
   ⟨areaIndex (2,3,4),true,(538473/1000000)⟩, ⟨areaIndex (1,3,9),true,(83683/200000)⟩, ⟨areaIndex (1,2,5),true,(234499/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[195, 55, 242, 246, 15, 218, 5],⟨areaIndex (5,6,7),true,(28479/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[196, 56, 243, 247, 15, 218, 5],⟨areaIndex (5,6,9),true,(456053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[193, 77, 30, 241, 25, 15, 233],⟨areaIndex (1,2,8),true,(392091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[194, 78, 31, 242, 24, 228, 224],⟨areaIndex (1,7,8),true,(286097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[195, 79, 32, 243, 24, 14, 223],⟨areaIndex (1,8,9),true,(425139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[191, 218, 230, 54, 16, 107],⟨areaIndex (2,5,7),false,(586427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[192, 219, 231, 55, 35, 12],⟨areaIndex (3,7,8),true,(25051/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[192, 216, 227, 4, 190, 59],⟨areaIndex (2,8,9),false,(35563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[193, 217, 228, 5, 43, 213, 206],⟨areaIndex (7,8,9),true,(22151/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,2, false⟩,[191, 11, 231, 235, 22, 240],⟨areaIndex (1,2,6),true,(3113/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[192, 12, 232, 236, 20, 229],⟨areaIndex (1,6,9),true,(4907/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,0,5, true⟩,[84, 11, 227, 233, 258, 248, 26],⟨areaIndex (0,5,6),true,(64731/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(64731/500000)⟩, ⟨areaIndex (1,6,9),true,(4907/40000)⟩, ⟨areaIndex (1,2,6),true,(3113/25000)⟩,
   ⟨areaIndex (7,8,9),true,(22151/200000)⟩, ⟨areaIndex (2,8,9),false,(35563/100000)⟩, ⟨areaIndex (3,7,8),true,(25051/250000)⟩,
   ⟨areaIndex (2,5,7),false,(586427/1000000)⟩, ⟨areaIndex (1,8,9),true,(425139/1000000)⟩, ⟨areaIndex (1,7,8),true,(286097/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(392091/1000000)⟩, ⟨areaIndex (5,6,9),true,(456053/1000000)⟩, ⟨areaIndex (5,6,7),true,(28479/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[85, 86, 8, 232, 259, 249, 27],⟨areaIndex (0,5,8),true,(64731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[191, 49, 2, 235, 199, 114, 224],⟨areaIndex (2,3,6),false,(301413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[101, 41, 10, 64, 243, 18, 219],⟨areaIndex (2,8,9),true,(97109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[191, 212, 10, 65, 243, 219, 18],⟨areaIndex (3,4,8),true,(213397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[192, 213, 11, 66, 237, 85, 214],⟨areaIndex (4,7,8),true,(6843/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[118, 65, 70, 230, 202, 199],⟨areaIndex (1,4,7),false,(705341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[120, 65, 23, 231, 31, 29],⟨areaIndex (1,2,7),true,(259567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[121, 66, 24, 232, 205, 246],⟨areaIndex (1,3,7),false,(193991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[122, 67, 25, 233, 27, 53],⟨areaIndex (2,6,7),true,(25953/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[123, 68, 26, 234, 122, 191],⟨areaIndex (3,4,7),false,(321511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[124, 69, 27, 235, 124],⟨areaIndex (3,5,7),false,(373199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[9, 226, 2, 236, 233, 227, 122],⟨areaIndex (4,5,7),true,(26021/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(26021/200000)⟩, ⟨areaIndex (3,5,7),false,(373199/1000000)⟩, ⟨areaIndex (3,4,7),false,(321511/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(25953/125000)⟩, ⟨areaIndex (1,3,7),false,(193991/1000000)⟩, ⟨areaIndex (1,2,7),true,(259567/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(705341/1000000)⟩, ⟨areaIndex (4,7,8),true,(6843/40000)⟩, ⟨areaIndex (3,4,8),true,(213397/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(97109/500000)⟩, ⟨areaIndex (2,3,6),false,(301413/500000)⟩, ⟨areaIndex (0,5,8),true,(64731/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[18, 51, 55, 232, 47, 271, 45],⟨areaIndex (0,1,8),true,(45389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[19, 52, 56, 233, 36, 243],⟨areaIndex (1,5,8),true,(208391/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[272, 268, 16],⟨areaIndex (0,1,2),true,(7763/25000)⟩⟩, .regular ⟨.polynomial 69,[266, 55, 11],⟨areaIndex (0,3,4),true,(405111/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[267, 15, 54],⟨areaIndex (0,3,5),true,(214661/500000)⟩⟩, .regular ⟨.polynomial 70,[16, 68, 56],⟨areaIndex (0,5,7),true,(376807/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 255, 243],⟨areaIndex (1,2,3),true,(445567/1000000)⟩⟩, .regular ⟨.polynomial 98,[257, 85, 32],⟨areaIndex (1,3,5),true,(767973/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[6, 27, 229],⟨areaIndex (1,5,9),true,(72653/100000)⟩⟩, .regular ⟨.polynomial 100,[246, 38, 80],⟨areaIndex (2,3,5),true,(149387/200000)⟩⟩,
   .regular ⟨.polynomial 72,[242, 19, 231],⟨areaIndex (2,5,9),true,(190109/500000)⟩⟩, .regular ⟨.polynomial 101,[28, 236, 26],⟨areaIndex (3,8,9),true,(303959/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(303959/1000000)⟩, ⟨areaIndex (2,5,9),true,(190109/500000)⟩, ⟨areaIndex (2,3,5),true,(149387/200000)⟩,
   ⟨areaIndex (1,5,9),true,(72653/100000)⟩, ⟨areaIndex (1,3,5),true,(767973/1000000)⟩, ⟨areaIndex (1,2,3),true,(445567/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(376807/1000000)⟩, ⟨areaIndex (0,3,5),true,(214661/500000)⟩, ⟨areaIndex (0,3,4),true,(405111/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(7763/25000)⟩, ⟨areaIndex (1,5,8),true,(208391/1000000)⟩, ⟨areaIndex (0,1,8),true,(45389/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 73,[9, 259, 283, 267, 220],⟨areaIndex (0,1,4),true,(38957/250000)⟩⟩, .regular ⟨.polynomial 102,[268, 253, 18, 259, 19],⟨areaIndex (1,2,6),true,(3929/31250)⟩⟩,
   .regular ⟨.polynomial 7,[261, 254, 260, 256, 20],⟨areaIndex (1,5,6),true,(22483/200000)⟩⟩, .regular ⟨.polynomial 103,[48, 4, 250, 249, 141],⟨areaIndex (2,4,9),true,(254337/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[271, 238, 261, 0, 218],⟨areaIndex (2,4,7),true,(28417/100000)⟩⟩, .regular ⟨.polynomial 76,[251, 44, 1, 245, 142],⟨areaIndex (4,5,9),true,(17681/100000)⟩⟩,
   .regular ⟨.polynomial 18,[267, 1, 263, 255, 20],⟨areaIndex (1,2,7),true,(4421/15625)⟩⟩, .regular ⟨.polynomial 18,[268, 2, 264, 256, 55],⟨areaIndex (3,4,7),true,(198933/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[269, 49, 262, 257, 56],⟨areaIndex (3,5,7),true,(57697/250000)⟩⟩, .regular ⟨.polynomial 79,[258, 44, 50, 248, 22],⟨areaIndex (2,6,7),true,(55849/250000)⟩⟩,
   .regular ⟨.polynomial 104,[43, 243, 41, 254, 38],⟨areaIndex (1,5,8),true,(213711/1000000)⟩⟩, .regular ⟨.polynomial 24,[255, 64, 244, 291, 12, 286, 237],⟨areaIndex (2,8,9),true,(41173/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(41173/200000)⟩, ⟨areaIndex (1,5,8),true,(213711/1000000)⟩, ⟨areaIndex (2,6,7),true,(55849/250000)⟩,
   ⟨areaIndex (3,5,7),true,(57697/250000)⟩, ⟨areaIndex (3,4,7),true,(198933/1000000)⟩, ⟨areaIndex (1,2,7),true,(4421/15625)⟩,
   ⟨areaIndex (4,5,9),true,(17681/100000)⟩, ⟨areaIndex (2,4,7),true,(28417/100000)⟩, ⟨areaIndex (2,4,9),true,(254337/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(22483/200000)⟩, ⟨areaIndex (1,2,6),true,(3929/31250)⟩, ⟨areaIndex (0,1,4),true,(38957/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 80,[17, 36, 14, 294, 16, 290, 232],⟨areaIndex (0,3,6),true,(67983/250000)⟩⟩, .regular ⟨.polynomial 81,[54, 295, 267, 291, 6, 37, 233],⟨areaIndex (0,6,7),true,(19469/100000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 296, 17, 292, 279, 38, 234],⟨areaIndex (0,6,9),true,(78721/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 26, 272, 290, 276, 79, 233],⟨areaIndex (0,7,8),true,(130247/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[76, 283, 257, 275, 17, 273, 230],⟨areaIndex (2,5,7),true,(443269/1000000)⟩⟩, .regular ⟨.polynomial 105,[47, 231, 77, 284, 258, 276, 274],⟨areaIndex (2,5,9),false,(277599/500000)⟩⟩,
   .regular ⟨.polynomial 84,[153, 89, 52, 275, 12, 270, 141],⟨areaIndex (4,6,9),true,(452457/1000000)⟩⟩, .regular ⟨.polynomial 33,[276, 266, 253, 24, 274, 268, 156],⟨areaIndex (1,7,9),true,(236507/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[303, 15, 26, 287, 77, 266, 143],⟨areaIndex (0,2,4),true,(48089/100000)⟩⟩, .regular ⟨.polynomial 34,[304, 11, 275, 299, 27, 19, 251],⟨areaIndex (2,5,6),true,(7817/31250)⟩⟩,
   .regular ⟨.polynomial 107,[80, 5, 29, 15, 305, 271, 239],⟨areaIndex (0,2,7),true,(331729/1000000)⟩⟩, .regular ⟨.polynomial 36,[280, 11, 257, 56, 3, 268, 237],⟨areaIndex (2,7,8),true,(237343/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(237343/1000000)⟩, ⟨areaIndex (0,2,7),true,(331729/1000000)⟩, ⟨areaIndex (2,5,6),true,(7817/31250)⟩,
   ⟨areaIndex (0,2,4),true,(48089/100000)⟩, ⟨areaIndex (1,7,9),true,(236507/1000000)⟩, ⟨areaIndex (4,6,9),true,(452457/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(277599/500000)⟩, ⟨areaIndex (2,5,7),true,(443269/1000000)⟩, ⟨areaIndex (0,7,8),true,(130247/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(78721/500000)⟩, ⟨areaIndex (0,6,7),true,(19469/100000)⟩, ⟨areaIndex (0,3,6),true,(67983/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 86,[33, 16, 3, 285, 23, 273, 245],⟨areaIndex (0,3,7),true,(82843/500000)⟩⟩, .regular ⟨.polynomial 87,[83, 44, 300, 282, 36, 17, 250],⟨areaIndex (1,3,8),true,(319291/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[309, 45, 32, 282, 83, 261, 149],⟨areaIndex (0,4,8),true,(104823/1000000)⟩⟩, .regular ⟨.polynomial 38,[284, 260, 261, 16, 7, 262, 241],⟨areaIndex (5,7,8),true,(125447/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[73, 261, 67, 272, 275, 263, 116],⟨areaIndex (3,5,8),true,(4427/20000)⟩⟩, .regular ⟨.polynomial 39,[309, 263, 37, 270, 8, 266, 166],⟨areaIndex (0,7,9),true,(23251/125000)⟩⟩,
   .regular ⟨.polynomial 90,[270, 271, 276, 267, 32, 264, 167],⟨areaIndex (5,7,9),true,(18041/125000)⟩⟩, .regular ⟨.polynomial 40,[76, 264, 271, 19, 277, 31, 169],⟨areaIndex (4,8,9),true,(169821/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[314, 310, 30],⟨areaIndex (0,1,2),true,(19483/62500)⟩⟩, .regular ⟨.polynomial 91,[315, 20, 295],⟨areaIndex (0,1,3),true,(114483/250000)⟩⟩,
   .regular ⟨.polynomial 42,[316, 20, 286],⟨areaIndex (0,1,7),true,(38069/100000)⟩⟩, .regular ⟨.polynomial 43,[317, 20, 60],⟨areaIndex (0,1,9),true,(373117/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(373117/1000000)⟩, ⟨areaIndex (0,1,7),true,(38069/100000)⟩, ⟨areaIndex (0,1,3),true,(114483/250000)⟩,
   ⟨areaIndex (0,1,2),true,(19483/62500)⟩, ⟨areaIndex (4,8,9),true,(169821/1000000)⟩, ⟨areaIndex (5,7,9),true,(18041/125000)⟩,
   ⟨areaIndex (0,7,9),true,(23251/125000)⟩, ⟨areaIndex (3,5,8),true,(4427/20000)⟩, ⟨areaIndex (5,7,8),true,(125447/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(104823/1000000)⟩, ⟨areaIndex (1,3,8),true,(319291/1000000)⟩, ⟨areaIndex (0,3,7),true,(82843/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 108,[13, 11, 285],⟨areaIndex (0,2,3),true,(118083/200000)⟩⟩, .regular ⟨.polynomial 44,[312, 10, 57],⟨areaIndex (0,3,4),true,(20561/50000)⟩⟩,
   .regular ⟨.polynomial 92,[313, 61, 9],⟨areaIndex (0,3,5),true,(110953/250000)⟩⟩, .regular ⟨.polynomial 45,[14, 9, 276],⟨areaIndex (0,3,9),true,(222347/500000)⟩⟩,
   .regular ⟨.polynomial 93,[13, 24, 59],⟨areaIndex (0,4,7),true,(81229/200000)⟩⟩, .regular ⟨.polynomial 47,[64, 25, 13],⟨areaIndex (0,5,7),true,(96289/250000)⟩⟩,
   .regular ⟨.polynomial 49,[35, 303, 291],⟨areaIndex (1,2,3),true,(29309/62500)⟩⟩, .regular ⟨.polynomial 109,[310, 257, 39],⟨areaIndex (1,2,9),true,(12509/125000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 41, 22],⟨areaIndex (1,2,5),true,(488287/1000000)⟩⟩, .regular ⟨.polynomial 110,[61, 302, 37],⟨areaIndex (1,3,4),true,(349471/500000)⟩⟩,
   .regular ⟨.polynomial 111,[308, 43, 83],⟨areaIndex (1,3,5),true,(192059/250000)⟩⟩, .regular ⟨.polynomial 51,[308, 27, 284],⟨areaIndex (1,3,9),true,(422507/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(422507/1000000)⟩, ⟨areaIndex (1,3,5),true,(192059/250000)⟩, ⟨areaIndex (1,3,4),true,(349471/500000)⟩,
   ⟨areaIndex (1,2,5),true,(488287/1000000)⟩, ⟨areaIndex (1,2,9),true,(12509/125000)⟩, ⟨areaIndex (1,2,3),true,(29309/62500)⟩,
   ⟨areaIndex (0,5,7),true,(96289/250000)⟩, ⟨areaIndex (0,4,7),true,(81229/200000)⟩, ⟨areaIndex (0,3,9),true,(222347/500000)⟩,
   ⟨areaIndex (0,3,5),true,(110953/250000)⟩, ⟨areaIndex (0,3,4),true,(20561/50000)⟩, ⟨areaIndex (0,2,3),true,(118083/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 112,[37, 79, 281],⟨areaIndex (1,5,9),true,(14637/20000)⟩⟩, .regular ⟨.polynomial 52,[298, 44, 41],⟨areaIndex (2,3,4),true,(576103/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[299, 33, 41],⟨areaIndex (2,3,5),true,(767057/1000000)⟩⟩, .regular ⟨.polynomial 95,[189, 300, 42],⟨areaIndex (2,5,7),false,(145803/250000)⟩⟩,
   .regular ⟨.polynomial 53,[301, 42, 291],⟨areaIndex (2,3,6),true,(102349/250000)⟩⟩, .regular ⟨.polynomial 54,[297, 29, 25],⟨areaIndex (2,5,7),true,(45579/100000)⟩⟩,
   .regular ⟨.polynomial 55,[298, 42, 287],⟨areaIndex (2,5,9),true,(78373/200000)⟩⟩, .regular ⟨.polynomial 56,[47, 292, 289],⟨areaIndex (3,4,9),true,(384933/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5],⟨areaIndex (3,4,5),false,(232943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[288, 55, 335, 339, 19, 11, 7],⟨areaIndex (3,4,6),true,(5093/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[289, 56, 336, 340, 19, 11, 7],⟨areaIndex (3,5,6),true,(584163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[290, 57, 337, 341, 18, 316, 54],⟨areaIndex (4,6,7),true,(81743/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(81743/200000)⟩, ⟨areaIndex (3,5,6),true,(584163/1000000)⟩, ⟨areaIndex (3,4,6),true,(5093/10000)⟩,
   ⟨areaIndex (3,4,5),false,(232943/1000000)⟩, ⟨areaIndex (3,4,9),true,(384933/1000000)⟩, ⟨areaIndex (2,5,9),true,(78373/200000)⟩,
   ⟨areaIndex (2,5,7),true,(45579/100000)⟩, ⟨areaIndex (2,3,6),true,(102349/250000)⟩, ⟨areaIndex (2,5,7),false,(145803/250000)⟩,
   ⟨areaIndex (2,3,5),true,(767057/1000000)⟩, ⟨areaIndex (2,3,4),true,(576103/1000000)⟩, ⟨areaIndex (1,5,9),true,(14637/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[291, 58, 338, 342, 18, 314, 6],⟨areaIndex (5,6,7),true,(467389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[288, 81, 34, 336, 28, 18, 328],⟨areaIndex (1,2,8),true,(200957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[289, 82, 35, 337, 27, 323, 319],⟨areaIndex (1,7,8),true,(74073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[289, 34, 86, 338, 27, 15, 14],⟨areaIndex (1,8,9),true,(218727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[285, 309, 320, 2, 44, 305, 298],⟨areaIndex (7,8,9),true,(27819/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[283, 7, 323, 327, 348, 26, 338],⟨areaIndex (0,5,6),true,(131687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, false⟩,[284, 8, 324, 328, 18, 321],⟨areaIndex (1,6,9),true,(123127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[285, 87, 323, 41, 350, 28, 340],⟨areaIndex (0,5,8),true,(131687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 6,1,2, false⟩,[86, 8, 320, 326, 335, 61],⟨areaIndex (1,2,6),true,(128811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, true⟩,[87, 88, 6, 325, 330, 61],⟨areaIndex (3,7,8),true,(53061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,2,3, true⟩,[284, 51, 3, 328, 292, 207, 317],⟨areaIndex (2,3,6),false,(150113/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[283, 304, 7, 60, 328, 83, 305],⟨areaIndex (4,7,8),true,(1717/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1717/10000)⟩, ⟨areaIndex (2,3,6),false,(150113/250000)⟩, ⟨areaIndex (3,7,8),true,(53061/500000)⟩,
   ⟨areaIndex (1,2,6),true,(128811/1000000)⟩, ⟨areaIndex (0,5,8),true,(131687/1000000)⟩, ⟨areaIndex (1,6,9),true,(123127/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(131687/1000000)⟩, ⟨areaIndex (7,8,9),true,(27819/250000)⟩, ⟨areaIndex (1,8,9),true,(218727/500000)⟩,
   ⟨areaIndex (1,7,8),true,(74073/250000)⟩, ⟨areaIndex (1,2,8),true,(200957/500000)⟩, ⟨areaIndex (5,6,7),true,(467389/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[209, 64, 67, 321, 293, 290],⟨areaIndex (1,4,7),false,(351667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[211, 64, 19, 322, 30, 28],⟨areaIndex (1,2,7),true,(142861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[212, 65, 20, 323, 296, 27],⟨areaIndex (1,3,7),false,(182801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,6, true⟩,[213, 66, 21, 324, 22, 53],⟨areaIndex (2,6,7),true,(11569/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[214, 67, 22, 325, 213, 19],⟨areaIndex (3,4,7),false,(308637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[215, 68, 23, 326, 215],⟨areaIndex (3,5,7),false,(35821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,5, false⟩,[7, 317, 2, 327, 324, 318, 213],⟨areaIndex (4,5,7),true,(32563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[27, 51, 55, 323, 46, 362, 44],⟨areaIndex (0,1,8),true,(185923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[28, 52, 56, 324, 35, 334],⟨areaIndex (1,5,8),true,(43139/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[63, 314, 69, 325, 31, 321, 25],⟨areaIndex (3,4,8),true,(27853/125000)⟩⟩,
   .regular ⟨.polynomial 68,[364, 360, 13],⟨areaIndex (0,1,2),true,(314811/1000000)⟩⟩, .regular ⟨.polynomial 69,[358, 56, 1],⟨areaIndex (0,3,4),true,(420647/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(420647/1000000)⟩, ⟨areaIndex (0,1,2),true,(314811/1000000)⟩, ⟨areaIndex (3,4,8),true,(27853/125000)⟩,
   ⟨areaIndex (1,5,8),true,(43139/200000)⟩, ⟨areaIndex (0,1,8),true,(185923/1000000)⟩, ⟨areaIndex (4,5,7),true,(32563/250000)⟩,
   ⟨areaIndex (3,5,7),false,(35821/100000)⟩, ⟨areaIndex (3,4,7),false,(308637/1000000)⟩, ⟨areaIndex (2,6,7),true,(11569/50000)⟩,
   ⟨areaIndex (1,3,7),false,(182801/1000000)⟩, ⟨areaIndex (1,2,7),true,(142861/500000)⟩, ⟨areaIndex (1,4,7),false,(351667/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 97,[359, 16, 55],⟨areaIndex (0,3,5),true,(446037/1000000)⟩⟩, .regular ⟨.polynomial 70,[17, 69, 57],⟨areaIndex (0,5,7),true,(387381/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 347, 335],⟨areaIndex (1,2,3),true,(235861/500000)⟩⟩, .regular ⟨.polynomial 98,[349, 84, 28],⟨areaIndex (1,3,5),true,(394789/500000)⟩⟩,
   .regular ⟨.polynomial 113,[344, 24, 56],⟨areaIndex (1,4,9),true,(28011/40000)⟩⟩, .regular ⟨.polynomial 99,[8, 25, 322],⟨areaIndex (1,5,9),true,(746149/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[339, 36, 81],⟨areaIndex (2,3,5),true,(389789/500000)⟩⟩, .regular ⟨.polynomial 101,[21, 328, 26],⟨areaIndex (3,8,9),true,(155199/500000)⟩⟩,
   .regular ⟨.polynomial 73,[9, 351, 375, 359, 312],⟨areaIndex (0,1,4),true,(3919/25000)⟩⟩, .regular ⟨.polynomial 102,[360, 345, 19, 351, 20],⟨areaIndex (1,2,6),true,(64773/500000)⟩⟩,
   .regular ⟨.polynomial 114,[142, 308, 361, 74, 351],⟨areaIndex (1,2,9),false,(80607/250000)⟩⟩, .regular ⟨.polynomial 7,[354, 347, 353, 349, 22],⟨areaIndex (1,5,6),true,(3523/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(3523/31250)⟩, ⟨areaIndex (1,2,9),false,(80607/250000)⟩, ⟨areaIndex (1,2,6),true,(64773/500000)⟩,
   ⟨areaIndex (0,1,4),true,(3919/25000)⟩, ⟨areaIndex (3,8,9),true,(155199/500000)⟩, ⟨areaIndex (2,3,5),true,(389789/500000)⟩,
   ⟨areaIndex (1,5,9),true,(746149/1000000)⟩, ⟨areaIndex (1,4,9),true,(28011/40000)⟩, ⟨areaIndex (1,3,5),true,(394789/500000)⟩,
   ⟨areaIndex (1,2,3),true,(235861/500000)⟩, ⟨areaIndex (0,5,7),true,(387381/1000000)⟩, ⟨areaIndex (0,3,5),true,(446037/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 115,[354, 76, 7, 348, 23],⟨areaIndex (1,6,9),true,(30967/250000)⟩⟩, .regular ⟨.polynomial 103,[47, 42, 344, 343, 235],⟨areaIndex (2,4,9),true,(27751/100000)⟩⟩,
   .regular ⟨.polynomial 15,[365, 332, 355, 0, 312],⟨areaIndex (2,4,7),true,(303129/1000000)⟩⟩, .regular ⟨.polynomial 18,[360, 0, 356, 348, 22],⟨areaIndex (1,2,7),true,(300459/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[361, 1, 357, 349, 148],⟨areaIndex (3,4,7),true,(202789/1000000)⟩⟩, .regular ⟨.polynomial 78,[362, 47, 355, 350, 149],⟨areaIndex (3,5,7),true,(58459/250000)⟩⟩,
   .regular ⟨.polynomial 116,[363, 78, 39, 351, 150],⟨areaIndex (3,7,8),true,(108527/1000000)⟩⟩, .regular ⟨.polynomial 79,[352, 42, 49, 342, 25],⟨areaIndex (2,6,7),true,(239679/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[42, 337, 40, 348, 132],⟨areaIndex (1,5,8),true,(219501/1000000)⟩⟩, .regular ⟨.polynomial 24,[349, 65, 338, 68, 50, 380, 331],⟨areaIndex (2,8,9),true,(107381/500000)⟩⟩,
   .regular ⟨.polynomial 80,[19, 40, 15, 388, 18, 384, 326],⟨areaIndex (0,3,6),true,(71229/250000)⟩⟩, .regular ⟨.polynomial 25,[374, 41, 353, 389, 366, 385, 327],⟨areaIndex (0,4,6),true,(90443/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(90443/500000)⟩, ⟨areaIndex (0,3,6),true,(71229/250000)⟩, ⟨areaIndex (2,8,9),true,(107381/500000)⟩,
   ⟨areaIndex (1,5,8),true,(219501/1000000)⟩, ⟨areaIndex (2,6,7),true,(239679/1000000)⟩, ⟨areaIndex (3,7,8),true,(108527/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(58459/250000)⟩, ⟨areaIndex (3,4,7),true,(202789/1000000)⟩, ⟨areaIndex (1,2,7),true,(300459/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(303129/1000000)⟩, ⟨areaIndex (2,4,9),true,(27751/100000)⟩, ⟨areaIndex (1,6,9),true,(30967/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[9, 390, 365, 386, 8, 0, 329],⟨areaIndex (0,6,7),true,(201421/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 391, 19, 387, 65, 43, 329],⟨areaIndex (0,6,9),true,(162983/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 30, 367, 385, 371, 83, 328],⟨areaIndex (0,7,8),true,(132801/1000000)⟩⟩, .regular ⟨.polynomial 105,[80, 378, 352, 370, 56, 368, 325],⟨areaIndex (2,5,7),true,(114017/250000)⟩⟩,
   .regular ⟨.polynomial 105,[60, 326, 81, 379, 353, 371, 369],⟨areaIndex (2,5,9),false,(54727/100000)⟩⟩, .regular ⟨.polynomial 33,[370, 360, 347, 26, 24, 362, 250],⟨areaIndex (1,7,9),true,(24069/100000)⟩⟩,
   .regular ⟨.polynomial 117,[80, 360, 29, 381, 397, 64, 331],⟨areaIndex (0,2,4),true,(248929/500000)⟩⟩, .regular ⟨.polynomial 34,[398, 11, 369, 393, 29, 21, 345],⟨areaIndex (2,5,6),true,(258293/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[82, 4, 31, 16, 399, 365, 333],⟨areaIndex (0,2,7),true,(178251/500000)⟩⟩, .regular ⟨.polynomial 36,[374, 11, 351, 55, 3, 362, 331],⟨areaIndex (2,7,8),true,(246157/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[35, 17, 3, 379, 25, 367, 339],⟨areaIndex (0,3,7),true,(170797/1000000)⟩⟩, .regular ⟨.polynomial 87,[85, 47, 394, 376, 39, 18, 344],⟨areaIndex (1,3,8),true,(81719/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(81719/250000)⟩, ⟨areaIndex (0,3,7),true,(170797/1000000)⟩, ⟨areaIndex (2,7,8),true,(246157/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(178251/500000)⟩, ⟨areaIndex (2,5,6),true,(258293/1000000)⟩, ⟨areaIndex (0,2,4),true,(248929/500000)⟩,
   ⟨areaIndex (1,7,9),true,(24069/100000)⟩, ⟨areaIndex (2,5,9),false,(54727/100000)⟩, ⟨areaIndex (2,5,7),true,(114017/250000)⟩,
   ⟨areaIndex (0,7,8),true,(132801/1000000)⟩, ⟨areaIndex (0,6,9),true,(162983/1000000)⟩, ⟨areaIndex (0,6,7),true,(201421/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 88,[403, 48, 34, 376, 85, 355, 243],⟨areaIndex (0,4,8),true,(53841/500000)⟩⟩, .regular ⟨.polynomial 38,[378, 354, 355, 16, 7, 356, 335],⟨areaIndex (5,7,8),true,(6327/50000)⟩⟩,
   .regular ⟨.polynomial 89,[72, 355, 66, 366, 369, 357, 210],⟨areaIndex (3,5,8),true,(29059/125000)⟩⟩, .regular ⟨.polynomial 39,[86, 357, 39, 364, 8, 360, 260],⟨areaIndex (0,7,9),true,(194631/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[364, 365, 370, 361, 33, 358, 261],⟨areaIndex (5,7,9),true,(148539/1000000)⟩⟩, .regular ⟨.polynomial 40,[75, 358, 365, 19, 371, 33, 263],⟨areaIndex (4,8,9),true,(44143/250000)⟩⟩,
   .regular ⟨.polynomial 41,[408, 404, 32],⟨areaIndex (0,1,2),true,(157773/500000)⟩⟩, .regular ⟨.polynomial 91,[409, 20, 389],⟨areaIndex (0,1,3),true,(117729/250000)⟩⟩,
   .regular ⟨.polynomial 42,[410, 19, 380],⟨areaIndex (0,1,7),true,(387421/1000000)⟩⟩, .regular ⟨.polynomial 43,[411, 19, 32],⟨areaIndex (0,1,9),true,(379851/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[13, 11, 379],⟨areaIndex (0,2,3),true,(620299/1000000)⟩⟩, .regular ⟨.polynomial 44,[406, 10, 49],⟨areaIndex (0,3,4),true,(211753/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(211753/500000)⟩, ⟨areaIndex (0,2,3),true,(620299/1000000)⟩, ⟨areaIndex (0,1,9),true,(379851/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(387421/1000000)⟩, ⟨areaIndex (0,1,3),true,(117729/250000)⟩, ⟨areaIndex (0,1,2),true,(157773/500000)⟩,
   ⟨areaIndex (4,8,9),true,(44143/250000)⟩, ⟨areaIndex (5,7,9),true,(148539/1000000)⟩, ⟨areaIndex (0,7,9),true,(194631/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(29059/125000)⟩, ⟨areaIndex (5,7,8),true,(6327/50000)⟩, ⟨areaIndex (0,4,8),true,(53841/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 92,[407, 64, 9],⟨areaIndex (0,3,5),true,(457159/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 9, 370],⟨areaIndex (0,3,9),true,(114607/250000)⟩⟩,
   .regular ⟨.polynomial 93,[13, 23, 62],⟨areaIndex (0,4,7),true,(412183/1000000)⟩⟩, .regular ⟨.polynomial 47,[67, 24, 13],⟨areaIndex (0,5,7),true,(97757/250000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 397, 385],⟨areaIndex (1,2,3),true,(486459/1000000)⟩⟩, .regular ⟨.polynomial 109,[404, 351, 39],⟨areaIndex (1,2,9),true,(24649/200000)⟩⟩,
   .regular ⟨.polynomial 50,[44, 42, 22],⟨areaIndex (1,2,5),true,(20023/40000)⟩⟩, .regular ⟨.polynomial 110,[64, 396, 38],⟨areaIndex (1,3,4),true,(178497/250000)⟩⟩,
   .regular ⟨.polynomial 111,[402, 44, 81],⟨areaIndex (1,3,5),true,(789899/1000000)⟩⟩, .regular ⟨.polynomial 51,[402, 27, 378],⟨areaIndex (1,3,9),true,(42669/100000)⟩⟩,
   .regular ⟨.polynomial 112,[37, 78, 375],⟨areaIndex (1,5,9),true,(149991/200000)⟩⟩, .regular ⟨.polynomial 52,[392, 44, 42],⟨areaIndex (2,3,4),true,(299459/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(299459/500000)⟩, ⟨areaIndex (1,5,9),true,(149991/200000)⟩, ⟨areaIndex (1,3,9),true,(42669/100000)⟩,
   ⟨areaIndex (1,3,5),true,(789899/1000000)⟩, ⟨areaIndex (1,3,4),true,(178497/250000)⟩, ⟨areaIndex (1,2,5),true,(20023/40000)⟩,
   ⟨areaIndex (1,2,9),true,(24649/200000)⟩, ⟨areaIndex (1,2,3),true,(486459/1000000)⟩, ⟨areaIndex (0,5,7),true,(97757/250000)⟩,
   ⟨areaIndex (0,4,7),true,(412183/1000000)⟩, ⟨areaIndex (0,3,9),true,(114607/250000)⟩, ⟨areaIndex (0,3,5),true,(457159/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 95,[393, 32, 42],⟨areaIndex (2,3,5),true,(97863/125000)⟩⟩, .regular ⟨.polynomial 95,[283, 394, 43],⟨areaIndex (2,5,7),false,(145041/250000)⟩⟩,
   .regular ⟨.polynomial 96,[395, 28, 43],⟨areaIndex (2,3,8),true,(111921/250000)⟩⟩, .regular ⟨.polynomial 54,[391, 29, 25],⟨areaIndex (2,5,7),true,(465697/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[392, 42, 381],⟨areaIndex (2,5,9),true,(200381/500000)⟩⟩, .regular ⟨.polynomial 56,[48, 386, 383],⟨areaIndex (3,4,9),true,(388789/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5],⟨areaIndex (3,4,5),false,(27137/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[382, 57, 429, 433, 19, 11, 7],⟨areaIndex (3,4,6),true,(262233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[383, 58, 430, 434, 19, 11, 7],⟨areaIndex (3,5,6),true,(299927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[384, 59, 431, 435, 18, 410, 54],⟨areaIndex (4,6,7),true,(1683/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[385, 60, 432, 436, 18, 408, 6],⟨areaIndex (5,6,7),true,(472863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[382, 73, 34, 430, 28, 18, 422],⟨areaIndex (1,2,8),true,(102113/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(102113/250000)⟩, ⟨areaIndex (5,6,7),true,(472863/1000000)⟩, ⟨areaIndex (4,6,7),true,(1683/4000)⟩,
   ⟨areaIndex (3,5,6),true,(299927/500000)⟩, ⟨areaIndex (3,4,6),true,(262233/500000)⟩, ⟨areaIndex (3,4,5),false,(27137/125000)⟩,
   ⟨areaIndex (3,4,9),true,(388789/1000000)⟩, ⟨areaIndex (2,5,9),true,(200381/500000)⟩, ⟨areaIndex (2,5,7),true,(465697/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(111921/250000)⟩, ⟨areaIndex (2,5,7),false,(145041/250000)⟩, ⟨areaIndex (2,3,5),true,(97863/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[383, 74, 35, 431, 27, 417, 413],⟨areaIndex (1,7,8),true,(37949/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[383, 34, 89, 432, 27, 15, 14],⟨areaIndex (1,8,9),true,(222767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[379, 403, 414, 2, 44, 399, 392],⟨areaIndex (7,8,9),true,(111809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[377, 7, 417, 421, 442, 26, 432],⟨areaIndex (0,5,6),true,(133159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[378, 78, 416, 40, 443, 27, 433],⟨areaIndex (0,5,8),true,(133159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,1,2, false⟩,[88, 7, 413, 419, 428, 61],⟨areaIndex (1,2,6),true,(65747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, true⟩,[89, 90, 5, 418, 423, 61],⟨areaIndex (3,7,8),true,(27559/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, true⟩,[377, 37, 5, 419, 68, 251],⟨areaIndex (2,8,9),false,(354779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[376, 397, 6, 59, 421, 85, 398],⟨areaIndex (4,7,8),true,(86049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[302, 64, 66, 414, 386, 383],⟨areaIndex (1,4,7),false,(702729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[304, 64, 18, 415, 29, 27],⟨areaIndex (1,2,7),true,(150549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[305, 65, 19, 416, 389, 26],⟨areaIndex (1,3,7),false,(34669/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(34669/200000)⟩, ⟨areaIndex (1,2,7),true,(150549/500000)⟩, ⟨areaIndex (1,4,7),false,(702729/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(86049/500000)⟩, ⟨areaIndex (2,8,9),false,(354779/1000000)⟩, ⟨areaIndex (3,7,8),true,(27559/250000)⟩,
   ⟨areaIndex (1,2,6),true,(65747/500000)⟩, ⟨areaIndex (0,5,8),true,(133159/1000000)⟩, ⟨areaIndex (0,5,6),true,(133159/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(111809/1000000)⟩, ⟨areaIndex (1,8,9),true,(222767/500000)⟩, ⟨areaIndex (1,7,8),true,(37949/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[306, 66, 20, 417, 305, 17],⟨areaIndex (3,4,7),false,(299137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[307, 67, 21, 418, 307],⟨areaIndex (3,5,7),false,(348303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[308, 47, 414, 23, 43, 42, 453],⟨areaIndex (0,1,8),true,(18879/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[25, 49, 53, 415, 34, 388, 432],⟨areaIndex (1,3,8),false,(12297/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[26, 50, 54, 416, 33, 426],⟨areaIndex (1,5,8),true,(55107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[60, 406, 67, 417, 29, 413, 23],⟨areaIndex (3,4,8),true,(229237/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[456, 452, 12],⟨areaIndex (0,1,2),true,(158747/500000)⟩⟩, .regular ⟨.polynomial 69,[450, 54, 1],⟨areaIndex (0,3,4),true,(429919/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[451, 15, 53],⟨areaIndex (0,3,5),true,(458631/1000000)⟩⟩, .regular ⟨.polynomial 70,[16, 66, 55],⟨areaIndex (0,5,7),true,(157/400)⟩⟩,
   .regular ⟨.polynomial 0,[11, 439, 427],⟨areaIndex (1,2,3),true,(243549/500000)⟩⟩, .regular ⟨.polynomial 118,[17, 83, 63],⟨areaIndex (1,2,5),true,(502523/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(502523/1000000)⟩, ⟨areaIndex (1,2,3),true,(243549/500000)⟩, ⟨areaIndex (0,5,7),true,(157/400)⟩,
   ⟨areaIndex (0,3,5),true,(458631/1000000)⟩, ⟨areaIndex (0,3,4),true,(429919/1000000)⟩, ⟨areaIndex (0,1,2),true,(158747/500000)⟩,
   ⟨areaIndex (3,4,8),true,(229237/1000000)⟩, ⟨areaIndex (1,5,8),true,(55107/250000)⟩, ⟨areaIndex (1,3,8),false,(12297/25000)⟩,
   ⟨areaIndex (0,1,8),true,(18879/100000)⟩, ⟨areaIndex (3,5,7),false,(348303/1000000)⟩, ⟨areaIndex (3,4,7),false,(299137/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 98,[442, 84, 27],⟨areaIndex (1,3,5),true,(80559/100000)⟩⟩, .regular ⟨.polynomial 113,[437, 23, 55],⟨areaIndex (1,4,9),true,(357553/500000)⟩⟩,
   .regular ⟨.polynomial 99,[9, 24, 415],⟨areaIndex (1,5,9),true,(379481/500000)⟩⟩, .regular ⟨.polynomial 100,[432, 35, 81],⟨areaIndex (2,3,5),true,(792533/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[433, 66, 21],⟨areaIndex (2,3,8),true,(449393/1000000)⟩⟩, .regular ⟨.polynomial 101,[22, 422, 26],⟨areaIndex (3,8,9),true,(63009/200000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 445, 469, 453, 406],⟨areaIndex (0,1,4),true,(78671/500000)⟩⟩, .regular ⟨.polynomial 102,[454, 439, 20, 445, 21],⟨areaIndex (1,2,6),true,(32923/250000)⟩⟩,
   .regular ⟨.polynomial 7,[447, 440, 446, 442, 22],⟨areaIndex (1,5,6),true,(112833/1000000)⟩⟩, .regular ⟨.polynomial 115,[447, 75, 7, 441, 23],⟨areaIndex (1,6,9),true,(126491/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[46, 41, 437, 436, 328],⟨areaIndex (2,4,9),true,(146621/500000)⟩⟩, .regular ⟨.polynomial 15,[458, 425, 448, 0, 405],⟨areaIndex (2,4,7),true,(79/250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(79/250)⟩, ⟨areaIndex (2,4,9),true,(146621/500000)⟩, ⟨areaIndex (1,6,9),true,(126491/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(112833/1000000)⟩, ⟨areaIndex (1,2,6),true,(32923/250000)⟩, ⟨areaIndex (0,1,4),true,(78671/500000)⟩,
   ⟨areaIndex (3,8,9),true,(63009/200000)⟩, ⟨areaIndex (2,3,8),true,(449393/1000000)⟩, ⟨areaIndex (2,3,5),true,(792533/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(379481/500000)⟩, ⟨areaIndex (1,4,9),true,(357553/500000)⟩, ⟨areaIndex (1,3,5),true,(80559/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 18,[453, 0, 449, 441, 23],⟨areaIndex (1,2,7),true,(314003/1000000)⟩⟩, .regular ⟨.polynomial 18,[454, 1, 450, 442, 241],⟨areaIndex (3,4,7),true,(205407/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[455, 46, 448, 443, 242],⟨areaIndex (3,5,7),true,(235851/1000000)⟩⟩, .regular ⟨.polynomial 116,[456, 77, 38, 444, 243],⟨areaIndex (3,7,8),true,(27951/250000)⟩⟩,
   .regular ⟨.polynomial 120,[457, 430, 453, 433, 27],⟨areaIndex (1,7,9),true,(244673/1000000)⟩⟩, .regular ⟨.polynomial 79,[446, 42, 49, 436, 27],⟨areaIndex (2,6,7),true,(250603/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[42, 431, 40, 442, 34],⟨areaIndex (1,5,8),true,(223859/1000000)⟩⟩, .regular ⟨.polynomial 24,[443, 65, 432, 68, 50, 474, 425],⟨areaIndex (2,8,9),true,(111333/500000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 40, 16, 482, 19, 478, 420],⟨areaIndex (0,3,6),true,(7309/25000)⟩⟩, .regular ⟨.polynomial 25,[468, 41, 447, 483, 460, 479, 421],⟨areaIndex (0,4,6),true,(36457/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 484, 459, 480, 9, 0, 423],⟨areaIndex (0,6,7),true,(207017/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 485, 20, 481, 65, 43, 423],⟨areaIndex (0,6,9),true,(6807/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(6807/40000)⟩, ⟨areaIndex (0,6,7),true,(207017/1000000)⟩, ⟨areaIndex (0,4,6),true,(36457/200000)⟩,
   ⟨areaIndex (0,3,6),true,(7309/25000)⟩, ⟨areaIndex (2,8,9),true,(111333/500000)⟩, ⟨areaIndex (1,5,8),true,(223859/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(250603/1000000)⟩, ⟨areaIndex (1,7,9),true,(244673/1000000)⟩, ⟨areaIndex (3,7,8),true,(27951/250000)⟩,
   ⟨areaIndex (3,5,7),true,(235851/1000000)⟩, ⟨areaIndex (3,4,7),true,(205407/1000000)⟩, ⟨areaIndex (1,2,7),true,(314003/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 28,[10, 33, 461, 479, 465, 83, 422],⟨areaIndex (0,7,8),true,(16799/125000)⟩⟩, .regular ⟨.polynomial 105,[80, 472, 446, 464, 56, 462, 419],⟨areaIndex (2,5,7),true,(466793/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[60, 420, 81, 473, 447, 465, 463],⟨areaIndex (2,5,9),false,(269667/500000)⟩⟩, .regular ⟨.polynomial 117,[79, 453, 30, 474, 490, 63, 424],⟨areaIndex (0,2,4),true,(128137/250000)⟩⟩,
   .regular ⟨.polynomial 34,[491, 10, 462, 486, 30, 20, 438],⟨areaIndex (2,5,6),true,(131523/500000)⟩⟩, .regular ⟨.polynomial 107,[81, 3, 32, 16, 492, 458, 426],⟨areaIndex (0,2,7),true,(47221/125000)⟩⟩,
   .regular ⟨.polynomial 36,[467, 10, 444, 54, 13, 455, 424],⟨areaIndex (2,7,8),true,(253777/1000000)⟩⟩, .regular ⟨.polynomial 86,[36, 17, 3, 472, 24, 460, 432],⟨areaIndex (0,3,7),true,(87313/500000)⟩⟩,
   .regular ⟨.polynomial 121,[37, 89, 32, 487, 495, 27, 40],⟨areaIndex (0,2,5),true,(330033/1000000)⟩⟩, .regular ⟨.polynomial 122,[85, 448, 36, 469, 496, 39, 430],⟨areaIndex (0,4,8),true,(6831/62500)⟩⟩,
   .regular ⟨.polynomial 38,[471, 447, 448, 15, 17, 449, 428],⟨areaIndex (5,7,8),true,(63727/500000)⟩⟩, .regular ⟨.polynomial 89,[71, 448, 65, 459, 462, 450, 303],⟨areaIndex (3,5,8),true,(119177/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(119177/500000)⟩, ⟨areaIndex (5,7,8),true,(63727/500000)⟩, ⟨areaIndex (0,4,8),true,(6831/62500)⟩,
   ⟨areaIndex (0,2,5),true,(330033/1000000)⟩, ⟨areaIndex (0,3,7),true,(87313/500000)⟩, ⟨areaIndex (2,7,8),true,(253777/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47221/125000)⟩, ⟨areaIndex (2,5,6),true,(131523/500000)⟩, ⟨areaIndex (0,2,4),true,(128137/250000)⟩,
   ⟨areaIndex (2,5,9),false,(269667/500000)⟩, ⟨areaIndex (2,5,7),true,(466793/1000000)⟩, ⟨areaIndex (0,7,8),true,(16799/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 39,[85, 450, 40, 457, 8, 453, 353],⟨areaIndex (0,7,9),true,(201577/1000000)⟩⟩, .regular ⟨.polynomial 90,[457, 458, 463, 454, 33, 451, 354],⟨areaIndex (5,7,9),true,(15021/100000)⟩⟩,
   .regular ⟨.polynomial 40,[74, 451, 458, 18, 464, 32, 356],⟨areaIndex (4,8,9),true,(5661/31250)⟩⟩, .regular ⟨.polynomial 41,[501, 497, 31],⟨areaIndex (0,1,2),true,(79423/250000)⟩⟩,
   .regular ⟨.polynomial 91,[502, 19, 482],⟨areaIndex (0,1,3),true,(11959/25000)⟩⟩, .regular ⟨.polynomial 42,[503, 18, 473],⟨areaIndex (0,1,7),true,(393017/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[504, 18, 32],⟨areaIndex (0,1,9),true,(194833/500000)⟩⟩, .regular ⟨.polynomial 108,[13, 11, 472],⟨areaIndex (0,2,3),true,(322697/500000)⟩⟩,
   .regular ⟨.polynomial 44,[499, 10, 50],⟨areaIndex (0,3,4),true,(431533/1000000)⟩⟩, .regular ⟨.polynomial 92,[500, 64, 9],⟨areaIndex (0,3,5),true,(464513/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 9, 463],⟨areaIndex (0,3,9),true,(469203/1000000)⟩⟩, .regular ⟨.polynomial 93,[13, 22, 62],⟨areaIndex (0,4,7),true,(207893/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(207893/500000)⟩, ⟨areaIndex (0,3,9),true,(469203/1000000)⟩, ⟨areaIndex (0,3,5),true,(464513/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(431533/1000000)⟩, ⟨areaIndex (0,2,3),true,(322697/500000)⟩, ⟨areaIndex (0,1,9),true,(194833/500000)⟩,
   ⟨areaIndex (0,1,7),true,(393017/1000000)⟩, ⟨areaIndex (0,1,3),true,(11959/25000)⟩, ⟨areaIndex (0,1,2),true,(79423/250000)⟩,
   ⟨areaIndex (4,8,9),true,(5661/31250)⟩, ⟨areaIndex (5,7,9),true,(15021/100000)⟩, ⟨areaIndex (0,7,9),true,(201577/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 47,[67, 23, 13],⟨areaIndex (0,5,7),true,(79001/200000)⟩⟩, .regular ⟨.polynomial 49,[36, 490, 478],⟨areaIndex (1,2,3),true,(500003/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[497, 444, 39],⟨areaIndex (1,2,9),true,(138977/1000000)⟩⟩, .regular ⟨.polynomial 110,[63, 488, 37],⟨areaIndex (1,3,4),true,(363031/500000)⟩⟩,
   .regular ⟨.polynomial 111,[494, 43, 79],⟨areaIndex (1,3,5),true,(805687/1000000)⟩⟩, .regular ⟨.polynomial 51,[494, 36, 470],⟨areaIndex (1,3,9),true,(430673/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[35, 76, 467],⟨areaIndex (1,5,9),true,(762393/1000000)⟩⟩, .regular ⟨.polynomial 52,[484, 43, 41],⟨areaIndex (2,3,4),true,(614407/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[485, 30, 41],⟨areaIndex (2,3,5),true,(198911/250000)⟩⟩, .regular ⟨.polynomial 95,[375, 486, 42],⟨areaIndex (2,5,7),false,(578149/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[376, 482, 22],⟨areaIndex (2,3,8),false,(287823/500000)⟩⟩, .regular ⟨.polynomial 96,[488, 28, 43],⟨areaIndex (2,3,8),true,(458581/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(458581/1000000)⟩, ⟨areaIndex (2,3,8),false,(287823/500000)⟩, ⟨areaIndex (2,5,7),false,(578149/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(198911/250000)⟩, ⟨areaIndex (2,3,4),true,(614407/1000000)⟩, ⟨areaIndex (1,5,9),true,(762393/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(430673/1000000)⟩, ⟨areaIndex (1,3,5),true,(805687/1000000)⟩, ⟨areaIndex (1,3,4),true,(363031/500000)⟩,
   ⟨areaIndex (1,2,9),true,(138977/1000000)⟩, ⟨areaIndex (1,2,3),true,(500003/1000000)⟩, ⟨areaIndex (0,5,7),true,(79001/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 54,[484, 29, 25],⟨areaIndex (2,5,7),true,(474231/1000000)⟩⟩, .regular ⟨.polynomial 55,[485, 41, 474],⟨areaIndex (2,5,9),true,(204333/500000)⟩⟩,
   .regular ⟨.polynomial 56,[48, 479, 476],⟨areaIndex (3,4,9),true,(391407/1000000)⟩⟩, .regular ⟨.polynomial 63,[6],⟨areaIndex (3,4,5),false,(51089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[475, 56, 522, 526, 19, 12, 8],⟨areaIndex (3,4,6),true,(534987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[476, 57, 523, 527, 19, 12, 8],⟨areaIndex (3,5,6),true,(305101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[477, 58, 524, 528, 18, 503, 54],⟨areaIndex (4,6,7),true,(428533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[478, 59, 525, 529, 18, 501, 6],⟨areaIndex (5,6,7),true,(238483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[477, 497, 36, 38, 521, 494, 488],⟨areaIndex (4,5,7),true,(6519/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[476, 75, 35, 524, 29, 19, 516],⟨areaIndex (1,2,8),true,(412889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[477, 76, 36, 525, 28, 511, 507],⟨areaIndex (1,7,8),true,(9659/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[477, 35, 90, 526, 28, 17, 16],⟨areaIndex (1,8,9),true,(227299/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(227299/500000)⟩, ⟨areaIndex (1,7,8),true,(9659/31250)⟩, ⟨areaIndex (1,2,8),true,(412889/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6519/50000)⟩, ⟨areaIndex (5,6,7),true,(238483/500000)⟩, ⟨areaIndex (4,6,7),true,(428533/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(305101/500000)⟩, ⟨areaIndex (3,4,6),true,(534987/1000000)⟩, ⟨areaIndex (3,4,5),false,(51089/250000)⟩,
   ⟨areaIndex (3,4,9),true,(391407/1000000)⟩, ⟨areaIndex (2,5,9),true,(204333/500000)⟩, ⟨areaIndex (2,5,7),true,(474231/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,8, false⟩,[474, 501, 513, 59, 2, 13],⟨areaIndex (2,7,8),false,(356007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[474, 498, 509, 3, 56, 494, 487],⟨areaIndex (7,8,9),true,(28079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[472, 9, 512, 516, 537, 28, 527],⟨areaIndex (0,5,6),true,(13397/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,1,2, false⟩,[89, 8, 507, 513, 522, 62],⟨areaIndex (1,2,6),true,(667/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, true⟩,[90, 91, 5, 512, 517, 62],⟨areaIndex (3,7,8),true,(113121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[469, 490, 5, 58, 514, 8, 491],⟨areaIndex (4,7,8),true,(17253/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[395, 64, 66, 507, 479, 476],⟨areaIndex (1,4,7),false,(702319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[397, 64, 18, 508, 481, 26],⟨areaIndex (1,3,7),false,(82747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[398, 65, 19, 509, 397, 16],⟨areaIndex (3,4,7),false,(145523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[399, 66, 20, 510, 399],⟨areaIndex (3,5,7),false,(339769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[400, 46, 506, 22, 42, 41, 545],⟨areaIndex (0,1,8),true,(4789/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[25, 48, 52, 507, 50, 34],⟨areaIndex (0,5,8),true,(17037/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17037/125000)⟩, ⟨areaIndex (0,1,8),true,(4789/25000)⟩, ⟨areaIndex (3,5,7),false,(339769/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(145523/500000)⟩, ⟨areaIndex (1,3,7),false,(82747/500000)⟩, ⟨areaIndex (1,4,7),false,(702319/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(17253/100000)⟩, ⟨areaIndex (3,7,8),true,(113121/1000000)⟩, ⟨areaIndex (1,2,6),true,(667/5000)⟩,
   ⟨areaIndex (0,5,6),true,(13397/100000)⟩, ⟨areaIndex (7,8,9),true,(28079/250000)⟩, ⟨areaIndex (2,7,8),false,(356007/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[26, 49, 53, 508, 34, 481, 525],⟨areaIndex (1,3,8),false,(96969/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[58, 498, 65, 509, 29, 505, 22],⟨areaIndex (3,4,8),true,(58591/250000)⟩⟩,
   .regular ⟨.polynomial 68,[548, 544, 10],⟨areaIndex (0,1,2),true,(1597/5000)⟩⟩, .regular ⟨.polynomial 69,[542, 53, 1],⟨areaIndex (0,3,4),true,(21833/50000)⟩⟩,
   .regular ⟨.polynomial 97,[543, 4, 52],⟨areaIndex (0,3,5),true,(9353/20000)⟩⟩, .regular ⟨.polynomial 70,[5, 64, 54],⟨areaIndex (0,5,7),true,(199071/500000)⟩⟩,
   .regular ⟨.polynomial 118,[14, 81, 61],⟨areaIndex (1,2,5),true,(509279/1000000)⟩⟩, .regular ⟨.polynomial 98,[533, 82, 25],⟨areaIndex (1,3,5),true,(163207/200000)⟩⟩,
   .regular ⟨.polynomial 113,[528, 20, 53],⟨areaIndex (1,4,9),true,(583/800)⟩⟩, .regular ⟨.polynomial 99,[74, 21, 506],⟨areaIndex (1,5,9),true,(771457/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[523, 33, 79],⟨areaIndex (2,3,5),true,(401541/500000)⟩⟩, .regular ⟨.polynomial 119,[524, 64, 18],⟨areaIndex (2,3,8),true,(229949/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(229949/500000)⟩, ⟨areaIndex (2,3,5),true,(401541/500000)⟩, ⟨areaIndex (1,5,9),true,(771457/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(583/800)⟩, ⟨areaIndex (1,3,5),true,(163207/200000)⟩, ⟨areaIndex (1,2,5),true,(509279/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(199071/500000)⟩, ⟨areaIndex (0,3,5),true,(9353/20000)⟩, ⟨areaIndex (0,3,4),true,(21833/50000)⟩,
   ⟨areaIndex (0,1,2),true,(1597/5000)⟩, ⟨areaIndex (3,4,8),true,(58591/250000)⟩, ⟨areaIndex (1,3,8),false,(96969/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 101,[19, 513, 22],⟨areaIndex (3,8,9),true,(318437/1000000)⟩⟩, .regular ⟨.polynomial 73,[10, 536, 560, 544, 497],⟨areaIndex (0,1,4),true,(39439/250000)⟩⟩,
   .regular ⟨.polynomial 102,[545, 530, 85, 536, 19],⟨areaIndex (1,2,6),true,(66739/500000)⟩⟩, .regular ⟨.polynomial 7,[538, 531, 537, 533, 20],⟨areaIndex (1,5,6),true,(112899/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[538, 83, 7, 532, 21],⟨areaIndex (1,6,9),true,(128899/1000000)⟩⟩, .regular ⟨.polynomial 103,[45, 39, 528, 527, 419],⟨areaIndex (2,4,9),true,(1909/6250)⟩⟩,
   .regular ⟨.polynomial 15,[549, 516, 539, 0, 496],⟨areaIndex (2,4,7),true,(16299/50000)⟩⟩, .regular ⟨.polynomial 77,[12, 68, 537, 527, 45],⟨areaIndex (1,5,8),true,(223907/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[545, 1, 541, 533, 23],⟨areaIndex (1,2,7),true,(325921/1000000)⟩⟩, .regular ⟨.polynomial 18,[546, 2, 542, 534, 333],⟨areaIndex (3,4,7),true,(51859/250000)⟩⟩,
   .regular ⟨.polynomial 78,[547, 45, 540, 535, 334],⟨areaIndex (3,5,7),true,(237587/1000000)⟩⟩, .regular ⟨.polynomial 116,[548, 76, 36, 536, 335],⟨areaIndex (3,7,8),true,(114471/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(114471/1000000)⟩, ⟨areaIndex (3,5,7),true,(237587/1000000)⟩, ⟨areaIndex (3,4,7),true,(51859/250000)⟩,
   ⟨areaIndex (1,2,7),true,(325921/1000000)⟩, ⟨areaIndex (1,5,8),true,(223907/1000000)⟩, ⟨areaIndex (2,4,7),true,(16299/50000)⟩,
   ⟨areaIndex (2,4,9),true,(1909/6250)⟩, ⟨areaIndex (1,6,9),true,(128899/1000000)⟩, ⟨areaIndex (1,5,6),true,(112899/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(66739/500000)⟩, ⟨areaIndex (0,1,4),true,(39439/250000)⟩, ⟨areaIndex (3,8,9),true,(318437/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 120,[549, 522, 545, 525, 27],⟨areaIndex (1,7,9),true,(10059/40000)⟩⟩, .regular ⟨.polynomial 79,[538, 41, 48, 528, 27],⟨areaIndex (2,6,7),true,(260357/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[27, 24, 565, 546, 25],⟨areaIndex (0,4,8),true,(55217/500000)⟩⟩, .regular ⟨.polynomial 125,[28, 75, 566, 7, 26],⟨areaIndex (0,5,8),true,(137121/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[42, 77, 41, 536, 39],⟨areaIndex (1,5,8),true,(228561/1000000)⟩⟩, .regular ⟨.polynomial 24,[537, 66, 526, 69, 51, 568, 519],⟨areaIndex (2,8,9),true,(114627/500000)⟩⟩,
   .regular ⟨.polynomial 80,[64, 39, 19, 576, 22, 572, 514],⟨areaIndex (0,3,6),true,(148971/500000)⟩⟩, .regular ⟨.polynomial 25,[562, 40, 541, 577, 554, 573, 515],⟨areaIndex (0,4,6),true,(11441/62500)⟩⟩,
   .regular ⟨.polynomial 26,[13, 578, 553, 574, 11, 0, 517],⟨areaIndex (0,6,7),true,(211607/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 579, 23, 575, 66, 42, 517],⟨areaIndex (0,6,9),true,(43949/250000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 35, 555, 573, 559, 7, 516],⟨areaIndex (0,7,8),true,(135831/1000000)⟩⟩, .regular ⟨.polynomial 105,[81, 566, 540, 558, 57, 556, 513],⟨areaIndex (2,5,7),true,(237313/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(237313/500000)⟩, ⟨areaIndex (0,7,8),true,(135831/1000000)⟩, ⟨areaIndex (0,6,9),true,(43949/250000)⟩,
   ⟨areaIndex (0,6,7),true,(211607/1000000)⟩, ⟨areaIndex (0,4,6),true,(11441/62500)⟩, ⟨areaIndex (0,3,6),true,(148971/500000)⟩,
   ⟨areaIndex (2,8,9),true,(114627/500000)⟩, ⟨areaIndex (1,5,8),true,(228561/1000000)⟩, ⟨areaIndex (0,5,8),true,(137121/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(55217/500000)⟩, ⟨areaIndex (2,6,7),true,(260357/1000000)⟩, ⟨areaIndex (1,7,9),true,(10059/40000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 105,[62, 514, 82, 567, 541, 559, 557],⟨areaIndex (2,5,9),false,(669/1250)⟩⟩, .regular ⟨.polynomial 117,[80, 547, 32, 568, 584, 65, 518],⟨areaIndex (0,2,4),true,(16327/31250)⟩⟩,
   .regular ⟨.polynomial 34,[585, 12, 556, 580, 32, 23, 532],⟨areaIndex (2,5,6),true,(267497/1000000)⟩⟩, .regular ⟨.polynomial 107,[82, 3, 34, 18, 586, 552, 520],⟨areaIndex (0,2,7),true,(393617/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[518, 51, 538, 54, 15, 549, 561],⟨areaIndex (2,8,9),false,(346113/1000000)⟩⟩, .regular ⟨.polynomial 36,[562, 11, 539, 55, 16, 550, 519],⟨areaIndex (2,7,8),true,(260399/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[39, 20, 4, 567, 28, 555, 527],⟨areaIndex (0,3,7),true,(35473/200000)⟩⟩, .regular ⟨.polynomial 121,[40, 91, 36, 582, 590, 31, 42],⟨areaIndex (0,2,5),true,(342921/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[87, 543, 39, 564, 591, 42, 525],⟨areaIndex (0,4,8),true,(111333/1000000)⟩⟩, .regular ⟨.polynomial 38,[566, 542, 543, 16, 20, 544, 523],⟨areaIndex (5,7,8),true,(32179/250000)⟩⟩,
   .regular ⟨.polynomial 89,[74, 543, 67, 554, 557, 545, 398],⟨areaIndex (3,5,8),true,(60587/250000)⟩⟩, .regular ⟨.polynomial 39,[87, 545, 43, 552, 9, 548, 448],⟨areaIndex (0,7,9),true,(103481/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(103481/500000)⟩, ⟨areaIndex (3,5,8),true,(60587/250000)⟩, ⟨areaIndex (5,7,8),true,(32179/250000)⟩,
   ⟨areaIndex (0,4,8),true,(111333/1000000)⟩, ⟨areaIndex (0,2,5),true,(342921/1000000)⟩, ⟨areaIndex (0,3,7),true,(35473/200000)⟩,
   ⟨areaIndex (2,7,8),true,(260399/1000000)⟩, ⟨areaIndex (2,8,9),false,(346113/1000000)⟩, ⟨areaIndex (0,2,7),true,(393617/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(267497/1000000)⟩, ⟨areaIndex (0,2,4),true,(16327/31250)⟩, ⟨areaIndex (2,5,9),false,(669/1250)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 40,[76, 545, 552, 18, 558, 35, 450],⟨areaIndex (4,8,9),true,(184459/1000000)⟩⟩, .regular ⟨.polynomial 41,[595, 591, 34],⟨areaIndex (0,1,2),true,(159739/500000)⟩⟩,
   .regular ⟨.polynomial 91,[596, 19, 576],⟨areaIndex (0,1,3),true,(241971/500000)⟩⟩, .regular ⟨.polynomial 42,[597, 18, 567],⟨areaIndex (0,1,7),true,(397607/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[598, 18, 35],⟨areaIndex (0,1,9),true,(79539/200000)⟩⟩, .regular ⟨.polynomial 108,[13, 10, 566],⟨areaIndex (0,2,3),true,(331991/500000)⟩⟩,
   .regular ⟨.polynomial 44,[593, 9, 52],⟨areaIndex (0,3,4),true,(438697/1000000)⟩⟩, .regular ⟨.polynomial 92,[594, 27, 8],⟨areaIndex (0,3,5),true,(472469/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 8, 557],⟨areaIndex (0,3,9),true,(477327/1000000)⟩⟩, .regular ⟨.polynomial 93,[12, 22, 63],⟨areaIndex (0,4,7),true,(209847/500000)⟩⟩,
   .regular ⟨.polynomial 47,[30, 23, 12],⟨areaIndex (0,5,7),true,(100417/250000)⟩⟩, .regular ⟨.polynomial 49,[38, 584, 572],⟨areaIndex (1,2,3),true,(511921/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(511921/1000000)⟩, ⟨areaIndex (0,5,7),true,(100417/250000)⟩, ⟨areaIndex (0,4,7),true,(209847/500000)⟩,
   ⟨areaIndex (0,3,9),true,(477327/1000000)⟩, ⟨areaIndex (0,3,5),true,(472469/1000000)⟩, ⟨areaIndex (0,3,4),true,(438697/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(331991/500000)⟩, ⟨areaIndex (0,1,9),true,(79539/200000)⟩, ⟨areaIndex (0,1,7),true,(397607/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(241971/500000)⟩, ⟨areaIndex (0,1,2),true,(159739/500000)⟩, ⟨areaIndex (4,8,9),true,(184459/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 109,[591, 538, 42],⟨areaIndex (1,2,9),true,(6047/40000)⟩⟩, .regular ⟨.polynomial 110,[65, 582, 39],⟨areaIndex (1,3,4),true,(367971/500000)⟩⟩,
   .regular ⟨.polynomial 111,[588, 46, 80],⟨areaIndex (1,3,5),true,(816101/1000000)⟩⟩, .regular ⟨.polynomial 51,[588, 38, 564],⟨areaIndex (1,3,9),true,(17499/40000)⟩⟩,
   .regular ⟨.polynomial 127,[585, 542, 39],⟨areaIndex (4,7,9),true,(9721/100000)⟩⟩, .regular ⟨.polynomial 112,[36, 77, 562],⟨areaIndex (1,5,9),true,(776159/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[579, 47, 44],⟨areaIndex (2,3,4),true,(39151/62500)⟩⟩, .regular ⟨.polynomial 52,[468, 580, 45],⟨areaIndex (2,4,7),false,(105141/250000)⟩⟩,
   .regular ⟨.polynomial 95,[581, 32, 45],⟨areaIndex (2,3,5),true,(805213/1000000)⟩⟩, .regular ⟨.polynomial 95,[471, 582, 46],⟨areaIndex (2,5,7),false,(576413/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[472, 578, 23],⟨areaIndex (2,3,8),false,(142913/250000)⟩⟩, .regular ⟨.polynomial 96,[584, 29, 47],⟨areaIndex (2,3,8),true,(46787/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(46787/100000)⟩, ⟨areaIndex (2,3,8),false,(142913/250000)⟩, ⟨areaIndex (2,5,7),false,(576413/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(805213/1000000)⟩, ⟨areaIndex (2,4,7),false,(105141/250000)⟩, ⟨areaIndex (2,3,4),true,(39151/62500)⟩,
   ⟨areaIndex (1,5,9),true,(776159/1000000)⟩, ⟨areaIndex (4,7,9),true,(9721/100000)⟩, ⟨areaIndex (1,3,9),true,(17499/40000)⟩,
   ⟨areaIndex (1,3,5),true,(816101/1000000)⟩, ⟨areaIndex (1,3,4),true,(367971/500000)⟩, ⟨areaIndex (1,2,9),true,(6047/40000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 54,[580, 30, 26],⟨areaIndex (2,5,7),true,(96423/200000)⟩⟩, .regular ⟨.polynomial 55,[581, 43, 570],⟨areaIndex (2,5,9),true,(207627/500000)⟩⟩,
   .regular ⟨.polynomial 56,[52, 575, 9],⟨areaIndex (3,4,9),true,(198823/500000)⟩⟩, .regular ⟨.polynomial 63,[6],⟨areaIndex (3,4,5),false,(194787/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9],⟨areaIndex (2,4,5),false,(23349/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[572, 62, 619, 623, 22, 15, 10],⟨areaIndex (3,4,6),true,(543789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[573, 63, 620, 624, 22, 15, 9],⟨areaIndex (3,5,6),true,(619041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[574, 64, 621, 625, 21, 600, 60],⟨areaIndex (4,6,7),true,(434877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[575, 65, 622, 626, 21, 598, 7],⟨areaIndex (5,6,7),true,(482449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[574, 594, 38, 41, 618, 591, 585],⟨areaIndex (4,5,7),true,(65483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[573, 80, 37, 621, 32, 22, 613],⟨areaIndex (1,2,8),true,(208493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[574, 81, 38, 622, 31, 608, 604],⟨areaIndex (1,7,8),true,(313619/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(313619/1000000)⟩, ⟨areaIndex (1,2,8),true,(208493/500000)⟩, ⟨areaIndex (4,5,7),true,(65483/500000)⟩,
   ⟨areaIndex (5,6,7),true,(482449/1000000)⟩, ⟨areaIndex (4,6,7),true,(434877/1000000)⟩, ⟨areaIndex (3,5,6),true,(619041/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(543789/1000000)⟩, ⟨areaIndex (2,4,5),false,(23349/62500)⟩, ⟨areaIndex (3,4,5),false,(194787/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(198823/500000)⟩, ⟨areaIndex (2,5,9),true,(207627/500000)⟩, ⟨areaIndex (2,5,7),true,(96423/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[574, 37, 56, 623, 31, 20, 18],⟨areaIndex (1,8,9),true,(463481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,8, false⟩,[571, 598, 610, 64, 2, 14],⟨areaIndex (2,7,8),false,(4407/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[568, 8, 608, 612, 633, 30, 623],⟨areaIndex (0,5,6),true,(134847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 6,1,2, false⟩,[92, 7, 603, 609, 618, 66],⟨areaIndex (1,2,6),true,(8441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[564, 585, 3, 59, 609, 6, 23],⟨areaIndex (4,7,8),true,(174843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[490, 67, 70, 602, 574, 571],⟨areaIndex (1,4,7),false,(702001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[492, 67, 17, 603, 582, 581, 627],⟨areaIndex (0,4,7),false,(27559/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[493, 68, 18, 604, 577, 28],⟨areaIndex (1,3,7),false,(15867/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[494, 69, 19, 605, 493, 16],⟨areaIndex (3,4,7),false,(141899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[495, 70, 20, 606, 16, 17],⟨areaIndex (4,5,7),false,(240239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[496, 47, 602, 22, 44, 43, 641],⟨areaIndex (0,1,8),true,(193599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[25, 49, 53, 603, 51, 36],⟨areaIndex (0,5,8),true,(70691/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(70691/500000)⟩, ⟨areaIndex (0,1,8),true,(193599/1000000)⟩, ⟨areaIndex (4,5,7),false,(240239/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(141899/500000)⟩, ⟨areaIndex (1,3,7),false,(15867/100000)⟩, ⟨areaIndex (0,4,7),false,(27559/50000)⟩,
   ⟨areaIndex (1,4,7),false,(702001/1000000)⟩, ⟨areaIndex (4,7,8),true,(174843/1000000)⟩, ⟨areaIndex (1,2,6),true,(8441/62500)⟩,
   ⟨areaIndex (0,5,6),true,(134847/1000000)⟩, ⟨areaIndex (2,7,8),false,(4407/12500)⟩, ⟨areaIndex (1,8,9),true,(463481/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[26, 50, 54, 604, 36, 577, 621],⟨areaIndex (1,3,8),false,(23871/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[60, 594, 67, 605, 30, 601, 22],⟨areaIndex (3,4,8),true,(238627/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[644, 640, 10],⟨areaIndex (0,1,2),true,(10033/31250)⟩⟩, .regular ⟨.polynomial 69,[638, 54, 1],⟨areaIndex (0,3,4),true,(5537/12500)⟩⟩,
   .regular ⟨.polynomial 97,[639, 4, 53],⟨areaIndex (0,3,5),true,(47673/100000)⟩⟩, .regular ⟨.polynomial 118,[13, 85, 62],⟨areaIndex (1,2,5),true,(128863/250000)⟩⟩,
   .regular ⟨.polynomial 98,[628, 86, 23],⟨areaIndex (1,3,5),true,(41247/50000)⟩⟩, .regular ⟨.polynomial 128,[13, 625, 619],⟨areaIndex (4,6,7),false,(516001/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[624, 19, 55],⟨areaIndex (1,4,9),true,(37047/50000)⟩⟩, .regular ⟨.polynomial 99,[76, 20, 602],⟨areaIndex (1,5,9),true,(392521/500000)⟩⟩,
   .regular ⟨.polynomial 100,[619, 33, 83],⟨areaIndex (2,3,5),true,(406351/500000)⟩⟩, .regular ⟨.polynomial 73,[8, 630, 654, 638, 591],⟨areaIndex (0,1,4),true,(39529/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(39529/250000)⟩, ⟨areaIndex (2,3,5),true,(406351/500000)⟩, ⟨areaIndex (1,5,9),true,(392521/500000)⟩,
   ⟨areaIndex (1,4,9),true,(37047/50000)⟩, ⟨areaIndex (4,6,7),false,(516001/1000000)⟩, ⟨areaIndex (1,3,5),true,(41247/50000)⟩,
   ⟨areaIndex (1,2,5),true,(128863/250000)⟩, ⟨areaIndex (0,3,5),true,(47673/100000)⟩, ⟨areaIndex (0,3,4),true,(5537/12500)⟩,
   ⟨areaIndex (0,1,2),true,(10033/31250)⟩, ⟨areaIndex (3,4,8),true,(238627/1000000)⟩, ⟨areaIndex (1,3,8),false,(23871/50000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 102,[639, 624, 87, 630, 18],⟨areaIndex (1,2,6),true,(135117/1000000)⟩⟩, .regular ⟨.polynomial 114,[421, 587, 640, 84, 630],⟨areaIndex (1,2,9),false,(15373/50000)⟩⟩,
   .regular ⟨.polynomial 115,[632, 85, 5, 626, 20],⟨areaIndex (1,6,9),true,(131473/1000000)⟩⟩, .regular ⟨.polynomial 103,[44, 37, 622, 621, 513],⟨areaIndex (2,4,9),true,(315401/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[643, 47, 633, 0, 590],⟨areaIndex (2,4,7),true,(337573/1000000)⟩⟩, .regular ⟨.polynomial 15,[591, 45, 644, 48, 634],⟨areaIndex (2,4,9),false,(416839/1000000)⟩⟩,
   .regular ⟨.polynomial 129,[636, 33, 630, 513, 10],⟨areaIndex (1,5,6),true,(5677/50000)⟩⟩, .regular ⟨.polynomial 18,[640, 2, 636, 628, 22],⟨areaIndex (1,2,7),true,(84511/250000)⟩⟩,
   .regular ⟨.polynomial 18,[641, 3, 637, 629, 428],⟨areaIndex (3,4,7),true,(104897/500000)⟩⟩, .regular ⟨.polynomial 78,[642, 44, 635, 630, 429],⟨areaIndex (3,5,7),true,(23919/100000)⟩⟩,
   .regular ⟨.polynomial 130,[643, 29, 34, 1, 28],⟨areaIndex (3,7,8),true,(14611/125000)⟩⟩, .regular ⟨.polynomial 120,[644, 54, 640, 620, 26],⟨areaIndex (1,7,9),true,(259277/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(259277/1000000)⟩, ⟨areaIndex (3,7,8),true,(14611/125000)⟩, ⟨areaIndex (3,5,7),true,(23919/100000)⟩,
   ⟨areaIndex (3,4,7),true,(104897/500000)⟩, ⟨areaIndex (1,2,7),true,(84511/250000)⟩, ⟨areaIndex (1,5,6),true,(5677/50000)⟩,
   ⟨areaIndex (2,4,9),false,(416839/1000000)⟩, ⟨areaIndex (2,4,7),true,(337573/1000000)⟩, ⟨areaIndex (2,4,9),true,(315401/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(131473/1000000)⟩, ⟨areaIndex (1,2,9),false,(15373/50000)⟩, ⟨areaIndex (1,2,6),true,(135117/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 124,[25, 22, 659, 640, 23],⟨areaIndex (0,4,8),true,(114881/1000000)⟩⟩, .regular ⟨.polynomial 125,[26, 74, 660, 92, 24],⟨areaIndex (0,5,8),true,(142797/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[39, 619, 37, 630, 81],⟨areaIndex (1,5,8),true,(11829/50000)⟩⟩, .regular ⟨.polynomial 24,[631, 66, 620, 69, 49, 662, 613],⟨areaIndex (2,8,9),true,(46853/200000)⟩⟩,
   .regular ⟨.polynomial 80,[64, 37, 17, 670, 21, 666, 608],⟨areaIndex (0,3,6),true,(303103/1000000)⟩⟩, .regular ⟨.polynomial 25,[656, 38, 635, 671, 648, 667, 609],⟨areaIndex (0,4,6),true,(18389/100000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 672, 647, 668, 10, 0, 611],⟨areaIndex (0,6,7),true,(216509/1000000)⟩⟩, .regular ⟨.polynomial 27,[53, 673, 21, 669, 66, 40, 611],⟨areaIndex (0,6,9),true,(36157/200000)⟩⟩,
   .regular ⟨.polynomial 105,[58, 606, 633, 651, 54, 649, 659],⟨areaIndex (5,7,9),false,(134017/500000)⟩⟩, .regular ⟨.polynomial 117,[78, 639, 28, 660, 676, 62, 610],⟨areaIndex (0,2,4),true,(531567/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[608, 60, 65, 28, 10, 640, 651],⟨areaIndex (2,5,9),false,(264053/500000)⟩⟩, .regular ⟨.polynomial 85,[652, 57, 66, 29, 11, 641, 609],⟨areaIndex (2,5,7),true,(121021/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(121021/250000)⟩, ⟨areaIndex (2,5,9),false,(264053/500000)⟩, ⟨areaIndex (0,2,4),true,(531567/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(134017/500000)⟩, ⟨areaIndex (0,6,9),true,(36157/200000)⟩, ⟨areaIndex (0,6,7),true,(216509/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(18389/100000)⟩, ⟨areaIndex (0,3,6),true,(303103/1000000)⟩, ⟨areaIndex (2,8,9),true,(46853/200000)⟩,
   ⟨areaIndex (1,5,8),true,(11829/50000)⟩, ⟨areaIndex (0,5,8),true,(142797/1000000)⟩, ⟨areaIndex (0,4,8),true,(114881/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 107,[81, 0, 31, 16, 679, 645, 613],⟨areaIndex (0,2,7),true,(409809/1000000)⟩⟩, .regular ⟨.polynomial 36,[611, 47, 68, 50, 13, 642, 654],⟨areaIndex (2,8,9),false,(21111/62500)⟩⟩,
   .regular ⟨.polynomial 36,[655, 10, 69, 51, 14, 643, 612],⟨areaIndex (2,7,8),true,(267873/1000000)⟩⟩, .regular ⟨.polynomial 86,[36, 18, 5, 660, 27, 648, 620],⟨areaIndex (0,3,7),true,(180077/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[85, 47, 675, 657, 41, 19, 45],⟨areaIndex (1,3,8),true,(3443/10000)⟩⟩, .regular ⟨.polynomial 38,[658, 634, 72, 14, 17, 636, 615],⟨areaIndex (5,7,8),true,(16453/125000)⟩⟩,
   .regular ⟨.polynomial 89,[71, 635, 63, 646, 649, 637, 24],⟨areaIndex (3,5,8),true,(9969/40000)⟩⟩, .regular ⟨.polynomial 39,[85, 74, 39, 644, 9, 640, 540],⟨areaIndex (0,7,9),true,(26903/125000)⟩⟩,
   .regular ⟨.polynomial 90,[541, 11, 644, 645, 650, 641, 33],⟨areaIndex (4,7,9),false,(97611/500000)⟩⟩, .regular ⟨.polynomial 41,[687, 683, 32],⟨areaIndex (0,1,2),true,(321117/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[688, 17, 668],⟨areaIndex (0,1,3),true,(489103/1000000)⟩⟩, .regular ⟨.polynomial 42,[689, 16, 659],⟨areaIndex (0,1,7),true,(402509/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(402509/1000000)⟩, ⟨areaIndex (0,1,3),true,(489103/1000000)⟩, ⟨areaIndex (0,1,2),true,(321117/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(97611/500000)⟩, ⟨areaIndex (0,7,9),true,(26903/125000)⟩, ⟨areaIndex (3,5,8),true,(9969/40000)⟩,
   ⟨areaIndex (5,7,8),true,(16453/125000)⟩, ⟨areaIndex (1,3,8),true,(3443/10000)⟩, ⟨areaIndex (0,3,7),true,(180077/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(267873/1000000)⟩, ⟨areaIndex (2,8,9),false,(21111/62500)⟩, ⟨areaIndex (0,2,7),true,(409809/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 43,[690, 16, 33],⟨areaIndex (0,1,9),true,(202629/500000)⟩⟩, .regular ⟨.polynomial 108,[12, 9, 658],⟨areaIndex (0,2,3),true,(341443/500000)⟩⟩,
   .regular ⟨.polynomial 44,[685, 25, 48],⟨areaIndex (0,3,4),true,(111627/250000)⟩⟩, .regular ⟨.polynomial 92,[686, 25, 8],⟨areaIndex (0,3,5),true,(242511/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 8, 649],⟨areaIndex (0,3,9),true,(488301/1000000)⟩⟩, .regular ⟨.polynomial 49,[33, 674, 662],⟨areaIndex (1,2,3),true,(131011/250000)⟩⟩,
   .regular ⟨.polynomial 94,[635, 671, 82],⟨areaIndex (1,2,7),false,(456783/1000000)⟩⟩, .regular ⟨.polynomial 109,[682, 629, 39],⟨areaIndex (1,2,9),true,(10071/62500)⟩⟩,
   .regular ⟨.polynomial 110,[60, 673, 35],⟨areaIndex (1,3,4),true,(186281/250000)⟩⟩, .regular ⟨.polynomial 131,[16, 30, 14],⟨areaIndex (1,3,5),true,(166021/200000)⟩⟩,
   .regular ⟨.polynomial 51,[679, 34, 655],⟨areaIndex (1,3,9),true,(445277/1000000)⟩⟩, .regular ⟨.polynomial 132,[676, 542, 61],⟨areaIndex (1,4,5),false,(178937/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(178937/500000)⟩, ⟨areaIndex (1,3,9),true,(445277/1000000)⟩, ⟨areaIndex (1,3,5),true,(166021/200000)⟩,
   ⟨areaIndex (1,3,4),true,(186281/250000)⟩, ⟨areaIndex (1,2,9),true,(10071/62500)⟩, ⟨areaIndex (1,2,7),false,(456783/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(131011/250000)⟩, ⟨areaIndex (0,3,9),true,(488301/1000000)⟩, ⟨areaIndex (0,3,5),true,(242511/500000)⟩,
   ⟨areaIndex (0,3,4),true,(111627/250000)⟩, ⟨areaIndex (0,2,3),true,(341443/500000)⟩, ⟨areaIndex (0,1,9),true,(202629/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 127,[677, 36, 15],⟨areaIndex (1,4,9),true,(151611/200000)⟩⟩, .regular ⟨.polynomial 127,[678, 635, 37],⟨areaIndex (4,7,9),true,(26253/250000)⟩⟩,
   .regular ⟨.polynomial 112,[35, 73, 655],⟨areaIndex (1,5,9),true,(793061/1000000)⟩⟩, .regular ⟨.polynomial 52,[672, 46, 42],⟨areaIndex (2,3,4),true,(640367/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[561, 673, 43],⟨areaIndex (2,4,7),false,(209103/500000)⟩⟩, .regular ⟨.polynomial 95,[674, 29, 43],⟨areaIndex (2,3,5),true,(408137/500000)⟩⟩,
   .regular ⟨.polynomial 96,[675, 27, 43],⟨areaIndex (2,3,8),true,(477761/1000000)⟩⟩, .regular ⟨.polynomial 54,[671, 28, 25],⟨areaIndex (2,5,7),true,(492497/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[672, 40, 661],⟨areaIndex (2,5,9),true,(84053/200000)⟩⟩, .regular ⟨.polynomial 56,[48, 666, 7],⟨areaIndex (3,4,9),true,(203903/500000)⟩⟩,
   .regular ⟨.polynomial 133,[16],⟨areaIndex (1,2,5),true,(131011/250000)⟩⟩, .regular ⟨.polynomial 63,[5],⟨areaIndex (3,4,5),false,(91863/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(91863/500000)⟩, ⟨areaIndex (1,2,5),true,(131011/250000)⟩, ⟨areaIndex (3,4,9),true,(203903/500000)⟩,
   ⟨areaIndex (2,5,9),true,(84053/200000)⟩, ⟨areaIndex (2,5,7),true,(492497/1000000)⟩, ⟨areaIndex (2,3,8),true,(477761/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(408137/500000)⟩, ⟨areaIndex (2,4,7),false,(209103/500000)⟩, ⟨areaIndex (2,3,4),true,(640367/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(793061/1000000)⟩, ⟨areaIndex (4,7,9),true,(26253/250000)⟩, ⟨areaIndex (1,4,9),true,(151611/200000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 64,[8],⟨areaIndex (2,4,5),false,(359633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[664, 60, 711, 715, 22, 16, 9],⟨areaIndex (3,4,6),true,(138307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[665, 61, 712, 716, 22, 16, 8],⟨areaIndex (3,5,6),true,(126317/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[664, 684, 35, 38, 708, 681, 675],⟨areaIndex (4,5,7),true,(131547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[663, 74, 51, 711, 30, 22, 703],⟨areaIndex (1,2,8),true,(6588/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[664, 75, 52, 712, 29, 698, 694],⟨areaIndex (1,7,8),true,(317897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[664, 35, 52, 713, 29, 19, 15],⟨areaIndex (1,8,9),true,(472871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[660, 684, 695, 2, 55, 680, 17],⟨areaIndex (7,8,9),true,(15139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[658, 6, 698, 702, 723, 28, 713],⟨areaIndex (0,5,6),true,(136231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, true⟩,[87, 88, 3, 697, 702, 60],⟨areaIndex (3,7,8),true,(59083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[654, 675, 3, 55, 699, 6, 20],⟨areaIndex (4,7,8),true,(178473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[580, 62, 66, 692, 664, 661],⟨areaIndex (1,4,7),false,(701631/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(701631/1000000)⟩, ⟨areaIndex (4,7,8),true,(178473/1000000)⟩, ⟨areaIndex (3,7,8),true,(59083/500000)⟩,
   ⟨areaIndex (0,5,6),true,(136231/1000000)⟩, ⟨areaIndex (7,8,9),true,(15139/125000)⟩, ⟨areaIndex (1,8,9),true,(472871/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(317897/1000000)⟩, ⟨areaIndex (1,2,8),true,(6588/15625)⟩, ⟨areaIndex (4,5,7),true,(131547/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(126317/200000)⟩, ⟨areaIndex (3,4,6),true,(138307/250000)⟩, ⟨areaIndex (2,4,5),false,(359633/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, false⟩,[581, 63, 67, 693, 582, 11],⟨areaIndex (2,5,7),false,(572481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[583, 63, 17, 694, 31, 14],⟨areaIndex (1,2,7),true,(169143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[584, 64, 18, 695, 668, 28],⟨areaIndex (1,3,7),false,(149653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[585, 65, 19, 696, 694, 18],⟨areaIndex (2,7,9),true,(9359/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[586, 66, 20, 697, 585, 16],⟨areaIndex (3,4,7),false,(274411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[587, 67, 21, 698, 16, 17],⟨areaIndex (4,5,7),false,(113621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[588, 47, 694, 23, 44, 43, 733],⟨areaIndex (0,1,8),true,(24537/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[6, 49, 52, 695, 37, 668, 712],⟨areaIndex (1,3,8),false,(463531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[57, 685, 64, 696, 28, 692, 22],⟨areaIndex (3,4,8),true,(244829/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 714, 702],⟨areaIndex (1,2,3),true,(262143/500000)⟩⟩,
   .regular ⟨.polynomial 98,[716, 75, 19],⟨areaIndex (1,3,5),true,(1341/1600)⟩⟩, .regular ⟨.polynomial 99,[68, 16, 688],⟨areaIndex (1,5,9),true,(802451/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(802451/1000000)⟩, ⟨areaIndex (1,3,5),true,(1341/1600)⟩, ⟨areaIndex (1,2,3),true,(262143/500000)⟩,
   ⟨areaIndex (3,4,8),true,(244829/1000000)⟩, ⟨areaIndex (1,3,8),false,(463531/1000000)⟩, ⟨areaIndex (0,1,8),true,(24537/125000)⟩,
   ⟨areaIndex (4,5,7),false,(113621/500000)⟩, ⟨areaIndex (3,4,7),false,(274411/1000000)⟩, ⟨areaIndex (2,7,9),true,(9359/100000)⟩,
   ⟨areaIndex (1,3,7),false,(149653/1000000)⟩, ⟨areaIndex (1,2,7),true,(169143/500000)⟩, ⟨areaIndex (2,5,7),false,(572481/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 100,[705, 28, 74],⟨areaIndex (2,3,5),true,(824687/1000000)⟩⟩, .regular ⟨.polynomial 101,[15, 694, 17],⟨areaIndex (3,8,9),true,(166139/500000)⟩⟩,
   .regular ⟨.polynomial 5,[725, 2, 84, 38, 672],⟨areaIndex (1,2,5),true,(526803/1000000)⟩⟩, .regular ⟨.polynomial 102,[726, 711, 13, 717, 15],⟨areaIndex (1,2,6),true,(136827/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[45, 674, 727, 76, 717],⟨areaIndex (1,2,9),false,(149521/500000)⟩⟩, .regular ⟨.polynomial 134,[720, 77, 718, 5, 675],⟨areaIndex (1,5,7),true,(704993/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[720, 78, 41, 714, 18],⟨areaIndex (1,6,9),true,(26969/200000)⟩⟩, .regular ⟨.polynomial 103,[39, 34, 710, 709, 601],⟨areaIndex (2,4,9),true,(162663/500000)⟩⟩,
   .regular ⟨.polynomial 135,[678, 601, 47, 0, 731],⟨areaIndex (3,4,9),false,(66497/125000)⟩⟩, .regular ⟨.polynomial 15,[732, 43, 722, 1, 679],⟨areaIndex (2,4,7),true,(352077/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[680, 41, 733, 44, 723],⟨areaIndex (2,4,9),false,(81231/200000)⟩⟩, .regular ⟨.polynomial 18,[728, 1, 724, 716, 18],⟨areaIndex (1,2,7),true,(354523/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(354523/1000000)⟩, ⟨areaIndex (2,4,9),false,(81231/200000)⟩, ⟨areaIndex (2,4,7),true,(352077/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(66497/125000)⟩, ⟨areaIndex (2,4,9),true,(162663/500000)⟩, ⟨areaIndex (1,6,9),true,(26969/200000)⟩,
   ⟨areaIndex (1,5,7),true,(704993/1000000)⟩, ⟨areaIndex (1,2,9),false,(149521/500000)⟩, ⟨areaIndex (1,2,6),true,(136827/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(526803/1000000)⟩, ⟨areaIndex (3,8,9),true,(166139/500000)⟩, ⟨areaIndex (2,3,5),true,(824687/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 18,[729, 2, 725, 717, 53],⟨areaIndex (3,4,7),true,(106489/500000)⟩⟩, .regular ⟨.polynomial 78,[730, 41, 7, 718, 54],⟨areaIndex (3,5,7),true,(121903/500000)⟩⟩,
   .regular ⟨.polynomial 130,[731, 27, 32, 1, 26],⟨areaIndex (3,7,8),true,(15019/125000)⟩⟩, .regular ⟨.polynomial 120,[732, 49, 728, 708, 22],⟨areaIndex (1,7,9),true,(270791/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[21, 19, 747, 728, 20],⟨areaIndex (0,4,8),true,(122339/1000000)⟩⟩, .regular ⟨.polynomial 125,[22, 70, 748, 86, 21],⟨areaIndex (0,5,8),true,(153007/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[37, 707, 35, 718, 76],⟨areaIndex (1,5,8),true,(246283/1000000)⟩⟩, .regular ⟨.polynomial 24,[719, 62, 708, 65, 46, 750, 701],⟨areaIndex (2,8,9),true,(59879/250000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 35, 19, 758, 21, 754, 696],⟨areaIndex (0,3,6),true,(61917/200000)⟩⟩, .regular ⟨.polynomial 27,[48, 759, 21, 755, 61, 36, 697],⟨areaIndex (0,6,9),true,(37157/200000)⟩⟩,
   .regular ⟨.polynomial 105,[33, 692, 30, 737, 49, 735, 745],⟨areaIndex (5,7,9),false,(129041/500000)⟩⟩, .regular ⟨.polynomial 85,[736, 50, 57, 20, 7, 725, 693],⟨areaIndex (2,5,7),true,(498117/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(498117/1000000)⟩, ⟨areaIndex (5,7,9),false,(129041/500000)⟩, ⟨areaIndex (0,6,9),true,(37157/200000)⟩,
   ⟨areaIndex (0,3,6),true,(61917/200000)⟩, ⟨areaIndex (2,8,9),true,(59879/250000)⟩, ⟨areaIndex (1,5,8),true,(246283/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153007/1000000)⟩, ⟨areaIndex (0,4,8),true,(122339/1000000)⟩, ⟨areaIndex (1,7,9),true,(270791/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(15019/125000)⟩, ⟨areaIndex (3,5,7),true,(121903/500000)⟩, ⟨areaIndex (3,4,7),true,(106489/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 36,[737, 4, 58, 43, 8, 725, 694],⟨areaIndex (2,7,8),true,(138921/500000)⟩⟩, .regular ⟨.polynomial 38,[738, 714, 59, 6, 9, 716, 695],⟨areaIndex (5,7,8),true,(17033/125000)⟩⟩,
   .regular ⟨.polynomial 89,[58, 715, 52, 726, 729, 717, 15],⟨areaIndex (3,5,8),true,(261301/1000000)⟩⟩, .regular ⟨.polynomial 90,[620, 4, 723, 35, 729, 720, 26],⟨areaIndex (4,7,9),false,(183617/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[60, 717, 724, 8, 730, 26, 622],⟨areaIndex (4,8,9),true,(19243/100000)⟩⟩, .regular ⟨.polynomial 41,[767, 763, 25],⟨areaIndex (0,1,2),true,(322827/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[768, 9, 748],⟨areaIndex (0,1,3),true,(99117/200000)⟩⟩, .regular ⟨.polynomial 43,[769, 9, 24],⟨areaIndex (0,1,9),true,(41363/100000)⟩⟩,
   .regular ⟨.polynomial 44,[763, 15, 35],⟨areaIndex (0,3,4),true,(57521/125000)⟩⟩, .regular ⟨.polynomial 92,[764, 15, 6],⟨areaIndex (0,3,5),true,(126827/250000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 751, 739],⟨areaIndex (1,2,3),true,(540523/1000000)⟩⟩, .regular ⟨.polynomial 109,[758, 705, 27],⟨areaIndex (1,2,9),true,(171061/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(171061/1000000)⟩, ⟨areaIndex (1,2,3),true,(540523/1000000)⟩, ⟨areaIndex (0,3,5),true,(126827/250000)⟩,
   ⟨areaIndex (0,3,4),true,(57521/125000)⟩, ⟨areaIndex (0,1,9),true,(41363/100000)⟩, ⟨areaIndex (0,1,3),true,(99117/200000)⟩,
   ⟨areaIndex (0,1,2),true,(322827/1000000)⟩, ⟨areaIndex (4,8,9),true,(19243/100000)⟩, ⟨areaIndex (4,7,9),false,(183617/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(261301/1000000)⟩, ⟨areaIndex (5,7,8),true,(17033/125000)⟩, ⟨areaIndex (2,7,8),true,(138921/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 110,[45, 749, 23],⟨areaIndex (1,3,4),true,(30293/40000)⟩⟩, .regular ⟨.polynomial 51,[754, 21, 730],⟨areaIndex (1,3,9),true,(456791/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[751, 617, 44],⟨areaIndex (1,4,5),false,(344877/1000000)⟩⟩, .regular ⟨.polynomial 127,[752, 709, 11],⟨areaIndex (1,7,9),false,(168941/500000)⟩⟩,
   .regular ⟨.polynomial 127,[753, 24, 12],⟨areaIndex (1,4,9),true,(390587/500000)⟩⟩, .regular ⟨.polynomial 127,[754, 711, 25],⟨areaIndex (4,7,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 112,[23, 59, 731],⟨areaIndex (1,5,9),true,(406077/500000)⟩⟩, .regular ⟨.polynomial 52,[748, 33, 30],⟨areaIndex (2,3,4),true,(131611/200000)⟩⟩,
   .regular ⟨.polynomial 52,[637, 749, 31],⟨areaIndex (2,4,7),false,(207511/500000)⟩⟩, .regular ⟨.polynomial 95,[750, 21, 31],⟨areaIndex (2,3,5),true,(834923/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[751, 21, 31],⟨areaIndex (2,3,8),true,(245497/500000)⟩⟩, .regular ⟨.polynomial 54,[747, 22, 21],⟨areaIndex (2,5,7),true,(253553/500000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(253553/500000)⟩, ⟨areaIndex (2,3,8),true,(245497/500000)⟩, ⟨areaIndex (2,3,5),true,(834923/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(207511/500000)⟩, ⟨areaIndex (2,3,4),true,(131611/200000)⟩, ⟨areaIndex (1,5,9),true,(406077/500000)⟩,
   ⟨areaIndex (4,7,9),true,(58263/500000)⟩, ⟨areaIndex (1,4,9),true,(390587/500000)⟩, ⟨areaIndex (1,7,9),false,(168941/500000)⟩,
   ⟨areaIndex (1,4,5),false,(344877/1000000)⟩, ⟨areaIndex (1,3,9),true,(456791/1000000)⟩, ⟨areaIndex (1,3,4),true,(30293/40000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 55,[748, 28, 737],⟨areaIndex (2,5,9),true,(106379/250000)⟩⟩, .regular ⟨.polynomial 56,[36, 742, 7],⟨areaIndex (3,4,9),true,(52813/125000)⟩⟩,
   .regular ⟨.polynomial 63,[4],⟨areaIndex (3,4,5),false,(165077/1000000)⟩⟩, .regular ⟨.polynomial 64,[7],⟨areaIndex (2,4,5),false,(68389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[739, 48, 786, 790, 19, 15, 8],⟨areaIndex (3,4,6),true,(113489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[736, 56, 36, 784, 23, 18, 776],⟨areaIndex (1,2,8),true,(214411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[736, 27, 36, 785, 22, 16, 11],⟨areaIndex (1,8,9),true,(96859/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[729, 2, 769, 773, 794, 21, 784],⟨areaIndex (0,5,6),true,(138689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[726, 27, 1, 768, 726],⟨areaIndex (1,4,8),false,(8577/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,7, false⟩,[727, 28, 2, 769, 770, 17],⟨areaIndex (1,7,8),true,(327893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, true⟩,[728, 29, 3, 770, 20, 8],⟨areaIndex (3,8,9),true,(344841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[727, 748, 4, 40, 727],⟨areaIndex (1,5,8),false,(169577/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(169577/500000)⟩, ⟨areaIndex (3,8,9),true,(344841/1000000)⟩, ⟨areaIndex (1,7,8),true,(327893/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(8577/50000)⟩, ⟨areaIndex (0,5,6),true,(138689/1000000)⟩, ⟨areaIndex (1,8,9),true,(96859/200000)⟩,
   ⟨areaIndex (1,2,8),true,(214411/500000)⟩, ⟨areaIndex (3,4,6),true,(113489/200000)⟩, ⟨areaIndex (2,4,5),false,(68389/200000)⟩,
   ⟨areaIndex (3,4,5),false,(165077/1000000)⟩, ⟨areaIndex (3,4,9),true,(52813/125000)⟩, ⟨areaIndex (2,5,9),true,(106379/250000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[728, 749, 5, 41, 24, 11],⟨areaIndex (2,8,9),true,(242221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, false⟩,[654, 48, 51, 766, 655, 9],⟨areaIndex (2,5,7),false,(283097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[656, 48, 14, 767, 655, 11],⟨areaIndex (3,4,7),false,(130443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[657, 36, 763, 16, 33, 32, 802],⟨areaIndex (0,1,8),true,(200491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,7, true⟩,[658, 37, 764, 17, 769, 2],⟨areaIndex (2,7,8),false,(335487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[3, 39, 40, 765, 30, 738, 782],⟨areaIndex (1,3,8),false,(441389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,4, false⟩,[57, 24, 759, 53, 740, 736],⟨areaIndex (1,4,7),false,(87361/125000)⟩⟩, .regular ⟨.polynomial 99,[48, 12, 756],⟨areaIndex (1,5,9),true,(411789/500000)⟩⟩,
   .regular ⟨.polynomial 136,[21, 768, 41],⟨areaIndex (2,3,5),true,(169059/200000)⟩⟩, .regular ⟨.polynomial 72,[769, 8, 758],⟨areaIndex (2,5,9),true,(428221/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[793, 2, 65, 31, 740],⟨areaIndex (1,2,5),true,(552221/1000000)⟩⟩, .regular ⟨.polynomial 134,[786, 55, 784, 3, 741],⟨areaIndex (1,5,7),true,(72443/100000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(72443/100000)⟩, ⟨areaIndex (1,2,5),true,(552221/1000000)⟩, ⟨areaIndex (2,5,9),true,(428221/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(169059/200000)⟩, ⟨areaIndex (1,5,9),true,(411789/500000)⟩, ⟨areaIndex (1,4,7),false,(87361/125000)⟩,
   ⟨areaIndex (1,3,8),false,(441389/1000000)⟩, ⟨areaIndex (2,7,8),false,(335487/1000000)⟩, ⟨areaIndex (0,1,8),true,(200491/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(130443/500000)⟩, ⟨areaIndex (2,5,7),false,(283097/500000)⟩, ⟨areaIndex (2,8,9),true,(242221/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 115,[786, 56, 31, 780, 5],⟨areaIndex (1,6,9),true,(139983/1000000)⟩⟩, .regular ⟨.polynomial 103,[29, 3, 776, 775, 667],⟨areaIndex (2,4,9),true,(169647/500000)⟩⟩,
   .regular ⟨.polynomial 137,[779, 4, 777, 26, 668],⟨areaIndex (2,7,9),true,(2997/31250)⟩⟩, .regular ⟨.polynomial 15,[798, 33, 788, 1, 745],⟨areaIndex (2,4,7),true,(93231/250000)⟩⟩,
   .regular ⟨.polynomial 15,[746, 31, 799, 34, 789],⟨areaIndex (2,4,9),false,(390749/1000000)⟩⟩, .regular ⟨.polynomial 77,[6, 51, 5, 777, 15],⟨areaIndex (1,5,8),true,(62973/250000)⟩⟩,
   .regular ⟨.polynomial 18,[795, 2, 791, 783, 15],⟨areaIndex (1,2,7),true,(190167/500000)⟩⟩, .regular ⟨.polynomial 120,[796, 37, 792, 772, 16],⟨areaIndex (1,7,9),true,(144467/500000)⟩⟩,
   .regular ⟨.polynomial 120,[797, 38, 793, 773, 40],⟨areaIndex (3,4,7),true,(55773/250000)⟩⟩, .regular ⟨.polynomial 120,[41, 18, 798, 39, 794],⟨areaIndex (3,7,9),false,(111401/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[18, 55, 813, 4, 16],⟨areaIndex (0,5,8),true,(171763/1000000)⟩⟩, .regular ⟨.polynomial 126,[29, 57, 25, 783, 18],⟨areaIndex (1,5,8),true,(66267/250000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(66267/250000)⟩, ⟨areaIndex (0,5,8),true,(171763/1000000)⟩, ⟨areaIndex (3,7,9),false,(111401/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(55773/250000)⟩, ⟨areaIndex (1,7,9),true,(144467/500000)⟩, ⟨areaIndex (1,2,7),true,(190167/500000)⟩,
   ⟨areaIndex (1,5,8),true,(62973/250000)⟩, ⟨areaIndex (2,4,9),false,(390749/1000000)⟩, ⟨areaIndex (2,4,7),true,(93231/250000)⟩,
   ⟨areaIndex (2,7,9),true,(2997/31250)⟩, ⟨areaIndex (2,4,9),true,(169647/500000)⟩, ⟨areaIndex (1,6,9),true,(139983/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 104,[30, 773, 29, 784, 24],⟨areaIndex (2,8,9),true,(250387/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 823, 17, 819, 49, 29, 761],⟨areaIndex (0,6,9),true,(191917/1000000)⟩⟩,
   .regular ⟨.polynomial 138,[60, 809, 786, 799, 24, 29, 21],⟨areaIndex (1,4,5),true,(184759/1000000)⟩⟩, .regular ⟨.polynomial 105,[25, 757, 12, 0, 17, 800, 810],⟨areaIndex (5,7,9),false,(238297/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[801, 3, 46, 34, 8, 789, 758],⟨areaIndex (2,7,8),true,(73859/250000)⟩⟩, .regular ⟨.polynomial 38,[802, 778, 47, 5, 9, 780, 759],⟨areaIndex (5,7,8),true,(9011/62500)⟩⟩,
   .regular ⟨.polynomial 89,[46, 779, 40, 790, 793, 781, 13],⟨areaIndex (3,5,8),true,(17457/62500)⟩⟩, .regular ⟨.polynomial 90,[684, 3, 787, 16, 793, 784, 22],⟨areaIndex (4,7,9),false,(16201/100000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 781, 788, 7, 794, 33, 686],⟨areaIndex (4,8,9),true,(199223/1000000)⟩⟩, .regular ⟨.polynomial 43,[831, 7, 20],⟨areaIndex (0,1,9),true,(4249/10000)⟩⟩,
   .regular ⟨.polynomial 51,[811, 14, 787],⟨areaIndex (1,3,9),true,(237467/500000)⟩⟩, .regular ⟨.polynomial 127,[808, 765, 3],⟨areaIndex (1,7,9),false,(12651/40000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(12651/40000)⟩, ⟨areaIndex (1,3,9),true,(237467/500000)⟩, ⟨areaIndex (0,1,9),true,(4249/10000)⟩,
   ⟨areaIndex (4,8,9),true,(199223/1000000)⟩, ⟨areaIndex (4,7,9),false,(16201/100000)⟩, ⟨areaIndex (3,5,8),true,(17457/62500)⟩,
   ⟨areaIndex (5,7,8),true,(9011/62500)⟩, ⟨areaIndex (2,7,8),true,(73859/250000)⟩, ⟨areaIndex (5,7,9),false,(238297/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(184759/1000000)⟩, ⟨areaIndex (0,6,9),true,(191917/1000000)⟩, ⟨areaIndex (2,8,9),true,(250387/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 112,[12, 41, 785],⟨areaIndex (1,5,9),true,(842363/1000000)⟩⟩, .regular ⟨.polynomial 123,[691, 797, 6],⟨areaIndex (2,3,8),false,(16709/31250)⟩⟩,
   .regular ⟨.polynomial 54,[798, 9, 8],⟨areaIndex (2,5,7),true,(133153/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[781, 8, 16, 830, 5, 4, 2],⟨areaIndex (1,8,9),true,(125409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[770, 7, 0, 812, 770],⟨areaIndex (1,4,8),false,(73703/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,7, false⟩,[771, 8, 1, 813, 814, 5],⟨areaIndex (1,7,8),true,(44431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,7, true⟩,[772, 9, 2, 814, 819, 21, 20],⟨areaIndex (3,7,8),true,(33603/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[682, 13, 1, 19, 24, 4],⟨areaIndex (2,7,8),true,(300813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, false⟩,[6, 1, 0, 809, 781, 778, 3],⟨areaIndex (1,4,7),false,(173461/250000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(173461/250000)⟩, ⟨areaIndex (2,7,8),true,(300813/1000000)⟩, ⟨areaIndex (3,7,8),true,(33603/250000)⟩,
   ⟨areaIndex (1,7,8),true,(44431/125000)⟩, ⟨areaIndex (1,4,8),false,(73703/500000)⟩, ⟨areaIndex (1,8,9),true,(125409/250000)⟩,
   ⟨areaIndex (2,5,7),true,(133153/250000)⟩, ⟨areaIndex (2,3,8),false,(16709/31250)⟩, ⟨areaIndex (1,5,9),true,(842363/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  exact false_of_endpoints (l := 818) (u := 0)
    (index := areaIndex (1,4,7)) (low := (347/500))
    (high := (173461/250000)) hb64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmmStage0
