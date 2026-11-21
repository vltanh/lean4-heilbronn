module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(90909/500000)), ((106967/1000000),(92603/250000)), ((596821/1000000),(881577/1000000)), ((795177/1000000),(907/1000)), ((40343/125000),(78551/200000)), ((919179/1000000),(490567/500000)), ((6039/50000),(43071/250000)), ((624281/1000000),(185269/250000)), ((161157/200000),(21661/25000)), ((15447/40000),(166803/250000)), ((99033/250000),(553759/1000000)), ((60047/125000),(10164/15625)), ((798229/1000000),(1)), ((6003/50000),(52771/125000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false, Bracket.fact (0,6,8) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) true, Bracket.fact (6,7,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(34916710061/125000000000)⟩, ⟨areaIndex (4,7,8),false,(3226185557/12500000000)⟩, ⟨areaIndex (3,5,8),false,(58923893789/125000000000)⟩,
   ⟨areaIndex (3,5,6),false,(8697477387/25000000000)⟩, ⟨areaIndex (3,4,8),false,(10784168367/31250000000)⟩, ⟨areaIndex (3,4,6),false,(73956204859/250000000000)⟩,
   ⟨areaIndex (2,6,9),false,(124938889373/250000000000)⟩, ⟨areaIndex (2,5,9),false,(323765676457/500000000000)⟩, ⟨areaIndex (2,4,5),false,(216131041431/500000000000)⟩,
   ⟨areaIndex (2,3,6),false,(194450830537/250000000000)⟩, ⟨areaIndex (2,3,5),false,(468444635993/500000000000)⟩, ⟨areaIndex (2,3,4),false,(651766839/1000000000)⟩,
   ⟨areaIndex (1,6,9),false,(82518366841/125000000000)⟩, ⟨areaIndex (1,5,9),false,(460671541939/500000000000)⟩, ⟨areaIndex (1,5,7),false,(408257224193/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(486602054211/500000000000)⟩, ⟨areaIndex (1,3,4),false,(721452092471/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(37999810387/50000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,6,9),false,(31059460317/50000000000)⟩, ⟨areaIndex (0,6,7),false,(12651965709/25000000000)⟩,
   ⟨areaIndex (0,5,9),false,(861271/1000000)⟩, ⟨areaIndex (0,5,8),false,(476936567689/1000000000000)⟩, ⟨areaIndex (0,5,7),false,(18655991131/25000000000)⟩,
   ⟨areaIndex (0,4,5),false,(67653698321/200000000000)⟩, ⟨areaIndex (0,3,6),false,(13491214377/25000000000)⟩, ⟨areaIndex (0,3,5),false,(861271/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(41386466149/62500000000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(100007888241/500000000000)⟩, ⟨areaIndex (3,4,7),true,(21012453261/200000000000)⟩,
   ⟨areaIndex (3,4,6),true,(8886705369/50000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
   ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(404930844423/500000000000)⟩, ⟨areaIndex (2,3,4),true,(253561505747/500000000000)⟩,
   ⟨areaIndex (1,6,8),true,(13904055431/125000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(498261015273/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(109155896397/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(609322899/1000000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(73023071913/250000000000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(139674483857/250000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(737361/1000000)⟩, ⟨areaIndex (0,3,4),true,(53336314359/100000000000)⟩, ⟨areaIndex (0,2,6),true,(286031188163/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(261452288397/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(125070403159/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(96049656319/500000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) true false
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (34916710061/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) false false
      [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10])] (3226185557/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (58923893789/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (8697477387/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (10784168367/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (73956204859/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (124938889373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (323765676457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (216131041431/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (194450830537/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (468444635993/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (651766839/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (82518366841/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (460671541939/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (408257224193/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (486602054211/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (721452092471/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (37999810387/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (31059460317/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,7) false false
      [((-1),[6, 9]), ((1),[0, 6]), ((1),[7, 8]), ((-1),[0, 8])] (12651965709/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (861271/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (476936567689/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (18655991131/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (67653698321/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) true false
      [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6])] (13491214377/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (861271/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (41386466149/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,8) true true
      [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10])] (100007888241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (21012453261/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (8886705369/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (404930844423/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (253561505747/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,8) false true
      [((1),[6, 11]), ((-1),[1, 11]), ((-1),[7, 10]), ((1),[1, 7])] (13904055431/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,6) true true
      [((-1),[7]), ((1),[1, 7]), ((1),[3, 6]), ((-1),[1, 3])] (498261015273/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (109155896397/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (609322899/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (73023071913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (139674483857/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (737361/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (53336314359/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,6) true true
      [((-1),[2, 7]), ((1),[0, 2]), ((-1),[0, 6])] (286031188163/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (261452288397/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (125070403159/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (96049656319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(3,6,8)]), ((-1),[(5,6,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,7)]), ((-1),[(5,6,8)]), ((1),[(6,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 7 5 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,5,8) 6

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,6,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,4,9) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,5,6,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,5,6,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,2,4,6,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,0,6,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨6,0,2,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨6,0,3,8,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨6,1,3,5,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨6,3,5,8,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,0,5,6,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨8,1,3,6,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨8,1,5,6,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 3 2 5 6 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 3 5 6 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 3 0 4 5 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 5 0 2 3 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 6 3 5 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 3 0 4 7 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 3 4 5 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 3 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 3 6 8 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 6 0 3 4 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 4 0 5 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 4 1 5 6 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 3 4 1 5 6 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 4 1 5 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 7 2 5 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 3 7 5 6 8 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 3 8 0 5 6 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 6 0 3 5 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 3 5 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 7 3 6 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 0 1 3 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 6 8 0 5 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 6 8 2 3 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 6 9 1 3 5 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 2 3 4 6

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,5,6,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,5,6,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,6,7,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (5,6,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[26, 31],⟨areaIndex (3,6,8),false,(261421/1000000)⟩⟩, .regular ⟨.polynomial 1,[24, 32],⟨areaIndex (6,7,8),false,(14639/100000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 63, 46],⟨areaIndex (0,2,5),true,(472031/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 54, 34],⟨areaIndex (1,5,8),true,(18577/62500)⟩⟩,
   .regular ⟨.polynomial 4,[10, 46, 32],⟨areaIndex (2,8,9),false,(78439/250000)⟩⟩, .regular ⟨.polynomial 5,[43, 40, 37],⟨areaIndex (3,4,9),true,(145531/500000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 67, 72, 69, 30],⟨areaIndex (0,3,6),true,(349359/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 65, 69, 68, 31],⟨areaIndex (0,6,9),true,(344403/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 51, 57, 53, 16],⟨areaIndex (2,3,8),true,(56669/200000)⟩⟩, .regular ⟨.polynomial 9,[57, 52, 0, 53, 19],⟨areaIndex (2,6,8),true,(19403/200000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 51, 56, 54, 19],⟨areaIndex (2,5,9),true,(301619/1000000)⟩⟩, .regular ⟨.polynomial 11,[84, 48, 76, 67, 37],⟨areaIndex (1,3,8),true,(27781/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(27781/200000)⟩, ⟨areaIndex (2,5,9),true,(301619/1000000)⟩, ⟨areaIndex (2,6,8),true,(19403/200000)⟩,
   ⟨areaIndex (2,3,8),true,(56669/200000)⟩, ⟨areaIndex (0,6,9),true,(344403/1000000)⟩, ⟨areaIndex (0,3,6),true,(349359/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(145531/500000)⟩, ⟨areaIndex (2,8,9),false,(78439/250000)⟩, ⟨areaIndex (1,5,8),true,(18577/62500)⟩,
   ⟨areaIndex (0,2,5),true,(472031/1000000)⟩, ⟨areaIndex (6,7,8),false,(14639/100000)⟩, ⟨areaIndex (3,6,8),false,(261421/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[81, 6, 79, 58, 23],⟨areaIndex (0,3,9),true,(15481/50000)⟩⟩, .regular ⟨.polynomial 13,[70, 60, 67, 63, 31],⟨areaIndex (3,4,7),true,(14961/100000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 61, 68, 63, 32],⟨areaIndex (3,5,7),true,(112773/500000)⟩⟩, .regular ⟨.polynomial 15,[71, 9, 68, 55, 31],⟨areaIndex (3,5,9),true,(388267/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 10, 62, 55, 27],⟨areaIndex (3,6,9),true,(167641/500000)⟩⟩, .regular ⟨.polynomial 17,[81, 11, 79, 57, 44],⟨areaIndex (4,5,9),true,(2011/10000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 3, 78, 58, 44],⟨areaIndex (4,5,7),true,(148001/1000000)⟩⟩, .regular ⟨.polynomial 19,[80, 49, 79, 50, 41],⟨areaIndex (5,6,7),true,(7673/50000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 64, 72, 69, 23],⟨areaIndex (1,2,5),true,(224963/500000)⟩⟩, .regular ⟨.polynomial 20,[77, 65, 73, 70, 38],⟨areaIndex (3,5,6),true,(5149/25000)⟩⟩,
   .regular ⟨.polynomial 21,[90, 50, 14, 12, 28],⟨areaIndex (0,6,8),true,(24017/200000)⟩⟩, .regular ⟨.polynomial 22,[16, 51, 0, 6, 42],⟨areaIndex (3,6,8),true,(58559/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(58559/500000)⟩, ⟨areaIndex (0,6,8),true,(24017/200000)⟩, ⟨areaIndex (3,5,6),true,(5149/25000)⟩,
   ⟨areaIndex (1,2,5),true,(224963/500000)⟩, ⟨areaIndex (5,6,7),true,(7673/50000)⟩, ⟨areaIndex (4,5,7),true,(148001/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(2011/10000)⟩, ⟨areaIndex (3,6,9),true,(167641/500000)⟩, ⟨areaIndex (3,5,9),true,(388267/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(112773/500000)⟩, ⟨areaIndex (3,4,7),true,(14961/100000)⟩, ⟨areaIndex (0,3,9),true,(15481/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[79, 55, 76, 0, 27],⟨areaIndex (1,6,8),true,(82251/500000)⟩⟩, .regular ⟨.polynomial 24,[3, 53, 8, 56, 24],⟨areaIndex (5,6,9),true,(38509/200000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 11, 86, 80, 40],⟨areaIndex (0,3,7),true,(113593/1000000)⟩⟩, .regular ⟨.polynomial 26,[92, 56, 86, 61, 29],⟨areaIndex (0,8,9),true,(191227/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[87, 56, 0, 59, 28],⟨areaIndex (0,6,8),true,(160913/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 57, 4, 63, 28],⟨areaIndex (1,8,9),true,(112489/500000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 58, 0, 61, 30],⟨areaIndex (1,6,8),true,(86931/500000)⟩⟩, .regular ⟨.polynomial 30,[75, 96, 62, 100, 74, 24, 57],⟨areaIndex (2,6,8),true,(104229/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[63, 19, 60, 98, 6, 97, 57],⟨areaIndex (5,8,9),true,(53403/250000)⟩⟩, .regular ⟨.polynomial 31,[64, 20, 61, 99, 7, 98, 33],⟨areaIndex (0,3,6),true,(412681/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[98, 88, 15, 107, 94, 91, 49],⟨areaIndex (0,4,7),true,(122597/250000)⟩⟩, .regular ⟨.polynomial 33,[104, 87, 83, 107, 1, 14, 50],⟨areaIndex (0,2,6),true,(76769/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(76769/250000)⟩, ⟨areaIndex (0,4,7),true,(122597/250000)⟩, ⟨areaIndex (0,3,6),true,(412681/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(53403/250000)⟩, ⟨areaIndex (2,6,8),true,(104229/1000000)⟩, ⟨areaIndex (1,6,8),true,(86931/500000)⟩,
   ⟨areaIndex (1,8,9),true,(112489/500000)⟩, ⟨areaIndex (0,6,8),true,(160913/1000000)⟩, ⟨areaIndex (0,8,9),true,(191227/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(113593/1000000)⟩, ⟨areaIndex (5,6,9),true,(38509/200000)⟩, ⟨areaIndex (1,6,8),true,(82251/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[3, 91, 70, 88, 20, 5, 38],⟨areaIndex (1,6,9),true,(84807/200000)⟩⟩, .regular ⟨.polynomial 35,[2, 83, 69, 106, 99, 84, 48],⟨areaIndex (0,7,9),true,(44861/200000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 84, 70, 87, 20, 85, 49],⟨areaIndex (5,7,9),true,(165371/1000000)⟩⟩, .regular ⟨.polynomial 37,[104, 28, 73, 36, 26, 82, 49],⟨areaIndex (0,8,9),true,(100621/500000)⟩⟩,
   .regular ⟨.polynomial 38,[68, 89, 74, 84, 23, 83, 47],⟨areaIndex (3,6,8),true,(102269/500000)⟩⟩, .regular ⟨.polynomial 38,[69, 90, 75, 85, 24, 84, 40],⟨areaIndex (2,5,9),true,(126659/250000)⟩⟩,
   .regular ⟨.polynomial 39,[109, 86, 82, 6, 106, 90, 68],⟨areaIndex (2,4,6),true,(78891/250000)⟩⟩, .regular ⟨.polynomial 40,[102, 37, 10, 110, 3, 83, 64],⟨areaIndex (3,4,8),true,(10109/40000)⟩⟩,
   .regular ⟨.polynomial 41,[96, 0, 75, 101, 13, 84, 49],⟨areaIndex (1,5,8),true,(10177/31250)⟩⟩, .regular ⟨.polynomial 42,[97, 39, 19, 102, 8, 85, 58],⟨areaIndex (3,4,6),true,(199519/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 40, 13, 103, 16, 86, 50],⟨areaIndex (1,5,9),true,(712473/1000000)⟩⟩, .regular ⟨.polynomial 44,[90, 82, 14, 94, 5, 83, 42],⟨areaIndex (3,5,7),true,(241053/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(241053/1000000)⟩, ⟨areaIndex (1,5,9),true,(712473/1000000)⟩, ⟨areaIndex (3,4,6),true,(199519/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(10177/31250)⟩, ⟨areaIndex (3,4,8),true,(10109/40000)⟩, ⟨areaIndex (2,4,6),true,(78891/250000)⟩,
   ⟨areaIndex (2,5,9),true,(126659/250000)⟩, ⟨areaIndex (3,6,8),true,(102269/500000)⟩, ⟨areaIndex (0,8,9),true,(100621/500000)⟩,
   ⟨areaIndex (5,7,9),true,(165371/1000000)⟩, ⟨areaIndex (0,7,9),true,(44861/200000)⟩, ⟨areaIndex (1,6,9),true,(84807/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[79, 83, 76, 0, 22, 84, 48],⟨areaIndex (3,6,7),true,(87661/500000)⟩⟩, .regular ⟨.polynomial 46,[110, 85, 29, 114, 109, 8, 69],⟨areaIndex (3,5,8),true,(325779/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 113, 110, 4, 23, 83, 76],⟨areaIndex (4,6,7),true,(24883/125000)⟩⟩, .regular ⟨.polynomial 48,[1, 83, 18, 37, 85, 32, 52],⟨areaIndex (3,5,9),true,(200601/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 84, 80, 38, 86, 1, 53],⟨areaIndex (3,6,9),true,(171399/500000)⟩⟩, .regular ⟨.polynomial 50,[126, 20, 118, 6, 123, 1, 74],⟨areaIndex (1,3,8),true,(83949/500000)⟩⟩,
   .regular ⟨.polynomial 51,[75, 52, 15, 25, 16, 85, 114],⟨areaIndex (6,8,9),false,(14159/125000)⟩⟩, .regular ⟨.polynomial 51,[115, 83, 16, 26, 17, 86, 76],⟨areaIndex (6,7,8),true,(26011/200000)⟩⟩,
   .regular ⟨.polynomial 52,[103, 84, 91, 24, 102, 0, 55],⟨areaIndex (2,7,9),true,(11643/100000)⟩⟩, .regular ⟨.polynomial 53,[113, 85, 12, 4, 3, 31, 69],⟨areaIndex (3,5,8),true,(341101/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 1, 15, 93, 106, 90, 69],⟨areaIndex (6,7,9),true,(35939/200000)⟩⟩, .regular ⟨.polynomial 55,[120, 30, 90],⟨areaIndex (0,5,8),true,(346913/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(346913/1000000)⟩, ⟨areaIndex (6,7,9),true,(35939/200000)⟩, ⟨areaIndex (3,5,8),true,(341101/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11643/100000)⟩, ⟨areaIndex (6,7,8),true,(26011/200000)⟩, ⟨areaIndex (6,8,9),false,(14159/125000)⟩,
   ⟨areaIndex (1,3,8),true,(83949/500000)⟩, ⟨areaIndex (3,6,9),true,(171399/500000)⟩, ⟨areaIndex (3,5,9),true,(200601/500000)⟩,
   ⟨areaIndex (4,6,7),true,(24883/125000)⟩, ⟨areaIndex (3,5,8),true,(325779/1000000)⟩, ⟨areaIndex (3,6,7),true,(87661/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 56,[121, 81, 34],⟨areaIndex (0,6,9),false,(287863/500000)⟩⟩, .regular ⟨.polynomial 57,[12, 96, 2],⟨areaIndex (3,6,9),true,(448017/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[93, 29, 7],⟨areaIndex (5,6,9),true,(9667/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[89, 5, 3, 128, 2, 1, 0],⟨areaIndex (6,8,9),false,(80327/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (6,8,9),false,(80327/1000000)⟩, ⟨areaIndex (5,6,9),true,(9667/50000)⟩, ⟨areaIndex (3,6,9),true,(448017/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(287863/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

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
  exact false_of_endpoints (l := 92) (u := 0)
    (index := areaIndex (6,8,9)) (low := (93/1000))
    (high := (80327/1000000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage2
