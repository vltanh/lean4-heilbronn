module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((281727/1000000),(351539/500000)), ((129477/1000000),(61119/200000)), ((623837/1000000),(859483/1000000)), ((311309/500000),(780529/1000000)), ((612911/1000000),(859483/1000000)), ((622319/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((108159/200000),(140307/200000)), ((52637/200000),(406087/1000000)), ((12567/40000),(694301/1000000)), ((357013/500000),(899421/1000000)), ((825353/1000000),(1)), ((63673/500000),(63957/250000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(803101878959/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(188691/500000)⟩, ⟨areaIndex (2,5,8),false,(134048232457/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(859483/1000000)⟩, ⟨areaIndex (1,4,9),false,(202239903459/250000000000)⟩, ⟨areaIndex (1,4,5),false,(859483/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(568610824709/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(365003/500000)⟩, ⟨areaIndex (1,2,3),false,(284895426587/500000000000)⟩,
   ⟨areaIndex (0,4,9),false,(850960845023/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(653183/1000000)⟩, ⟨areaIndex (0,2,4),false,(859483/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(769645817833/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(5429855213/7812500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(336778967747/1000000000000)⟩,
   ⟨areaIndex (3,5,9),true,(366737780547/1000000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(118119878529/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(101589038959/500000000000)⟩,
   ⟨areaIndex (2,3,5),true,(622505527263/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(140517/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(1814379591/8000000000)⟩, ⟨areaIndex (1,4,9),true,(1476788831/3906250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(215163581723/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(622357713623/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(8189979789/31250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(159121/500000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(19845554217/200000000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(23168270367/125000000000)⟩, ⟨areaIndex (0,1,8),true,(18060544731/125000000000)⟩, ⟨areaIndex (0,1,7),true,(5867608419/40000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(325864544007/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (803101878959/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (188691/500000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (134048232457/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (859483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (202239903459/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (859483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (568610824709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (365003/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (284895426587/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (850960845023/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (653183/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (859483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (769645817833/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (5429855213/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (336778967747/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (366737780547/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (118119878529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (101589038959/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (622505527263/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (140517/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (1814379591/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (1476788831/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (215163581723/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (622357713623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (8189979789/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (159121/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (19845554217/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (23168270367/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (18060544731/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (5867608419/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (325864544007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,7) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 3 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 2 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 2 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 3 4 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 1 3 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 1 3 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 8 0 4 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 5 0 1 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 0 4 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 9 2 4 5 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 9 0 3 5 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 2 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 7 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 3 7 0 1 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 7 9 0 1 2 4

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,2,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,2,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 5 1 3 4 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,4,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,2,4,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (3,4,5,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (0,2,8) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,4,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 51, 38],⟨areaIndex (0,1,4),true,(82621/250000)⟩⟩, .regular ⟨.polynomial 1,[12, 52, 30],⟨areaIndex (0,2,8),false,(673483/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 50, 17],⟨areaIndex (0,4,7),true,(285227/1000000)⟩⟩, .regular ⟨.polynomial 3,[12, 54, 17],⟨areaIndex (0,8,9),false,(664961/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 25, 23],⟨areaIndex (4,5,8),false,(95691/500000)⟩⟩, .regular ⟨.polynomial 5,[64, 57, 62, 58, 18],⟨areaIndex (0,2,5),true,(105307/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 34, 59, 49, 13],⟨areaIndex (0,2,9),true,(5013/50000)⟩⟩, .regular ⟨.polynomial 7,[60, 38, 0, 41, 19],⟨areaIndex (2,4,9),true,(25541/250000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 34, 40, 35, 10],⟨areaIndex (2,3,7),true,(14321/125000)⟩⟩, .regular ⟨.polynomial 9,[51, 28, 50, 30, 10],⟨areaIndex (1,3,8),true,(43591/200000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 48, 61, 55, 23],⟨areaIndex (2,4,8),true,(67723/500000)⟩⟩, .regular ⟨.polynomial 11,[62, 48, 61, 49, 24],⟨areaIndex (4,8,9),true,(2869/20000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(2869/20000)⟩, ⟨areaIndex (2,4,8),true,(67723/500000)⟩, ⟨areaIndex (1,3,8),true,(43591/200000)⟩,
   ⟨areaIndex (2,3,7),true,(14321/125000)⟩, ⟨areaIndex (2,4,9),true,(25541/250000)⟩, ⟨areaIndex (0,2,9),true,(5013/50000)⟩,
   ⟨areaIndex (0,2,5),true,(105307/1000000)⟩, ⟨areaIndex (4,5,8),false,(95691/500000)⟩, ⟨areaIndex (0,8,9),false,(664961/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(285227/1000000)⟩, ⟨areaIndex (0,2,8),false,(673483/1000000)⟩, ⟨areaIndex (0,1,4),true,(82621/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 35, 64, 45, 15],⟨areaIndex (0,3,5),true,(50771/500000)⟩⟩, .regular ⟨.polynomial 13,[54, 29, 52, 32, 14],⟨areaIndex (1,5,8),true,(129709/500000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 30, 44, 33, 15],⟨areaIndex (2,5,8),true,(20277/62500)⟩⟩, .regular ⟨.polynomial 15,[69, 7, 65, 58, 19],⟨areaIndex (0,2,9),true,(103191/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 36, 66, 47, 26],⟨areaIndex (2,4,9),true,(113503/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 64, 39, 71, 57, 67, 27],⟨areaIndex (1,4,7),true,(169643/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 2, 44, 68, 7, 65, 14],⟨areaIndex (2,4,7),true,(32609/250000)⟩⟩, .regular ⟨.polynomial 19,[44, 77, 66, 65, 3, 59, 25],⟨areaIndex (0,2,7),true,(115807/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 10, 46, 61, 5, 60, 28],⟨areaIndex (5,7,8),true,(190107/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 61, 40, 3, 42, 57, 22],⟨areaIndex (1,7,8),true,(24123/200000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 3, 62, 75, 78, 56, 29],⟨areaIndex (0,3,7),true,(174873/1000000)⟩⟩, .regular ⟨.polynomial 23,[64, 4, 59, 57, 63, 53, 30],⟨areaIndex (3,5,7),true,(24327/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(24327/100000)⟩, ⟨areaIndex (0,3,7),true,(174873/1000000)⟩, ⟨areaIndex (1,7,8),true,(24123/200000)⟩,
   ⟨areaIndex (5,7,8),true,(190107/1000000)⟩, ⟨areaIndex (0,2,7),true,(115807/1000000)⟩, ⟨areaIndex (2,4,7),true,(32609/250000)⟩,
   ⟨areaIndex (1,4,7),true,(169643/1000000)⟩, ⟨areaIndex (2,4,9),true,(113503/1000000)⟩, ⟨areaIndex (0,2,9),true,(103191/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(20277/62500)⟩, ⟨areaIndex (1,5,8),true,(129709/500000)⟩, ⟨areaIndex (0,3,5),true,(50771/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[21, 48, 71, 13, 74, 50, 22],⟨areaIndex (4,7,9),true,(153923/1000000)⟩⟩, .regular ⟨.polynomial 25,[24, 44, 63, 12, 76, 66, 26],⟨areaIndex (0,1,8),true,(64959/250000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 45, 41, 13, 77, 2, 27],⟨areaIndex (0,7,8),true,(155263/1000000)⟩⟩, .regular ⟨.polynomial 27,[44, 58, 54, 47, 8, 45, 30],⟨areaIndex (3,7,9),true,(1277/12500)⟩⟩,
   .regular ⟨.polynomial 28,[15, 16, 47, 78, 77, 48, 28],⟨areaIndex (0,3,8),true,(13659/125000)⟩⟩, .regular ⟨.polynomial 29,[12, 2, 79, 55, 13, 44, 40],⟨areaIndex (7,8,9),true,(106763/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 81, 68],⟨areaIndex (0,1,4),true,(111459/250000)⟩⟩, .regular ⟨.polynomial 31,[2, 82, 52],⟨areaIndex (0,3,4),true,(36909/125000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 79, 4],⟨areaIndex (0,3,9),true,(370033/1000000)⟩⟩, .regular ⟨.polynomial 33,[84, 6, 48],⟨areaIndex (0,4,7),true,(341263/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 74, 25],⟨areaIndex (1,2,3),true,(37571/125000)⟩⟩, .regular ⟨.polynomial 35,[79, 17, 16],⟨areaIndex (1,2,4),true,(393079/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(393079/1000000)⟩, ⟨areaIndex (1,2,3),true,(37571/125000)⟩, ⟨areaIndex (0,4,7),true,(341263/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(370033/1000000)⟩, ⟨areaIndex (0,3,4),true,(36909/125000)⟩, ⟨areaIndex (0,1,4),true,(111459/250000)⟩,
   ⟨areaIndex (7,8,9),true,(106763/1000000)⟩, ⟨areaIndex (0,3,8),true,(13659/125000)⟩, ⟨areaIndex (3,7,9),true,(1277/12500)⟩,
   ⟨areaIndex (0,7,8),true,(155263/1000000)⟩, ⟨areaIndex (0,1,8),true,(64959/250000)⟩, ⟨areaIndex (4,7,9),true,(153923/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[80, 14, 62],⟨areaIndex (1,2,8),true,(61323/200000)⟩⟩, .regular ⟨.polynomial 37,[77, 72, 9],⟨areaIndex (1,3,9),true,(1801/6250)⟩⟩,
   .regular ⟨.polynomial 38,[20, 73, 13],⟨areaIndex (1,4,9),true,(208283/500000)⟩⟩, .regular ⟨.polynomial 39,[66, 65, 18],⟨areaIndex (2,5,8),true,(376107/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (1,2,5),true,(37571/125000)⟩⟩, .regular ⟨.polynomial 41,[64],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[55, 80, 93, 16, 101, 53],⟨areaIndex (0,2,8),false,(308513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[56, 81, 94, 17, 97, 52],⟨areaIndex (0,8,9),false,(149607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[57, 82, 95, 18, 97, 8],⟨areaIndex (2,4,8),true,(7273/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[58, 83, 96, 19, 39, 4, 48],⟨areaIndex (2,5,8),false,(575161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[59, 84, 97, 20, 13, 8, 66],⟨areaIndex (3,8,9),true,(156183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[60, 85, 98, 21, 97, 8],⟨areaIndex (4,8,9),true,(148603/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(148603/1000000)⟩, ⟨areaIndex (3,8,9),true,(156183/1000000)⟩, ⟨areaIndex (2,5,8),false,(575161/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(7273/50000)⟩, ⟨areaIndex (0,8,9),false,(149607/250000)⟩, ⟨areaIndex (0,2,8),false,(308513/500000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(37571/125000)⟩, ⟨areaIndex (2,5,8),true,(376107/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(208283/500000)⟩, ⟨areaIndex (1,3,9),true,(1801/6250)⟩, ⟨areaIndex (1,2,8),true,(61323/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 74, 21, 28, 15, 79, 1],⟨areaIndex (3,7,9),true,(146613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 75, 22, 29, 99, 32, 1],⟨areaIndex (4,7,9),true,(41517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[59, 0, 97, 16, 59],⟨areaIndex (0,4,7),false,(68797/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 21, 98, 24, 110, 14, 94],⟨areaIndex (1,2,7),true,(126197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[58, 3, 87, 92, 21, 20, 102],⟨areaIndex (0,4,7),true,(99827/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[59, 4, 88, 93, 91, 74, 5],⟨areaIndex (4,7,8),true,(51047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[59, 70, 40, 92, 19, 88, 87],⟨areaIndex (2,3,8),true,(52497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 34, 81, 82, 88, 0],⟨areaIndex (2,3,7),true,(134609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 35, 82, 83, 86, 11],⟨areaIndex (2,4,7),true,(27147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[11, 36, 83, 84, 91, 80, 78],⟨areaIndex (3,4,7),true,(6939/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 37, 84, 85, 89, 76, 11],⟨areaIndex (3,7,9),true,(73739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[13, 38, 85, 86, 62, 54],⟨areaIndex (4,5,7),false,(612483/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(612483/1000000)⟩, ⟨areaIndex (3,7,9),true,(73739/500000)⟩, ⟨areaIndex (3,4,7),true,(6939/50000)⟩,
   ⟨areaIndex (2,4,7),true,(27147/200000)⟩, ⟨areaIndex (2,3,7),true,(134609/1000000)⟩, ⟨areaIndex (2,3,8),true,(52497/250000)⟩,
   ⟨areaIndex (4,7,8),true,(51047/500000)⟩, ⟨areaIndex (0,4,7),true,(99827/250000)⟩, ⟨areaIndex (1,2,7),true,(126197/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(68797/125000)⟩, ⟨areaIndex (4,7,9),true,(41517/200000)⟩, ⟨areaIndex (3,7,9),true,(146613/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[61, 76, 79, 81, 100, 42, 96],⟨areaIndex (1,7,8),true,(144859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 40, 7, 77, 95, 94, 5],⟨areaIndex (2,3,8),true,(217769/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[88, 8],⟨areaIndex (0,2,4),true,(87743/125000)⟩⟩, .regular ⟨.polynomial 43,[9, 33],⟨areaIndex (0,4,9),true,(715707/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[90, 10],⟨areaIndex (2,4,5),true,(87743/125000)⟩⟩, .regular ⟨.polynomial 2,[14, 116, 11],⟨areaIndex (0,7,8),false,(177641/500000)⟩⟩,
   .regular ⟨.polynomial 45,[75, 13, 113],⟨areaIndex (4,7,9),false,(358653/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 107, 11],⟨areaIndex (1,2,3),true,(176903/500000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 50, 11],⟨areaIndex (1,2,4),true,(17263/40000)⟩⟩, .regular ⟨.polynomial 48,[17, 8, 95],⟨areaIndex (1,2,8),true,(45507/125000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 117, 54, 17, 79],⟨areaIndex (0,2,7),true,(25027/200000)⟩⟩, .regular ⟨.polynomial 50,[30, 102, 114, 104, 79],⟨areaIndex (2,5,9),true,(75331/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(75331/500000)⟩, ⟨areaIndex (0,2,7),true,(25027/200000)⟩, ⟨areaIndex (1,2,8),true,(45507/125000)⟩,
   ⟨areaIndex (1,2,4),true,(17263/40000)⟩, ⟨areaIndex (1,2,3),true,(176903/500000)⟩, ⟨areaIndex (4,7,9),false,(358653/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(177641/500000)⟩, ⟨areaIndex (2,4,5),true,(87743/125000)⟩, ⟨areaIndex (0,4,9),true,(715707/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(87743/125000)⟩, ⟨areaIndex (2,3,8),true,(217769/1000000)⟩, ⟨areaIndex (1,7,8),true,(144859/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[106, 0, 103, 7, 30],⟨areaIndex (2,4,9),true,(3747/31250)⟩⟩, .regular ⟨.polynomial 8,[106, 99, 11, 100, 27],⟨areaIndex (2,3,7),true,(135867/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 100, 29, 101, 28],⟨areaIndex (2,4,7),true,(6851/50000)⟩⟩, .regular ⟨.polynomial 53,[7, 94, 116, 13, 33],⟨areaIndex (1,3,8),true,(233611/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 22, 127, 1, 25],⟨areaIndex (2,4,8),true,(76681/500000)⟩⟩, .regular ⟨.polynomial 55,[128, 27, 13, 23, 26],⟨areaIndex (4,8,9),true,(167839/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[135, 13, 130, 37, 83],⟨areaIndex (0,2,5),true,(27119/250000)⟩⟩, .regular ⟨.polynomial 57,[0, 98, 128, 112, 33],⟨areaIndex (0,3,5),true,(23639/200000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 26, 27, 106, 14],⟨areaIndex (2,4,7),true,(140483/1000000)⟩⟩, .regular ⟨.polynomial 59,[28, 106, 128, 0, 14],⟨areaIndex (0,2,7),true,(139969/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[136, 9, 18, 125, 86],⟨areaIndex (0,2,9),true,(109751/1000000)⟩⟩, .regular ⟨.polynomial 18,[29, 0, 109, 19, 6, 130, 39],⟨areaIndex (2,4,7),true,(153783/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(153783/1000000)⟩, ⟨areaIndex (0,2,9),true,(109751/1000000)⟩, ⟨areaIndex (0,2,7),true,(139969/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(140483/1000000)⟩, ⟨areaIndex (0,3,5),true,(23639/200000)⟩, ⟨areaIndex (0,2,5),true,(27119/250000)⟩,
   ⟨areaIndex (4,8,9),true,(167839/1000000)⟩, ⟨areaIndex (2,4,8),true,(76681/500000)⟩, ⟨areaIndex (1,3,8),true,(233611/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(6851/50000)⟩, ⟨areaIndex (2,3,7),true,(135867/1000000)⟩, ⟨areaIndex (2,4,9),true,(3747/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[111, 8, 110, 125, 44, 124, 92],⟨areaIndex (5,7,8),true,(25137/125000)⟩⟩, .regular ⟨.polynomial 60,[119, 121, 108, 33, 20, 125, 43],⟨areaIndex (1,4,7),true,(22947/125000)⟩⟩,
   .regular ⟨.polynomial 23,[127, 2, 122, 120, 126, 21, 93],⟨areaIndex (3,5,7),true,(132093/500000)⟩⟩, .regular ⟨.polynomial 25,[56, 106, 125, 7, 138, 128, 88],⟨areaIndex (0,1,8),true,(292367/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[35, 107, 34, 8, 139, 1, 89],⟨areaIndex (0,7,8),true,(195483/1000000)⟩⟩, .regular ⟨.polynomial 61,[58, 30, 25, 129, 143, 31, 93],⟨areaIndex (0,3,7),true,(97677/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 12, 109, 26, 139, 110, 90],⟨areaIndex (0,3,8),true,(2367/20000)⟩⟩, .regular ⟨.polynomial 29,[18, 2, 27, 117, 8, 37, 102],⟨areaIndex (7,8,9),true,(471/4000)⟩⟩,
   .regular ⟨.polynomial 62,[151, 42, 23, 139, 61, 117, 103],⟨areaIndex (1,7,9),true,(117401/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 144, 131],⟨areaIndex (0,1,4),true,(478367/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 5, 120],⟨areaIndex (0,2,8),true,(107113/250000)⟩⟩, .regular ⟨.polynomial 31,[4, 146, 116],⟨areaIndex (0,3,4),true,(6087/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6087/20000)⟩, ⟨areaIndex (0,2,8),true,(107113/250000)⟩, ⟨areaIndex (0,1,4),true,(478367/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(117401/1000000)⟩, ⟨areaIndex (7,8,9),true,(471/4000)⟩, ⟨areaIndex (0,3,8),true,(2367/20000)⟩,
   ⟨areaIndex (0,3,7),true,(97677/500000)⟩, ⟨areaIndex (0,7,8),true,(195483/1000000)⟩, ⟨areaIndex (0,1,8),true,(292367/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(132093/500000)⟩, ⟨areaIndex (1,4,7),true,(22947/125000)⟩, ⟨areaIndex (5,7,8),true,(25137/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[6, 143, 37],⟨areaIndex (0,3,9),true,(54479/125000)⟩⟩, .regular ⟨.polynomial 64,[8, 144, 5],⟨areaIndex (0,8,9),true,(406233/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 138, 24],⟨areaIndex (1,2,3),true,(44383/125000)⟩⟩, .regular ⟨.polynomial 35,[47, 13, 15],⟨areaIndex (1,2,4),true,(115889/250000)⟩⟩,
   .regular ⟨.polynomial 37,[140, 7, 41],⟨areaIndex (1,3,9),true,(357879/1000000)⟩⟩, .regular ⟨.polynomial 40,[2],⟨areaIndex (1,2,5),true,(44383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[115, 140, 153, 14, 39, 2],⟨areaIndex (2,4,8),true,(77977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[116, 141, 154, 15, 24, 1, 106],⟨areaIndex (2,5,8),false,(113489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[117, 142, 155, 16, 7, 3, 124],⟨areaIndex (3,8,9),true,(174317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[116, 2, 156, 10, 116],⟨areaIndex (0,2,8),false,(610529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[0, 132, 17, 24, 10, 140, 127],⟨areaIndex (3,4,7),true,(17551/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[1, 133, 18, 25, 10, 138, 2],⟨areaIndex (3,7,9),true,(32773/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(32773/200000)⟩, ⟨areaIndex (3,4,7),true,(17551/125000)⟩, ⟨areaIndex (0,2,8),false,(610529/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(174317/1000000)⟩, ⟨areaIndex (2,5,8),false,(113489/200000)⟩, ⟨areaIndex (2,4,8),true,(77977/500000)⟩,
   ⟨areaIndex (1,2,5),true,(44383/125000)⟩, ⟨areaIndex (1,3,9),true,(357879/1000000)⟩, ⟨areaIndex (1,2,4),true,(115889/250000)⟩,
   ⟨areaIndex (1,2,3),true,(44383/125000)⟩, ⟨areaIndex (0,8,9),true,(406233/1000000)⟩, ⟨areaIndex (0,3,9),true,(54479/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[2, 134, 19, 26, 44, 35, 30],⟨areaIndex (4,7,9),true,(4433/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 55, 20, 160, 45, 0],⟨areaIndex (4,8,9),true,(21277/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[119, 1, 157, 57, 119],⟨areaIndex (0,4,7),false,(536311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[120, 1, 13, 162, 120],⟨areaIndex (0,8,9),false,(117549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 20, 159, 23, 171, 42, 155],⟨areaIndex (1,2,7),true,(135889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[119, 5, 20, 153, 19, 17, 49],⟨areaIndex (0,4,7),true,(421779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[120, 6, 21, 154, 26, 23, 16],⟨areaIndex (0,7,8),true,(6737/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[121, 7, 22, 155, 153, 136, 5],⟨areaIndex (4,7,8),true,(105629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 31, 142, 143, 149, 54],⟨areaIndex (2,3,7),true,(68857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[13, 32, 143, 144, 120, 112],⟨areaIndex (4,5,7),false,(152281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[119, 134, 137, 139, 19, 18, 16],⟨areaIndex (1,2,8),true,(1909/5000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 34, 3, 135, 153, 152, 2],⟨areaIndex (2,3,8),true,(222707/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(222707/1000000)⟩, ⟨areaIndex (1,2,8),true,(1909/5000)⟩, ⟨areaIndex (4,5,7),false,(152281/250000)⟩,
   ⟨areaIndex (2,3,7),true,(68857/500000)⟩, ⟨areaIndex (4,7,8),true,(105629/1000000)⟩, ⟨areaIndex (0,7,8),true,(6737/31250)⟩,
   ⟨areaIndex (0,4,7),true,(421779/1000000)⟩, ⟨areaIndex (1,2,7),true,(135889/1000000)⟩, ⟨areaIndex (0,8,9),false,(117549/200000)⟩,
   ⟨areaIndex (0,4,7),false,(536311/1000000)⟩, ⟨areaIndex (4,8,9),true,(21277/125000)⟩, ⟨areaIndex (4,7,9),true,(4433/20000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[146, 4],⟨areaIndex (2,4,5),true,(705479/1000000)⟩⟩, .regular ⟨.polynomial 65,[39, 7, 37],⟨areaIndex (0,2,4),true,(715531/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 173, 6],⟨areaIndex (0,7,8),false,(168841/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 170, 14],⟨areaIndex (0,4,9),true,(736429/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[133, 10, 15],⟨areaIndex (0,7,9),false,(51883/250000)⟩⟩, .regular ⟨.polynomial 45,[134, 11, 172],⟨areaIndex (4,7,9),false,(168091/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 166, 9],⟨areaIndex (1,2,3),true,(366603/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 41, 43],⟨areaIndex (1,2,4),true,(14789/31250)⟩⟩,
   .regular ⟨.polynomial 50,[26, 159, 171, 161, 136],⟨areaIndex (2,5,9),true,(39889/250000)⟩⟩, .regular ⟨.polynomial 51,[163, 0, 160, 8, 87],⟨areaIndex (2,4,9),true,(61047/500000)⟩⟩,
   .regular ⟨.polynomial 8,[163, 156, 10, 157, 26],⟨areaIndex (2,3,7),true,(34631/250000)⟩⟩, .regular ⟨.polynomial 66,[4, 154, 172, 165, 89],⟨areaIndex (1,3,4),true,(131577/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(131577/500000)⟩, ⟨areaIndex (2,3,7),true,(34631/250000)⟩, ⟨areaIndex (2,4,9),true,(61047/500000)⟩,
   ⟨areaIndex (2,5,9),true,(39889/250000)⟩, ⟨areaIndex (1,2,4),true,(14789/31250)⟩, ⟨areaIndex (1,2,3),true,(366603/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(168091/500000)⟩, ⟨areaIndex (0,7,9),false,(51883/250000)⟩, ⟨areaIndex (0,4,9),true,(736429/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(168841/500000)⟩, ⟨areaIndex (0,2,4),true,(715531/1000000)⟩, ⟨areaIndex (2,4,5),true,(705479/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 10,[10, 170, 183, 4, 145],⟨areaIndex (2,4,8),true,(159069/1000000)⟩⟩, .regular ⟨.polynomial 67,[185, 0, 184, 12, 144],⟨areaIndex (4,5,8),true,(23387/250000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 18, 185, 50, 23],⟨areaIndex (2,4,8),true,(83797/500000)⟩⟩, .regular ⟨.polynomial 55,[186, 26, 11, 19, 24],⟨areaIndex (4,8,9),true,(91739/500000)⟩⟩,
   .regular ⟨.polynomial 56,[193, 15, 188, 34, 141],⟨areaIndex (0,2,5),true,(22951/200000)⟩⟩, .regular ⟨.polynomial 57,[0, 156, 186, 170, 33],⟨areaIndex (0,3,5),true,(120831/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[56, 22, 24, 164, 15],⟨areaIndex (2,4,7),true,(19993/125000)⟩⟩, .regular ⟨.polynomial 59,[25, 164, 186, 0, 13],⟨areaIndex (0,2,7),true,(6437/40000)⟩⟩,
   .regular ⟨.polynomial 15,[194, 10, 16, 183, 144],⟨areaIndex (0,2,9),true,(22527/200000)⟩⟩, .regular ⟨.polynomial 18,[25, 0, 167, 17, 6, 188, 29],⟨areaIndex (2,4,7),true,(163287/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 169, 35, 40, 182, 21, 100],⟨areaIndex (1,4,7),true,(97043/500000)⟩⟩, .regular ⟨.polynomial 25,[49, 162, 181, 5, 194, 184, 144],⟨areaIndex (0,1,8),true,(301033/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(301033/1000000)⟩, ⟨areaIndex (1,4,7),true,(97043/500000)⟩, ⟨areaIndex (2,4,7),true,(163287/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(22527/200000)⟩, ⟨areaIndex (0,2,7),true,(6437/40000)⟩, ⟨areaIndex (2,4,7),true,(19993/125000)⟩,
   ⟨areaIndex (0,3,5),true,(120831/1000000)⟩, ⟨areaIndex (0,2,5),true,(22951/200000)⟩, ⟨areaIndex (4,8,9),true,(91739/500000)⟩,
   ⟨areaIndex (2,4,8),true,(83797/500000)⟩, ⟨areaIndex (4,5,8),true,(23387/250000)⟩, ⟨areaIndex (2,4,8),true,(159069/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 61,[50, 36, 20, 184, 198, 37, 148],⟨areaIndex (0,3,7),true,(21373/100000)⟩⟩, .regular ⟨.polynomial 28,[7, 9, 164, 21, 194, 165, 145],⟨areaIndex (0,3,8),true,(123653/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 31, 22, 172, 5, 30, 157],⟨areaIndex (7,8,9),true,(15519/125000)⟩⟩, .regular ⟨.polynomial 62,[206, 38, 19, 194, 53, 172, 158],⟨areaIndex (1,7,9),true,(15869/125000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 199, 186],⟨areaIndex (0,1,4),true,(487033/1000000)⟩⟩, .regular ⟨.polynomial 69,[160, 9, 7],⟨areaIndex (0,4,7),false,(535271/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[161, 36, 8],⟨areaIndex (0,2,7),false,(274417/1000000)⟩⟩, .regular ⟨.polynomial 70,[162, 202, 16],⟨areaIndex (0,2,8),false,(598889/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 37, 178],⟨areaIndex (0,2,8),true,(469509/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 204, 174],⟨areaIndex (0,3,4),true,(309653/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 201, 46],⟨areaIndex (0,3,9),true,(94119/200000)⟩⟩, .regular ⟨.polynomial 64,[40, 202, 8],⟨areaIndex (0,8,9),true,(13523/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(13523/31250)⟩, ⟨areaIndex (0,3,9),true,(94119/200000)⟩, ⟨areaIndex (0,3,4),true,(309653/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(469509/1000000)⟩, ⟨areaIndex (0,2,8),false,(598889/1000000)⟩, ⟨areaIndex (0,2,7),false,(274417/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(535271/1000000)⟩, ⟨areaIndex (0,1,4),true,(487033/1000000)⟩, ⟨areaIndex (1,7,9),true,(15869/125000)⟩,
   ⟨areaIndex (7,8,9),true,(15519/125000)⟩, ⟨areaIndex (0,3,8),true,(123653/1000000)⟩, ⟨areaIndex (0,3,7),true,(21373/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[43, 196, 25],⟨areaIndex (1,2,3),true,(367413/1000000)⟩⟩, .regular ⟨.polynomial 37,[197, 9, 49],⟨areaIndex (1,3,9),true,(383817/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[179, 177, 24],⟨areaIndex (3,4,5),true,(69887/250000)⟩⟩, .regular ⟨.polynomial 40,[2],⟨areaIndex (1,2,5),true,(367413/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1],⟨areaIndex (2,3,5),false,(180113/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[174, 199, 212, 17, 6, 3, 181],⟨areaIndex (3,8,9),true,(182439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[173, 20, 48, 22, 25, 165],⟨areaIndex (2,5,7),false,(31577/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[174, 28, 214, 10, 215, 42],⟨areaIndex (4,5,8),true,(9447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[12, 190, 49, 24, 10, 198, 185],⟨areaIndex (3,4,7),true,(35937/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[13, 191, 50, 25, 10, 196, 3],⟨areaIndex (3,7,9),true,(43917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[14, 192, 51, 26, 42, 36, 30],⟨areaIndex (4,7,9),true,(116993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[17, 51, 52, 218, 178, 16],⟨areaIndex (0,2,8),false,(9191/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(9191/15625)⟩, ⟨areaIndex (4,7,9),true,(116993/500000)⟩, ⟨areaIndex (3,7,9),true,(43917/250000)⟩,
   ⟨areaIndex (3,4,7),true,(35937/250000)⟩, ⟨areaIndex (4,5,8),true,(9447/100000)⟩, ⟨areaIndex (2,5,7),false,(31577/125000)⟩,
   ⟨areaIndex (3,8,9),true,(182439/1000000)⟩, ⟨areaIndex (2,3,5),false,(180113/250000)⟩, ⟨areaIndex (1,2,5),true,(367413/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(69887/250000)⟩, ⟨areaIndex (1,3,9),true,(383817/1000000)⟩, ⟨areaIndex (1,2,3),true,(367413/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[18, 52, 53, 219, 177, 43],⟨areaIndex (0,8,9),false,(571243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,5, false⟩,[19, 53, 54, 220, 32, 172, 6],⟨areaIndex (2,5,8),false,(561791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[20, 54, 55, 221, 46, 3],⟨areaIndex (4,8,9),true,(92989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[180, 4, 218, 57, 180],⟨areaIndex (0,4,7),false,(20959/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 25, 219, 57, 231, 53, 215],⟨areaIndex (1,2,7),true,(140017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[179, 7, 25, 213, 24, 19, 49],⟨areaIndex (0,4,7),true,(86851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[180, 8, 26, 214, 30, 28, 18],⟨areaIndex (0,7,8),true,(45801/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[181, 9, 27, 215, 213, 196, 4],⟨areaIndex (4,7,8),true,(108207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[177, 12, 195, 197, 207, 46, 47],⟨areaIndex (2,8,9),true,(116571/1000000)⟩⟩, .regular ⟨.polynomial 44,[203, 1],⟨areaIndex (2,4,5),true,(708057/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[38, 3, 204],⟨areaIndex (0,2,8),true,(48293/100000)⟩⟩, .regular ⟨.polynomial 2,[7, 230, 3],⟨areaIndex (0,7,8),false,(20173/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(20173/62500)⟩, ⟨areaIndex (0,2,8),true,(48293/100000)⟩, ⟨areaIndex (2,4,5),true,(708057/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(116571/1000000)⟩, ⟨areaIndex (4,7,8),true,(108207/1000000)⟩, ⟨areaIndex (0,7,8),true,(45801/200000)⟩,
   ⟨areaIndex (0,4,7),true,(86851/200000)⟩, ⟨areaIndex (1,2,7),true,(140017/1000000)⟩, ⟨areaIndex (0,4,7),false,(20959/40000)⟩,
   ⟨areaIndex (4,8,9),true,(92989/500000)⟩, ⟨areaIndex (2,5,8),false,(561791/1000000)⟩, ⟨areaIndex (0,8,9),false,(571243/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[6, 227, 13],⟨areaIndex (0,4,9),true,(761241/1000000)⟩⟩, .regular ⟨.polynomial 45,[190, 7, 228],⟨areaIndex (4,7,9),false,(161853/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 39, 40],⟨areaIndex (1,2,4),true,(49739/100000)⟩⟩, .regular ⟨.polynomial 50,[23, 214, 226, 216, 191],⟨areaIndex (2,5,9),true,(40393/250000)⟩⟩,
   .regular ⟨.polynomial 51,[218, 0, 215, 6, 23],⟨areaIndex (2,4,9),true,(3841/31250)⟩⟩, .regular ⟨.polynomial 55,[236, 18, 4, 9, 13],⟨areaIndex (4,8,9),true,(39747/200000)⟩⟩,
   .regular ⟨.polynomial 56,[243, 8, 238, 26, 191],⟨areaIndex (0,2,5),true,(11637/100000)⟩⟩, .regular ⟨.polynomial 57,[0, 206, 236, 220, 17],⟨areaIndex (0,3,5),true,(61157/500000)⟩⟩,
   .regular ⟨.polynomial 58,[48, 12, 14, 214, 8],⟨areaIndex (2,4,7),true,(2798/15625)⟩⟩, .regular ⟨.polynomial 59,[15, 214, 236, 0, 7],⟨areaIndex (0,2,7),true,(176207/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 14, 241, 216, 10],⟨areaIndex (2,4,8),true,(188697/1000000)⟩⟩, .regular ⟨.polynomial 15,[245, 6, 10, 234, 195],⟨areaIndex (0,2,9),true,(4627/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(4627/40000)⟩, ⟨areaIndex (2,4,8),true,(188697/1000000)⟩, ⟨areaIndex (0,2,7),true,(176207/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(2798/15625)⟩, ⟨areaIndex (0,3,5),true,(61157/500000)⟩, ⟨areaIndex (0,2,5),true,(11637/100000)⟩,
   ⟨areaIndex (4,8,9),true,(39747/200000)⟩, ⟨areaIndex (2,4,9),true,(3841/31250)⟩, ⟨areaIndex (2,5,9),true,(40393/250000)⟩,
   ⟨areaIndex (1,2,4),true,(49739/100000)⟩, ⟨areaIndex (4,7,9),false,(161853/500000)⟩, ⟨areaIndex (0,4,9),true,(761241/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[0, 212, 11, 223, 202],⟨areaIndex (2,4,9),true,(24971/200000)⟩⟩, .regular ⟨.polynomial 24,[19, 16, 240, 2, 12, 219, 25],⟨areaIndex (4,7,9),true,(118123/500000)⟩⟩,
   .regular ⟨.polynomial 25,[45, 213, 232, 6, 245, 235, 195],⟨areaIndex (0,1,8),true,(151767/500000)⟩⟩, .regular ⟨.polynomial 61,[46, 29, 14, 235, 249, 30, 199],⟨areaIndex (0,3,7),true,(226209/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 10, 215, 15, 245, 216, 196],⟨areaIndex (0,3,8),true,(129189/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 22, 16, 223, 5, 21, 208],⟨areaIndex (7,8,9),true,(130199/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[257, 4, 15, 245, 49, 223, 209],⟨areaIndex (1,7,9),true,(132081/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 250, 237],⟨areaIndex (0,1,4),true,(244767/500000)⟩⟩,
   .regular ⟨.polynomial 69,[211, 10, 11],⟨areaIndex (0,4,7),false,(126051/250000)⟩⟩, .regular ⟨.polynomial 69,[212, 27, 12],⟨areaIndex (0,2,7),false,(61539/250000)⟩⟩,
   .regular ⟨.polynomial 70,[213, 253, 11],⟨areaIndex (0,2,8),false,(288893/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 254, 224],⟨areaIndex (0,3,4),true,(315189/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(315189/1000000)⟩, ⟨areaIndex (0,2,8),false,(288893/500000)⟩, ⟨areaIndex (0,2,7),false,(61539/250000)⟩,
   ⟨areaIndex (0,4,7),false,(126051/250000)⟩, ⟨areaIndex (0,1,4),true,(244767/500000)⟩, ⟨areaIndex (1,7,9),true,(132081/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(130199/1000000)⟩, ⟨areaIndex (0,3,8),true,(129189/1000000)⟩, ⟨areaIndex (0,3,7),true,(226209/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(151767/500000)⟩, ⟨areaIndex (4,7,9),true,(118123/500000)⟩, ⟨areaIndex (2,4,9),true,(24971/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[8, 251, 38],⟨areaIndex (0,3,9),true,(494877/1000000)⟩⟩, .regular ⟨.polynomial 74,[31, 252, 11],⟨areaIndex (0,4,9),true,(763501/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[31, 253, 8],⟨areaIndex (0,8,9),true,(113051/250000)⟩⟩, .regular ⟨.polynomial 37,[247, 8, 41],⟨areaIndex (1,3,9),true,(400749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[221, 246, 259, 13, 3, 0, 228],⟨areaIndex (3,8,9),true,(93977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[6, 235, 34, 19, 5, 243, 230],⟨areaIndex (3,4,7),true,(36899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 236, 35, 20, 5, 241, 1],⟨areaIndex (3,7,9),true,(186643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 237, 36, 21, 5, 18, 25],⟨areaIndex (4,7,9),true,(125091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[11, 36, 37, 263, 223, 10],⟨areaIndex (0,2,8),false,(561903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[12, 37, 38, 264, 9, 3],⟨areaIndex (3,4,8),true,(47433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[13, 38, 39, 265, 8, 2],⟨areaIndex (4,8,9),true,(21/100)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[221, 4, 16, 255, 15, 11, 9],⟨areaIndex (0,4,7),true,(445741/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(445741/1000000)⟩, ⟨areaIndex (4,8,9),true,(21/100)⟩, ⟨areaIndex (3,4,8),true,(47433/500000)⟩,
   ⟨areaIndex (0,2,8),false,(561903/1000000)⟩, ⟨areaIndex (4,7,9),true,(125091/500000)⟩, ⟨areaIndex (3,7,9),true,(186643/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36899/250000)⟩, ⟨areaIndex (3,8,9),true,(93977/500000)⟩, ⟨areaIndex (1,3,9),true,(400749/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(113051/250000)⟩, ⟨areaIndex (0,4,9),true,(763501/1000000)⟩, ⟨areaIndex (0,3,9),true,(494877/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[222, 5, 17, 256, 21, 19, 9],⟨areaIndex (0,7,8),true,(239247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[223, 6, 18, 257, 255, 3, 2],⟨areaIndex (4,7,8),true,(112569/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[229, 28, 2],⟨areaIndex (2,4,7),false,(47507/200000)⟩⟩, .regular ⟨.polynomial 72,[29, 2, 245],⟨areaIndex (0,2,8),true,(254227/500000)⟩⟩,
   .regular ⟨.polynomial 72,[7, 30, 246],⟨areaIndex (0,7,8),false,(36587/125000)⟩⟩, .regular ⟨.polynomial 45,[230, 5, 268],⟨areaIndex (4,7,9),false,(15611/50000)⟩⟩,
   .regular ⟨.polynomial 58,[32, 4, 6, 248, 3],⟨areaIndex (0,7,8),true,(129011/500000)⟩⟩, .regular ⟨.polynomial 58,[33, 5, 7, 249, 2],⟨areaIndex (2,4,7),true,(41879/200000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 249, 271, 0, 2],⟨areaIndex (0,2,7),true,(195143/1000000)⟩⟩, .regular ⟨.polynomial 73,[5, 7, 276, 251, 4],⟨areaIndex (2,4,8),true,(225097/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[237, 277, 0],⟨areaIndex (0,2,8),false,(270693/500000)⟩⟩, .regular ⟨.polynomial 63,[0, 4, 253],⟨areaIndex (0,2,7),false,(47591/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(47591/250000)⟩, ⟨areaIndex (0,2,8),false,(270693/500000)⟩, ⟨areaIndex (2,4,8),true,(225097/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(195143/1000000)⟩, ⟨areaIndex (2,4,7),true,(41879/200000)⟩, ⟨areaIndex (0,7,8),true,(129011/500000)⟩,
   ⟨areaIndex (4,7,9),false,(15611/50000)⟩, ⟨areaIndex (0,7,8),false,(36587/125000)⟩, ⟨areaIndex (0,2,8),true,(254227/500000)⟩,
   ⟨areaIndex (2,4,7),false,(47507/200000)⟩, ⟨areaIndex (4,7,8),true,(112569/1000000)⟩, ⟨areaIndex (0,7,8),true,(239247/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (0,2,7)) (low := (195143/1000000))
    (high := (47591/250000)) hb19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmmpStage1
