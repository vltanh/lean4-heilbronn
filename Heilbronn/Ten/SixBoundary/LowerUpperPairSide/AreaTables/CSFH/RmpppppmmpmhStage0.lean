module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((756997/2000000),(318567/500000)), ((21139/200000),(290301/500000)), ((493/1000),(881577/1000000)), ((83193/200000),(907/1000)), ((493/1000),(881577/1000000)), ((482729/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8811/31250),(788577/1000000)), ((193601/1000000),(666129/1000000)), ((21133/200000),(580459/1000000)), ((85523/200000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(557673/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(418582659841/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(781932789/1000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(399078459/1000000000)⟩, ⟨areaIndex (2,3,5),false,(954151/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(40118196213/50000000000)⟩, ⟨areaIndex (1,5,9),false,(190649649547/200000000000)⟩, ⟨areaIndex (1,4,9),false,(169576292157/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(1243003/2000000)⟩,
   ⟨areaIndex (0,4,9),false,(1699017216367/2000000000000)⟩, ⟨areaIndex (0,4,5),false,(1095802855731/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(1243003/2000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(437520829341/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(566619893627/2000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(62479170659/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(493/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(100915744617/400000000000)⟩, ⟨areaIndex (0,1,3),true,(152983408687/400000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (418582659841/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (781932789/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (399078459/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (40118196213/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190649649547/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (169576292157/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1243003/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1699017216367/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1095802855731/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1243003/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437520829341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (566619893627/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (62479170659/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (493/1000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (100915744617/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (152983408687/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 6 1 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 8 1 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 7 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 6 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,6,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((105741/100000),[(2,5,9)]), ((105741/100000),[(0,2,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 0 1 2 9 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,5,6) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (5,6,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 7 2 3 5 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 3 5 2 4 8 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 8 1 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,3,5) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 3 2 5 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,5,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 42, 30],⟨areaIndex (2,3,8),false,(768151/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 43, 27],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[86, 48, 78, 63, 17],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 50, 61, 53, 5],⟨areaIndex (1,2,3),true,(94749/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 45, 51, 50, 9],⟨areaIndex (2,4,9),true,(102271/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 44, 50, 47, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 35, 62, 53, 11],⟨areaIndex (1,3,9),true,(23837/250000)⟩⟩, .regular ⟨.polynomial 7,[88, 43, 77, 63, 21],⟨areaIndex (1,4,5),true,(325461/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 27, 61, 38, 9],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 28, 50, 39, 10],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 78, 29, 84, 39, 79, 23],⟨areaIndex (3,8,9),true,(23331/200000)⟩⟩, .regular ⟨.polynomial 11,[67, 75, 40, 91, 4, 78, 18],⟨areaIndex (0,3,6),true,(104229/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(104229/1000000)⟩, ⟨areaIndex (3,8,9),true,(23331/200000)⟩, ⟨areaIndex (2,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,4,5),true,(325461/1000000)⟩, ⟨areaIndex (1,3,9),true,(23837/250000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(102271/1000000)⟩, ⟨areaIndex (1,2,3),true,(94749/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(768151/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 78, 48, 90, 68, 81, 21],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 13,[33, 95, 76, 5, 78, 67, 21],⟨areaIndex (0,5,7),true,(23493/250000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 53, 45, 73, 69, 4, 13],⟨areaIndex (1,5,7),true,(65629/500000)⟩⟩, .regular ⟨.polynomial 15,[84, 44, 77, 51, 83, 45, 29],⟨areaIndex (4,8,9),true,(125891/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[99, 43, 89, 70, 97, 50, 26],⟨areaIndex (0,4,7),true,(8919/62500)⟩⟩, .regular ⟨.polynomial 17,[68, 40, 53, 57, 67, 42, 20],⟨areaIndex (3,6,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 84, 48],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 19,[29, 10, 49],⟨areaIndex (1,3,8),false,(39301/50000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 58, 40],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 21,[51, 3, 44],⟨areaIndex (3,5,6),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 11, 41],⟨areaIndex (3,5,9),true,(60531/200000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (105741/100000)⟩ [2, 34] ⟨areaIndex (0,2,9),true,(60027/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(60027/500000)⟩, ⟨areaIndex (3,5,9),true,(60531/200000)⟩, ⟨areaIndex (3,5,6),true,(56303/200000)⟩,
   ⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (1,3,8),false,(39301/50000)⟩, ⟨areaIndex (0,3,5),true,(59691/200000)⟩,
   ⟨areaIndex (3,6,8),true,(19103/200000)⟩, ⟨areaIndex (0,4,7),true,(8919/62500)⟩, ⟨areaIndex (4,8,9),true,(125891/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(65629/500000)⟩, ⟨areaIndex (0,5,7),true,(23493/250000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[94],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 25,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[76],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[73],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[44, 77, 100, 103, 97, 72, 61],⟨areaIndex (4,7,8),true,(1762/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[42, 55, 95, 98, 108, 83, 14],⟨areaIndex (1,7,8),true,(99493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[43, 56, 96, 99, 18, 65, 8],⟨areaIndex (3,6,8),true,(15863/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 57, 97, 100, 103, 65, 62],⟨areaIndex (3,7,8),true,(124571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[45, 58, 98, 101, 103, 64, 9],⟨areaIndex (3,8,9),true,(160157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[45, 57, 96, 16, 117, 94, 91],⟨areaIndex (1,2,7),true,(56681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[45, 54, 97, 20, 48, 35],⟨areaIndex (3,5,7),false,(132693/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 3, 5, 90, 93, 82, 72],⟨areaIndex (2,7,9),true,(115007/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(115007/1000000)⟩, ⟨areaIndex (3,5,7),false,(132693/200000)⟩, ⟨areaIndex (1,2,7),true,(56681/500000)⟩,
   ⟨areaIndex (3,8,9),true,(160157/1000000)⟩, ⟨areaIndex (3,7,8),true,(124571/1000000)⟩, ⟨areaIndex (3,6,8),true,(15863/125000)⟩,
   ⟨areaIndex (1,7,8),true,(99493/1000000)⟩, ⟨areaIndex (4,7,8),true,(1762/15625)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[42, 53, 88, 6, 93, 69, 68],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 67, 27, 85, 121, 120, 118],⟨areaIndex (0,1,8),true,(16059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 68, 28, 86, 12],⟨areaIndex (2,3,8),false,(702849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 69, 29, 87, 90, 42],⟨areaIndex (2,4,8),false,(167159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[14, 70, 30, 88, 44, 42],⟨areaIndex (2,8,9),false,(654839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 9, 80, 90, 125, 124, 3],⟨areaIndex (0,1,7),true,(67997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 10, 81, 91, 92, 32],⟨areaIndex (2,5,7),true,(13317/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[46, 70, 0, 88, 90, 75, 20],⟨areaIndex (3,7,9),true,(115117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[47, 70, 34, 88, 16, 17],⟨areaIndex (3,4,8),false,(267419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 16, 84, 90, 91, 35],⟨areaIndex (2,5,7),true,(111987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 17, 85, 91, 18, 1],⟨areaIndex (3,4,7),false,(258073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[6, 64, 11, 86, 90, 70, 69],⟨areaIndex (5,6,7),true,(23883/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(23883/200000)⟩, ⟨areaIndex (3,4,7),false,(258073/1000000)⟩, ⟨areaIndex (2,5,7),true,(111987/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(267419/1000000)⟩, ⟨areaIndex (3,7,9),true,(115117/1000000)⟩, ⟨areaIndex (2,5,7),true,(13317/125000)⟩,
   ⟨areaIndex (0,1,7),true,(67997/500000)⟩, ⟨areaIndex (2,8,9),false,(654839/1000000)⟩, ⟨areaIndex (2,4,8),false,(167159/250000)⟩,
   ⟨areaIndex (2,3,8),false,(702849/1000000)⟩, ⟨areaIndex (0,1,8),true,(16059/125000)⟩, ⟨areaIndex (3,4,7),true,(57279/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 69, 16, 78, 131, 129, 6],⟨areaIndex (0,1,8),true,(349/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 70, 17, 79, 99, 3],⟨areaIndex (2,5,8),true,(112977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[15, 71, 18, 80, 23, 3],⟨areaIndex (3,4,8),false,(256389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[52, 70, 18, 81, 25, 98],⟨areaIndex (2,3,8),false,(689153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[53, 71, 19, 82, 103, 55, 47],⟨areaIndex (2,4,8),false,(654951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[54, 72, 20, 83, 57, 55],⟨areaIndex (2,8,9),false,(648873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[54, 73, 38, 80, 131, 29, 30],⟨areaIndex (0,2,8),true,(92693/500000)⟩⟩, .regular ⟨.polynomial 27,[25, 76],⟨areaIndex (1,3,5),true,(699343/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 110, 101],⟨areaIndex (1,2,4),true,(149681/500000)⟩⟩, .regular ⟨.polynomial 29,[112, 111, 20],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩,
   .regular ⟨.polynomial 30,[103, 97, 29],⟨areaIndex (2,4,8),true,(18673/62500)⟩⟩, .regular ⟨.polynomial 31,[13, 23, 79],⟨areaIndex (2,5,9),true,(159997/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(159997/500000)⟩, ⟨areaIndex (2,4,8),true,(18673/62500)⟩, ⟨areaIndex (1,3,4),true,(150279/500000)⟩,
   ⟨areaIndex (1,2,4),true,(149681/500000)⟩, ⟨areaIndex (1,3,5),true,(699343/1000000)⟩, ⟨areaIndex (0,2,8),true,(92693/500000)⟩,
   ⟨areaIndex (2,8,9),false,(648873/1000000)⟩, ⟨areaIndex (2,4,8),false,(654951/1000000)⟩, ⟨areaIndex (2,3,8),false,(689153/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(256389/1000000)⟩, ⟨areaIndex (2,5,8),true,(112977/1000000)⟩, ⟨areaIndex (0,1,8),true,(349/2500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[99, 24, 77],⟨areaIndex (2,8,9),true,(301007/1000000)⟩⟩, .regular ⟨.polynomial 33,[91, 30, 84],⟨areaIndex (3,5,6),true,(39113/125000)⟩⟩,
   .regular ⟨.polynomial 34,[92, 30, 83],⟨areaIndex (3,5,7),true,(310571/1000000)⟩⟩, .regular ⟨.polynomial 35,[93, 30, 82],⟨areaIndex (3,5,9),true,(346157/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[90, 35, 85],⟨areaIndex (4,5,7),true,(18673/62500)⟩⟩, .regular ⟨.polynomial 37,[17, 85, 83],⟨areaIndex (5,6,9),true,(61083/200000)⟩⟩,
   .regular ⟨.polynomial 2,[150, 112, 41, 9, 81],⟨areaIndex (1,2,5),true,(167953/1000000)⟩⟩, .regular ⟨.polynomial 38,[144, 106, 12, 112, 14],⟨areaIndex (0,2,7),true,(96327/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 115, 126, 118, 70],⟨areaIndex (1,2,3),true,(102517/1000000)⟩⟩, .regular ⟨.polynomial 4,[120, 9, 116, 115, 43],⟨areaIndex (2,4,9),true,(5647/50000)⟩⟩,
   .regular ⟨.polynomial 5,[116, 109, 115, 20, 17],⟨areaIndex (2,5,7),true,(57293/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 103, 13, 118, 43],⟨areaIndex (1,3,9),true,(122503/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(122503/1000000)⟩, ⟨areaIndex (2,5,7),true,(57293/500000)⟩, ⟨areaIndex (2,4,9),true,(5647/50000)⟩,
   ⟨areaIndex (1,2,3),true,(102517/1000000)⟩, ⟨areaIndex (0,2,7),true,(96327/1000000)⟩, ⟨areaIndex (1,2,5),true,(167953/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(61083/200000)⟩, ⟨areaIndex (4,5,7),true,(18673/62500)⟩, ⟨areaIndex (3,5,9),true,(346157/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(310571/1000000)⟩, ⟨areaIndex (3,5,6),true,(39113/125000)⟩, ⟨areaIndex (2,8,9),true,(301007/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[3, 9, 127, 122, 82],⟨areaIndex (2,3,7),true,(97337/1000000)⟩⟩, .regular ⟨.polynomial 9,[123, 92, 13, 103, 74],⟨areaIndex (2,5,8),true,(57917/500000)⟩⟩,
   .regular ⟨.polynomial 41,[129, 9, 128, 11, 27],⟨areaIndex (1,5,7),true,(219583/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 139, 11, 155, 3, 142, 82],⟨areaIndex (0,3,6),true,(113951/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 142, 112, 27, 20, 145, 85],⟨areaIndex (0,3,8),true,(120209/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 43, 17, 132, 124, 2, 51],⟨areaIndex (1,7,9),true,(9859/100000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 14, 17, 114, 8, 108, 52],⟨areaIndex (4,8,9),true,(156469/1000000)⟩⟩, .regular ⟨.polynomial 16,[162, 14, 60, 133, 160, 42, 89],⟨areaIndex (0,4,7),true,(9637/62500)⟩⟩,
   .regular ⟨.polynomial 44,[22, 101, 134, 110, 135, 106, 33],⟨areaIndex (1,5,8),true,(175337/1000000)⟩⟩, .regular ⟨.polynomial 45,[132, 101, 117, 45, 127, 37, 55],⟨areaIndex (4,7,9),true,(112017/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 148, 112],⟨areaIndex (0,3,5),true,(306209/1000000)⟩⟩, .regular ⟨.polynomial 19,[93, 2, 113],⟨areaIndex (1,3,8),false,(360917/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(360917/500000)⟩, ⟨areaIndex (0,3,5),true,(306209/1000000)⟩, ⟨areaIndex (4,7,9),true,(112017/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(175337/1000000)⟩, ⟨areaIndex (0,4,7),true,(9637/62500)⟩, ⟨areaIndex (4,8,9),true,(156469/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(9859/100000)⟩, ⟨areaIndex (0,3,8),true,(120209/1000000)⟩, ⟨areaIndex (0,3,6),true,(113951/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(219583/1000000)⟩, ⟨areaIndex (2,5,8),true,(57917/500000)⟩, ⟨areaIndex (2,3,7),true,(97337/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[13, 48, 104],⟨areaIndex (2,5,9),true,(322593/1000000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (105741/100000)⟩ [0, 96] ⟨areaIndex (0,2,9),true,(66493/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[102, 13, 158, 18, 155, 27, 119],⟨areaIndex (4,7,8),true,(114869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[100, 113, 153, 156, 45, 141, 12],⟨areaIndex (1,7,8),true,(121783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[101, 114, 154, 157, 12, 123, 26],⟨areaIndex (3,6,8),true,(66941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[102, 115, 155, 158, 161, 52, 26],⟨areaIndex (3,7,8),true,(133589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[102, 8, 153, 10, 174, 33, 148],⟨areaIndex (1,2,7),true,(115591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 3, 146, 149, 138, 30],⟨areaIndex (2,7,9),true,(119799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[98, 109, 14, 4, 34, 125, 124],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[41, 3, 132, 20, 177, 176, 44],⟨areaIndex (0,1,7),true,(138643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[42, 4, 133, 21, 27, 38, 13],⟨areaIndex (1,5,7),true,(120353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[98, 30, 24, 140, 142, 127, 31],⟨areaIndex (3,7,9),true,(59853/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(59853/500000)⟩, ⟨areaIndex (1,5,7),true,(120353/500000)⟩, ⟨areaIndex (0,1,7),true,(138643/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(117057/1000000)⟩, ⟨areaIndex (2,7,9),true,(119799/1000000)⟩, ⟨areaIndex (1,2,7),true,(115591/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(133589/1000000)⟩, ⟨areaIndex (3,6,8),true,(66941/500000)⟩, ⟨areaIndex (1,7,8),true,(121783/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(114869/1000000)⟩, ⟨areaIndex (0,2,9),true,(66493/500000)⟩, ⟨areaIndex (2,5,9),true,(322593/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[99, 122, 22, 37, 143, 128, 32],⟨areaIndex (3,8,9),true,(35759/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[44, 10, 136, 142, 143, 23],⟨areaIndex (2,5,7),true,(7187/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[45, 11, 137, 143, 70, 47],⟨areaIndex (3,4,7),false,(51101/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[45, 116, 7, 138, 142, 122, 33],⟨areaIndex (5,6,7),true,(30861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[65, 121, 10, 130, 183, 181, 6],⟨areaIndex (0,1,8),true,(34993/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[66, 122, 11, 131, 74, 2],⟨areaIndex (3,4,8),false,(256029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[103, 121, 5, 132, 153, 105, 32],⟨areaIndex (2,4,8),false,(653733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[103, 122, 24, 129, 180, 78, 17],⟨areaIndex (0,2,8),true,(20027/100000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 125],⟨areaIndex (1,3,5),true,(721633/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 159, 150],⟨areaIndex (1,2,4),true,(301591/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[161, 160, 13],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩, .regular ⟨.polynomial 46,[117, 162, 12],⟨areaIndex (3,5,7),false,(131293/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(131293/200000)⟩, ⟨areaIndex (1,3,4),true,(303057/1000000)⟩, ⟨areaIndex (1,2,4),true,(301591/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(721633/1000000)⟩, ⟨areaIndex (0,2,8),true,(20027/100000)⟩, ⟨areaIndex (2,4,8),false,(653733/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(256029/1000000)⟩, ⟨areaIndex (0,1,8),true,(34993/250000)⟩, ⟨areaIndex (5,6,7),true,(30861/250000)⟩,
   ⟨areaIndex (3,4,7),false,(51101/200000)⟩, ⟨areaIndex (2,5,7),true,(7187/62500)⟩, ⟨areaIndex (3,8,9),true,(35759/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[153, 147, 21],⟨areaIndex (2,4,8),true,(300869/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 17, 129],⟨areaIndex (2,5,9),true,(327791/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[149, 18, 127],⟨areaIndex (2,8,9),true,(305799/1000000)⟩⟩, .regular ⟨.polynomial 33,[141, 22, 134],⟨areaIndex (3,5,6),true,(159941/500000)⟩⟩,
   .regular ⟨.polynomial 34,[142, 22, 133],⟨areaIndex (3,5,7),true,(319589/1000000)⟩⟩, .regular ⟨.polynomial 35,[143, 16, 132],⟨areaIndex (3,5,9),true,(72959/200000)⟩⟩,
   .regular ⟨.polynomial 36,[140, 27, 135],⟨areaIndex (4,5,7),true,(300869/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 135, 133],⟨areaIndex (5,6,9),true,(77361/250000)⟩⟩,
   .regular ⟨.polynomial 2,[200, 162, 91, 10, 131],⟨areaIndex (1,2,5),true,(84329/500000)⟩⟩, .regular ⟨.polynomial 38,[194, 156, 13, 162, 14],⟨areaIndex (0,2,7),true,(1541/15625)⟩⟩,
   .regular ⟨.polynomial 3,[1, 165, 176, 168, 120],⟨areaIndex (1,2,3),true,(102601/1000000)⟩⟩, .regular ⟨.polynomial 4,[170, 9, 166, 165, 93],⟨areaIndex (2,4,9),true,(56979/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(56979/500000)⟩, ⟨areaIndex (1,2,3),true,(102601/1000000)⟩, ⟨areaIndex (0,2,7),true,(1541/15625)⟩,
   ⟨areaIndex (1,2,5),true,(84329/500000)⟩, ⟨areaIndex (5,6,9),true,(77361/250000)⟩, ⟨areaIndex (4,5,7),true,(300869/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(72959/200000)⟩, ⟨areaIndex (3,5,7),true,(319589/1000000)⟩, ⟨areaIndex (3,5,6),true,(159941/500000)⟩,
   ⟨areaIndex (2,8,9),true,(305799/1000000)⟩, ⟨areaIndex (2,5,9),true,(327791/1000000)⟩, ⟨areaIndex (2,4,8),true,(300869/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[1, 152, 13, 167, 92],⟨areaIndex (1,3,9),true,(15411/125000)⟩⟩, .regular ⟨.polynomial 40,[2, 8, 176, 171, 131],⟨areaIndex (2,3,7),true,(49149/500000)⟩⟩,
   .regular ⟨.polynomial 9,[172, 141, 12, 152, 123],⟨areaIndex (2,5,8),true,(29181/250000)⟩⟩, .regular ⟨.polynomial 11,[18, 187, 9, 203, 2, 190, 130],⟨areaIndex (0,3,6),true,(118021/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 190, 160, 23, 19, 193, 133],⟨areaIndex (0,3,8),true,(122863/1000000)⟩⟩, .regular ⟨.polynomial 47,[146, 6, 164, 20, 2, 180, 41],⟨areaIndex (2,5,7),true,(121231/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 35, 16, 181, 173, 31, 100],⟨areaIndex (1,7,9),true,(104781/1000000)⟩⟩, .regular ⟨.polynomial 16,[210, 12, 44, 181, 208, 34, 137],⟨areaIndex (0,4,7),true,(77983/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 19, 18, 161, 175, 154, 102],⟨areaIndex (4,8,9),true,(32831/200000)⟩⟩, .regular ⟨.polynomial 44,[22, 150, 183, 159, 184, 155, 30],⟨areaIndex (1,5,8),true,(178009/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[181, 150, 166, 38, 176, 34, 104],⟨areaIndex (4,7,9),true,(5801/50000)⟩⟩, .regular ⟨.polynomial 18,[6, 197, 161],⟨areaIndex (0,3,5),true,(308863/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(308863/1000000)⟩, ⟨areaIndex (4,7,9),true,(5801/50000)⟩, ⟨areaIndex (1,5,8),true,(178009/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(32831/200000)⟩, ⟨areaIndex (0,4,7),true,(77983/500000)⟩, ⟨areaIndex (1,7,9),true,(104781/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(121231/1000000)⟩, ⟨areaIndex (0,3,8),true,(122863/1000000)⟩, ⟨areaIndex (0,3,6),true,(118021/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(29181/250000)⟩, ⟨areaIndex (2,3,7),true,(49149/500000)⟩, ⟨areaIndex (1,3,9),true,(15411/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[142, 2, 162],⟨areaIndex (1,3,8),false,(359581/500000)⟩⟩, .regular ⟨.polynomial 20,[7, 41, 153],⟨areaIndex (2,5,9),true,(33403/100000)⟩⟩,
   .support 23 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (105741/100000)⟩ [0, 145] ⟨areaIndex (0,2,9),true,(137701/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[151, 13, 207, 17, 204, 26, 168],⟨areaIndex (4,7,8),true,(28773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[149, 162, 202, 205, 42, 190, 41],⟨areaIndex (1,7,8),true,(62909/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[150, 163, 203, 206, 13, 172, 25],⟨areaIndex (3,6,8),true,(135757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[151, 164, 204, 207, 210, 45, 25],⟨areaIndex (3,7,8),true,(16943/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[151, 8, 202, 11, 223, 33, 197],⟨areaIndex (1,2,7),true,(23167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 3, 195, 198, 187, 29],⟨areaIndex (2,7,9),true,(60259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[147, 158, 14, 4, 34, 174, 173],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[90, 3, 181, 20, 226, 225, 41],⟨areaIndex (0,1,7),true,(138761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[91, 4, 182, 21, 26, 38, 13],⟨areaIndex (1,5,7),true,(122307/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(122307/500000)⟩, ⟨areaIndex (0,1,7),true,(138761/1000000)⟩, ⟨areaIndex (3,4,7),true,(117347/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60259/500000)⟩, ⟨areaIndex (1,2,7),true,(23167/200000)⟩, ⟨areaIndex (3,7,8),true,(16943/125000)⟩,
   ⟨areaIndex (3,6,8),true,(135757/1000000)⟩, ⟨areaIndex (1,7,8),true,(62909/500000)⟩, ⟨areaIndex (4,7,8),true,(28773/250000)⟩,
   ⟨areaIndex (0,2,9),true,(137701/1000000)⟩, ⟨areaIndex (2,5,9),true,(33403/100000)⟩, ⟨areaIndex (1,3,8),false,(359581/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[147, 29, 18, 189, 191, 176, 30],⟨areaIndex (3,7,9),true,(15209/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[148, 171, 22, 36, 192, 177, 31],⟨areaIndex (3,8,9),true,(185759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[43, 10, 185, 191, 118, 44],⟨areaIndex (3,4,7),false,(798/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[93, 164, 6, 186, 190, 170, 31],⟨areaIndex (5,6,7),true,(124021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[40, 169, 9, 178, 231, 229, 5],⟨areaIndex (0,1,8),true,(140489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[41, 170, 10, 179, 122, 2],⟨areaIndex (3,4,8),false,(63869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[151, 169, 4, 180, 201, 153, 30],⟨areaIndex (2,4,8),false,(40851/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[151, 170, 22, 177, 228, 126, 16],⟨areaIndex (0,2,8),true,(204877/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 173],⟨areaIndex (1,3,5),true,(181417/250000)⟩⟩, .regular ⟨.polynomial 28,[13, 207, 198],⟨areaIndex (1,2,4),true,(60367/200000)⟩⟩,
   .regular ⟨.polynomial 29,[209, 208, 12],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩, .regular ⟨.polynomial 46,[165, 210, 11],⟨areaIndex (3,5,7),false,(652557/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(652557/1000000)⟩, ⟨areaIndex (1,3,4),true,(303347/1000000)⟩, ⟨areaIndex (1,2,4),true,(60367/200000)⟩,
   ⟨areaIndex (1,3,5),true,(181417/250000)⟩, ⟨areaIndex (0,2,8),true,(204877/1000000)⟩, ⟨areaIndex (2,4,8),false,(40851/62500)⟩,
   ⟨areaIndex (3,4,8),false,(63869/250000)⟩, ⟨areaIndex (0,1,8),true,(140489/1000000)⟩, ⟨areaIndex (5,6,7),true,(124021/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(798/3125)⟩, ⟨areaIndex (3,8,9),true,(185759/1000000)⟩, ⟨areaIndex (3,7,9),true,(15209/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[201, 195, 20],⟨areaIndex (2,4,8),true,(75273/250000)⟩⟩, .regular ⟨.polynomial 31,[31, 16, 177],⟨areaIndex (2,5,9),true,(334749/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[197, 17, 175],⟨areaIndex (2,8,9),true,(153259/500000)⟩⟩, .regular ⟨.polynomial 33,[189, 21, 182],⟨areaIndex (3,5,6),true,(321757/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[190, 21, 181],⟨areaIndex (3,5,7),true,(40193/125000)⟩⟩, .regular ⟨.polynomial 35,[191, 15, 180],⟨areaIndex (3,5,9),true,(371759/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[188, 26, 183],⟨areaIndex (4,5,7),true,(75273/250000)⟩⟩, .regular ⟨.polynomial 37,[15, 183, 181],⟨areaIndex (5,6,9),true,(310021/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[248, 210, 139, 10, 179],⟨areaIndex (1,2,5),true,(5273/31250)⟩⟩, .regular ⟨.polynomial 38,[242, 204, 13, 210, 14],⟨areaIndex (0,2,7),true,(99297/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 213, 224, 216, 168],⟨areaIndex (1,2,3),true,(10261/100000)⟩⟩, .regular ⟨.polynomial 4,[218, 9, 214, 213, 141],⟨areaIndex (2,4,9),true,(57433/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(57433/500000)⟩, ⟨areaIndex (1,2,3),true,(10261/100000)⟩, ⟨areaIndex (0,2,7),true,(99297/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5273/31250)⟩, ⟨areaIndex (5,6,9),true,(310021/1000000)⟩, ⟨areaIndex (4,5,7),true,(75273/250000)⟩,
   ⟨areaIndex (3,5,9),true,(371759/1000000)⟩, ⟨areaIndex (3,5,7),true,(40193/125000)⟩, ⟨areaIndex (3,5,6),true,(321757/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(153259/500000)⟩, ⟨areaIndex (2,5,9),true,(334749/1000000)⟩, ⟨areaIndex (2,4,8),true,(75273/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[1, 200, 13, 215, 140],⟨areaIndex (1,3,9),true,(123379/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 8, 224, 219, 179],⟨areaIndex (2,3,7),true,(98503/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[220, 189, 12, 200, 171],⟨areaIndex (2,5,8),true,(117519/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 235, 9, 251, 2, 238, 178],⟨areaIndex (0,3,6),true,(119103/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 238, 208, 23, 19, 241, 181],⟨areaIndex (0,3,8),true,(61687/500000)⟩⟩, .regular ⟨.polynomial 47,[194, 6, 212, 20, 2, 228, 40],⟨areaIndex (2,5,7),true,(122307/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 34, 16, 229, 221, 30, 148],⟨areaIndex (1,7,9),true,(106883/1000000)⟩⟩, .regular ⟨.polynomial 16,[258, 12, 43, 229, 256, 33, 185],⟨areaIndex (0,4,7),true,(156329/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 19, 18, 209, 223, 202, 150],⟨areaIndex (4,8,9),true,(16727/100000)⟩⟩, .regular ⟨.polynomial 44,[22, 198, 231, 207, 232, 203, 30],⟨areaIndex (1,5,8),true,(22277/125000)⟩⟩,
   .regular ⟨.polynomial 45,[229, 198, 214, 37, 224, 33, 152],⟨areaIndex (4,7,9),true,(58799/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 245, 209],⟨areaIndex (0,3,5),true,(154687/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(154687/500000)⟩, ⟨areaIndex (4,7,9),true,(58799/500000)⟩, ⟨areaIndex (1,5,8),true,(22277/125000)⟩,
   ⟨areaIndex (4,8,9),true,(16727/100000)⟩, ⟨areaIndex (0,4,7),true,(156329/1000000)⟩, ⟨areaIndex (1,7,9),true,(106883/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(122307/1000000)⟩, ⟨areaIndex (0,3,8),true,(61687/500000)⟩, ⟨areaIndex (0,3,6),true,(119103/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117519/1000000)⟩, ⟨areaIndex (2,3,7),true,(98503/1000000)⟩, ⟨areaIndex (1,3,9),true,(123379/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[190, 2, 210],⟨areaIndex (1,3,8),false,(143791/200000)⟩⟩, .regular ⟨.polynomial 20,[7, 40, 201],⟨areaIndex (2,5,9),true,(13433/40000)⟩⟩,
   .support 23 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (105741/100000)⟩ [0, 193] ⟨areaIndex (0,2,9),true,(138441/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[199, 13, 255, 17, 252, 26, 216],⟨areaIndex (4,7,8),true,(28779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[197, 210, 250, 253, 41, 238, 40],⟨areaIndex (1,7,8),true,(63251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[198, 211, 251, 254, 13, 220, 25],⟨areaIndex (3,6,8),true,(136259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[199, 212, 252, 255, 258, 44, 25],⟨areaIndex (3,7,8),true,(5437/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[199, 8, 250, 11, 271, 33, 245],⟨areaIndex (1,2,7),true,(57931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 3, 243, 246, 235, 29],⟨areaIndex (2,7,9),true,(120619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[195, 206, 14, 4, 34, 222, 221],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[138, 3, 229, 20, 274, 273, 41],⟨areaIndex (0,1,7),true,(138849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[139, 4, 230, 21, 26, 38, 13],⟨areaIndex (1,5,7),true,(3832/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(3832/15625)⟩, ⟨areaIndex (0,1,7),true,(138849/1000000)⟩, ⟨areaIndex (3,4,7),true,(5869/50000)⟩,
   ⟨areaIndex (2,7,9),true,(120619/1000000)⟩, ⟨areaIndex (1,2,7),true,(57931/500000)⟩, ⟨areaIndex (3,7,8),true,(5437/40000)⟩,
   ⟨areaIndex (3,6,8),true,(136259/1000000)⟩, ⟨areaIndex (1,7,8),true,(63251/500000)⟩, ⟨areaIndex (4,7,8),true,(28779/250000)⟩,
   ⟨areaIndex (0,2,9),true,(138441/1000000)⟩, ⟨areaIndex (2,5,9),true,(13433/40000)⟩, ⟨areaIndex (1,3,8),false,(143791/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[195, 29, 18, 237, 239, 224, 30],⟨areaIndex (3,7,9),true,(122407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[196, 219, 22, 36, 240, 225, 31],⟨areaIndex (3,8,9),true,(94103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[43, 10, 233, 239, 166, 44],⟨areaIndex (3,4,7),false,(31909/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[141, 212, 6, 234, 238, 218, 31],⟨areaIndex (5,6,7),true,(15513/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[40, 217, 9, 226, 279, 277, 5],⟨areaIndex (0,1,8),true,(70393/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[41, 218, 10, 227, 170, 2],⟨areaIndex (3,4,8),false,(255161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[199, 217, 4, 228, 249, 201, 30],⟨areaIndex (2,4,8),false,(653513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[199, 218, 22, 225, 276, 174, 16],⟨areaIndex (0,2,8),true,(205913/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 221],⟨areaIndex (1,3,5),true,(45397/62500)⟩⟩, .regular ⟨.polynomial 28,[13, 255, 246],⟨areaIndex (1,2,4),true,(150931/500000)⟩⟩,
   .regular ⟨.polynomial 29,[257, 256, 12],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩, .regular ⟨.polynomial 46,[213, 258, 11],⟨areaIndex (3,5,7),false,(651923/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(651923/1000000)⟩, ⟨areaIndex (1,3,4),true,(15169/50000)⟩, ⟨areaIndex (1,2,4),true,(150931/500000)⟩,
   ⟨areaIndex (1,3,5),true,(45397/62500)⟩, ⟨areaIndex (0,2,8),true,(205913/1000000)⟩, ⟨areaIndex (2,4,8),false,(653513/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(255161/1000000)⟩, ⟨areaIndex (0,1,8),true,(70393/500000)⟩, ⟨areaIndex (5,6,7),true,(15513/125000)⟩,
   ⟨areaIndex (3,4,7),false,(31909/125000)⟩, ⟨areaIndex (3,8,9),true,(94103/500000)⟩, ⟨areaIndex (3,7,9),true,(122407/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[249, 243, 20],⟨areaIndex (2,4,8),true,(75279/250000)⟩⟩, .regular ⟨.polynomial 31,[31, 16, 225],⟨areaIndex (2,5,9),true,(167963/500000)⟩⟩,
   .regular ⟨.polynomial 32,[245, 17, 223],⟨areaIndex (2,8,9),true,(306619/1000000)⟩⟩, .regular ⟨.polynomial 33,[237, 21, 230],⟨areaIndex (3,5,6),true,(322259/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[238, 21, 229],⟨areaIndex (3,5,7),true,(12877/40000)⟩⟩, .regular ⟨.polynomial 35,[239, 15, 228],⟨areaIndex (3,5,9),true,(187103/500000)⟩⟩,
   .regular ⟨.polynomial 36,[236, 26, 231],⟨areaIndex (4,5,7),true,(75279/250000)⟩⟩, .regular ⟨.polynomial 37,[15, 231, 229],⟨areaIndex (5,6,9),true,(38763/125000)⟩⟩,
   .regular ⟨.polynomial 2,[296, 258, 187, 10, 227],⟨areaIndex (1,2,5),true,(21093/125000)⟩⟩, .regular ⟨.polynomial 38,[290, 252, 13, 258, 14],⟨areaIndex (0,2,7),true,(4973/50000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 261, 272, 264, 216],⟨areaIndex (1,2,3),true,(102611/1000000)⟩⟩, .regular ⟨.polynomial 4,[266, 9, 262, 261, 189],⟨areaIndex (2,4,9),true,(5751/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(5751/50000)⟩, ⟨areaIndex (1,2,3),true,(102611/1000000)⟩, ⟨areaIndex (0,2,7),true,(4973/50000)⟩,
   ⟨areaIndex (1,2,5),true,(21093/125000)⟩, ⟨areaIndex (5,6,9),true,(38763/125000)⟩, ⟨areaIndex (4,5,7),true,(75279/250000)⟩,
   ⟨areaIndex (3,5,9),true,(187103/500000)⟩, ⟨areaIndex (3,5,7),true,(12877/40000)⟩, ⟨areaIndex (3,5,6),true,(322259/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(306619/1000000)⟩, ⟨areaIndex (2,5,9),true,(167963/500000)⟩, ⟨areaIndex (2,4,8),true,(75279/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[1, 248, 13, 263, 188],⟨areaIndex (1,3,9),true,(123389/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 8, 272, 267, 227],⟨areaIndex (2,3,7),true,(98543/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[268, 237, 12, 248, 219],⟨areaIndex (2,5,8),true,(58827/500000)⟩⟩, .regular ⟨.polynomial 11,[18, 283, 9, 299, 2, 286, 226],⟨areaIndex (0,3,6),true,(119409/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[241, 5, 259, 19, 1, 275, 39],⟨areaIndex (2,5,7),true,(122449/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 33, 15, 276, 268, 29, 195],⟨areaIndex (1,7,9),true,(1678/15625)⟩⟩,
   .regular ⟨.polynomial 16,[305, 11, 42, 276, 303, 32, 232],⟨areaIndex (0,4,7),true,(156389/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 244, 277, 253, 278, 249, 28],⟨areaIndex (1,5,8),true,(178289/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[275, 244, 260, 35, 270, 31, 198],⟨areaIndex (4,7,9),true,(118171/1000000)⟩⟩, .regular ⟨.polynomial 19,[235, 1, 255],⟨areaIndex (1,3,8),false,(359441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[242, 8, 298, 12, 295, 21, 259],⟨areaIndex (4,7,8),true,(57559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[240, 253, 293, 296, 36, 281, 35],⟨areaIndex (1,7,8),true,(3957/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3957/31250)⟩, ⟨areaIndex (4,7,8),true,(57559/500000)⟩, ⟨areaIndex (1,3,8),false,(359441/500000)⟩,
   ⟨areaIndex (4,7,9),true,(118171/1000000)⟩, ⟨areaIndex (1,5,8),true,(178289/1000000)⟩, ⟨areaIndex (0,4,7),true,(156389/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1678/15625)⟩, ⟨areaIndex (2,5,7),true,(122449/1000000)⟩, ⟨areaIndex (0,3,6),true,(119409/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58827/500000)⟩, ⟨areaIndex (2,3,7),true,(98543/1000000)⟩, ⟨areaIndex (1,3,9),true,(123389/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[241, 254, 294, 297, 8, 263, 20],⟨areaIndex (3,6,8),true,(34099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[242, 255, 295, 298, 301, 39, 20],⟨areaIndex (3,7,8),true,(27199/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[242, 5, 293, 7, 314, 28, 288],⟨areaIndex (1,2,7),true,(23173/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 1, 3, 286, 289, 278, 24],⟨areaIndex (2,7,9),true,(24127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[238, 249, 10, 4, 29, 265, 264],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[181, 3, 272, 15, 317, 316, 36],⟨areaIndex (0,1,7),true,(69447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[182, 4, 273, 16, 21, 33, 10],⟨areaIndex (1,5,7),true,(245357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[238, 261, 16, 30, 282, 267, 25],⟨areaIndex (3,8,9),true,(3781/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[37, 9, 275, 281, 208, 38],⟨areaIndex (3,4,7),false,(12761/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[183, 254, 5, 276, 280, 260, 25],⟨areaIndex (5,6,7),true,(31029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[34, 259, 8, 268, 321, 319, 4],⟨areaIndex (0,1,8),true,(140839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[35, 260, 9, 269, 212, 2],⟨areaIndex (3,4,8),false,(3986/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(3986/15625)⟩, ⟨areaIndex (0,1,8),true,(140839/1000000)⟩, ⟨areaIndex (5,6,7),true,(31029/250000)⟩,
   ⟨areaIndex (3,4,7),false,(12761/50000)⟩, ⟨areaIndex (3,8,9),true,(3781/20000)⟩, ⟨areaIndex (1,5,7),true,(245357/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(69447/500000)⟩, ⟨areaIndex (3,4,7),true,(14673/125000)⟩, ⟨areaIndex (2,7,9),true,(24127/200000)⟩,
   ⟨areaIndex (1,2,7),true,(23173/200000)⟩, ⟨areaIndex (3,7,8),true,(27199/200000)⟩, ⟨areaIndex (3,6,8),true,(34099/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[241, 259, 4, 270, 291, 243, 24],⟨areaIndex (2,4,8),false,(130699/200000)⟩⟩, .regular ⟨.polynomial 27,[13, 262],⟨areaIndex (1,3,5),true,(363237/500000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 296, 287],⟨areaIndex (1,2,4),true,(60373/200000)⟩⟩, .regular ⟨.polynomial 29,[298, 297, 10],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩,
   .regular ⟨.polynomial 46,[254, 299, 9],⟨areaIndex (3,5,7),false,(325907/500000)⟩⟩, .regular ⟨.polynomial 30,[290, 284, 18],⟨areaIndex (2,4,8),true,(150559/500000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 14, 266],⟨areaIndex (2,5,9),true,(84021/250000)⟩⟩, .regular ⟨.polynomial 32,[286, 15, 264],⟨areaIndex (2,8,9),true,(61327/200000)⟩⟩,
   .regular ⟨.polynomial 33,[278, 19, 271],⟨areaIndex (3,5,6),true,(80599/250000)⟩⟩, .regular ⟨.polynomial 34,[279, 19, 270],⟨areaIndex (3,5,7),true,(64399/200000)⟩⟩,
   .regular ⟨.polynomial 35,[280, 14, 269],⟨areaIndex (3,5,9),true,(7501/20000)⟩⟩, .regular ⟨.polynomial 36,[277, 24, 272],⟨areaIndex (4,5,7),true,(150559/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(150559/500000)⟩, ⟨areaIndex (3,5,9),true,(7501/20000)⟩, ⟨areaIndex (3,5,7),true,(64399/200000)⟩,
   ⟨areaIndex (3,5,6),true,(80599/250000)⟩, ⟨areaIndex (2,8,9),true,(61327/200000)⟩, ⟨areaIndex (2,5,9),true,(84021/250000)⟩,
   ⟨areaIndex (2,4,8),true,(150559/500000)⟩, ⟨areaIndex (3,5,7),false,(325907/500000)⟩, ⟨areaIndex (1,3,4),true,(37923/125000)⟩,
   ⟨areaIndex (1,2,4),true,(60373/200000)⟩, ⟨areaIndex (1,3,5),true,(363237/500000)⟩, ⟨areaIndex (2,4,8),false,(130699/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[14, 272, 270],⟨areaIndex (5,6,9),true,(77529/250000)⟩⟩, .regular ⟨.polynomial 2,[337, 299, 228, 10, 268],⟨areaIndex (1,2,5),true,(33749/200000)⟩⟩,
   .regular ⟨.polynomial 4,[305, 7, 301, 300, 228],⟨areaIndex (2,4,9),true,(719/6250)⟩⟩, .regular ⟨.polynomial 39,[40, 287, 11, 302, 227],⟨areaIndex (1,3,9),true,(12339/100000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 6, 311, 306, 266],⟨areaIndex (2,3,7),true,(1971/20000)⟩⟩, .regular ⟨.polynomial 9,[307, 276, 10, 287, 258],⟨areaIndex (2,5,8),true,(14709/125000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 322, 7, 338, 2, 325, 265],⟨areaIndex (0,3,6),true,(7469/62500)⟩⟩, .regular ⟨.polynomial 47,[280, 44, 298, 17, 1, 314, 33],⟨areaIndex (2,5,7),true,(122479/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 29, 13, 315, 307, 25, 234],⟨areaIndex (1,7,9),true,(107529/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 282, 315, 291, 316, 287, 24],⟨areaIndex (1,5,8),true,(178327/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[272, 0, 292],⟨areaIndex (1,3,8),false,(179711/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[276, 289, 329, 332, 29, 317, 28],⟨areaIndex (1,7,8),true,(2533/20000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2533/20000)⟩, ⟨areaIndex (1,3,8),false,(179711/250000)⟩, ⟨areaIndex (1,5,8),true,(178327/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(107529/1000000)⟩, ⟨areaIndex (2,5,7),true,(122479/1000000)⟩, ⟨areaIndex (0,3,6),true,(7469/62500)⟩,
   ⟨areaIndex (2,5,8),true,(14709/125000)⟩, ⟨areaIndex (2,3,7),true,(1971/20000)⟩, ⟨areaIndex (1,3,9),true,(12339/100000)⟩,
   ⟨areaIndex (2,4,9),true,(719/6250)⟩, ⟨areaIndex (1,2,5),true,(33749/200000)⟩, ⟨areaIndex (5,6,9),true,(77529/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[277, 290, 330, 333, 5, 299, 15],⟨areaIndex (3,6,8),true,(34109/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[278, 291, 331, 334, 337, 32, 15],⟨areaIndex (3,7,8),true,(17001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 0, 2, 321, 324, 313, 18],⟨areaIndex (2,7,9),true,(60319/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[273, 284, 6, 3, 23, 300, 299],⟨areaIndex (3,4,7),true,(23477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[216, 2, 307, 11, 352, 351, 29],⟨areaIndex (0,1,7),true,(69451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[217, 3, 308, 12, 15, 27, 7],⟨areaIndex (1,5,7),true,(245379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[273, 296, 12, 24, 317, 302, 19],⟨areaIndex (3,8,9),true,(189339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[30, 44, 310, 316, 243, 31],⟨areaIndex (3,4,7),false,(25521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[218, 289, 5, 311, 315, 295, 19],⟨areaIndex (5,6,7),true,(62059/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[28, 294, 7, 303, 356, 354, 4],⟨areaIndex (0,1,8),true,(8803/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[29, 295, 8, 304, 247, 2],⟨areaIndex (3,4,8),false,(127547/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[276, 294, 4, 305, 326, 278, 20],⟨areaIndex (2,4,8),false,(653493/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(653493/1000000)⟩, ⟨areaIndex (3,4,8),false,(127547/500000)⟩, ⟨areaIndex (0,1,8),true,(8803/62500)⟩,
   ⟨areaIndex (5,6,7),true,(62059/500000)⟩, ⟨areaIndex (3,4,7),false,(25521/100000)⟩, ⟨areaIndex (3,8,9),true,(189339/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(245379/1000000)⟩, ⟨areaIndex (0,1,7),true,(69451/500000)⟩, ⟨areaIndex (3,4,7),true,(23477/200000)⟩,
   ⟨areaIndex (2,7,9),true,(60319/500000)⟩, ⟨areaIndex (3,7,8),true,(17001/125000)⟩, ⟨areaIndex (3,6,8),true,(34109/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[12, 297],⟨areaIndex (1,3,5),true,(1453/2000)⟩⟩, .regular ⟨.polynomial 29,[332, 331, 9],⟨areaIndex (1,3,4),true,(60677/200000)⟩⟩,
   .regular ⟨.polynomial 46,[288, 333, 8],⟨areaIndex (3,5,7),false,(40737/62500)⟩⟩, .regular ⟨.polynomial 31,[19, 12, 299],⟨areaIndex (2,5,9),true,(336117/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[310, 15, 303],⟨areaIndex (3,5,6),true,(80609/250000)⟩⟩, .regular ⟨.polynomial 34,[311, 15, 302],⟨areaIndex (3,5,7),true,(40251/125000)⟩⟩,
   .regular ⟨.polynomial 35,[312, 11, 301],⟨areaIndex (3,5,9),true,(375339/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 303, 301],⟨areaIndex (5,6,9),true,(155059/500000)⟩⟩,
   .regular ⟨.polynomial 40,[69, 2, 339, 334, 294],⟨areaIndex (2,3,7),true,(12319/125000)⟩⟩, .regular ⟨.polynomial 9,[335, 304, 5, 315, 286],⟨areaIndex (2,5,8),true,(29419/250000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 350, 3, 366, 30, 353, 293],⟨areaIndex (0,3,6),true,(59767/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 353, 323, 13, 10, 356, 296],⟨areaIndex (0,3,8),true,(123503/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(123503/1000000)⟩, ⟨areaIndex (0,3,6),true,(59767/500000)⟩, ⟨areaIndex (2,5,8),true,(29419/250000)⟩,
   ⟨areaIndex (2,3,7),true,(12319/125000)⟩, ⟨areaIndex (5,6,9),true,(155059/500000)⟩, ⟨areaIndex (3,5,9),true,(375339/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(40251/125000)⟩, ⟨areaIndex (3,5,6),true,(80609/250000)⟩, ⟨areaIndex (2,5,9),true,(336117/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(40737/62500)⟩, ⟨areaIndex (1,3,4),true,(60677/200000)⟩, ⟨areaIndex (1,3,5),true,(1453/2000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 47,[309, 73, 327, 11, 2, 343, 25],⟨areaIndex (2,5,7),true,(122489/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 310, 343, 319, 344, 315, 17],⟨areaIndex (1,5,8),true,(89167/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 356, 320],⟨areaIndex (0,3,5),true,(309503/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 24, 311],⟨areaIndex (2,5,9),true,(336127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[305, 318, 358, 361, 23, 346, 22],⟨areaIndex (1,7,8),true,(25331/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[306, 319, 359, 362, 6, 328, 12],⟨areaIndex (3,6,8),true,(136447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[307, 320, 360, 363, 366, 26, 12],⟨areaIndex (3,7,8),true,(13601/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[243, 0, 334, 10, 379, 378, 21],⟨areaIndex (0,1,7),true,(17363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[244, 1, 335, 11, 271, 5, 362],⟨areaIndex (0,5,7),true,(6357/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[245, 2, 336, 12, 43, 20, 7],⟨areaIndex (1,5,7),true,(30673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[301, 324, 12, 52, 345, 330, 15],⟨areaIndex (3,8,9),true,(189437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 72, 338, 344, 271, 24],⟨areaIndex (3,4,7),false,(31901/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(31901/125000)⟩, ⟨areaIndex (3,8,9),true,(189437/1000000)⟩, ⟨areaIndex (1,5,7),true,(30673/125000)⟩,
   ⟨areaIndex (0,5,7),true,(6357/40000)⟩, ⟨areaIndex (0,1,7),true,(17363/125000)⟩, ⟨areaIndex (3,7,8),true,(13601/100000)⟩,
   ⟨areaIndex (3,6,8),true,(136447/1000000)⟩, ⟨areaIndex (1,7,8),true,(25331/200000)⟩, ⟨areaIndex (2,5,9),true,(336127/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(309503/1000000)⟩, ⟨areaIndex (1,5,8),true,(89167/500000)⟩, ⟨areaIndex (2,5,7),true,(122489/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[21, 321, 5, 330, 383, 381, 4],⟨areaIndex (0,1,8),true,(2817/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[302, 320, 2, 331, 351, 9],⟨areaIndex (2,5,8),true,(117677/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 323],⟨areaIndex (1,3,5),true,(145301/200000)⟩⟩, .regular ⟨.polynomial 49,[6, 366, 323],⟨areaIndex (0,5,9),true,(13797/40000)⟩⟩,
   .regular ⟨.polynomial 33,[334, 10, 327],⟨areaIndex (3,5,6),true,(322447/1000000)⟩⟩, .regular ⟨.polynomial 34,[335, 10, 326],⟨areaIndex (3,5,7),true,(32201/100000)⟩⟩,
   .regular ⟨.polynomial 35,[336, 7, 325],⟨areaIndex (3,5,9),true,(375437/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 371, 0, 387, 51, 374, 314],⟨areaIndex (0,3,6),true,(14943/125000)⟩⟩,
   .regular ⟨.polynomial 12,[30, 374, 344, 7, 5, 377, 317],⟨areaIndex (0,3,8),true,(7719/62500)⟩⟩, .regular ⟨.polynomial 44,[31, 330, 363, 339, 364, 335, 9],⟨areaIndex (1,5,8),true,(5573/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[323, 336, 376, 379, 14, 364, 12],⟨areaIndex (1,7,8),true,(126657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[324, 337, 377, 380, 3, 346, 6],⟨areaIndex (3,6,8),true,(136451/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(136451/1000000)⟩, ⟨areaIndex (1,7,8),true,(126657/1000000)⟩, ⟨areaIndex (1,5,8),true,(5573/31250)⟩,
   ⟨areaIndex (0,3,8),true,(7719/62500)⟩, ⟨areaIndex (0,3,6),true,(14943/125000)⟩, ⟨areaIndex (3,5,9),true,(375437/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(32201/100000)⟩, ⟨areaIndex (3,5,6),true,(322447/1000000)⟩, ⟨areaIndex (0,5,9),true,(13797/40000)⟩,
   ⟨areaIndex (1,3,5),true,(145301/200000)⟩, ⟨areaIndex (2,5,8),true,(117677/1000000)⟩, ⟨areaIndex (0,1,8),true,(2817/20000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[260, 17, 351, 27, 58, 9, 2],⟨areaIndex (1,5,7),true,(49077/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[316, 339, 11, 67, 360, 345, 6],⟨areaIndex (3,8,9),true,(189471/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 335],⟨areaIndex (1,3,5),true,(726507/1000000)⟩⟩, .regular ⟨.polynomial 33,[345, 3, 338],⟨areaIndex (3,5,6),true,(322451/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[346, 2, 335],⟨areaIndex (3,5,9),true,(375471/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 381, 0, 397, 61, 384, 324],⟨areaIndex (0,3,6),true,(29887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,6, true⟩,[331, 344, 384, 387, 0, 353, 2],⟨areaIndex (3,6,8),true,(34113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[322, 345, 17, 73, 366, 351, 2],⟨areaIndex (3,8,9),true,(94741/500000)⟩⟩,
   .regular ⟨.polynomial 33,[350, 1, 343],⟨areaIndex (3,5,6),true,(80613/250000)⟩⟩, .regular ⟨.polynomial 35,[351, 1, 340],⟨areaIndex (3,5,9),true,(187741/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(187741/500000)⟩, ⟨areaIndex (3,5,6),true,(80613/250000)⟩, ⟨areaIndex (3,8,9),true,(94741/500000)⟩,
   ⟨areaIndex (3,6,8),true,(34113/250000)⟩, ⟨areaIndex (0,3,6),true,(29887/250000)⟩, ⟨areaIndex (3,5,9),true,(375471/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(322451/1000000)⟩, ⟨areaIndex (1,3,5),true,(726507/1000000)⟩, ⟨areaIndex (3,8,9),true,(189471/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(49077/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(7719/62500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(13797/40000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(60373/200000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(49077/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(150559/500000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,6),true,(80613/250000)⟩,
   ⟨areaIndex (3,5,7),true,(32201/100000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(187741/500000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(150559/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(155059/500000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhStage0
