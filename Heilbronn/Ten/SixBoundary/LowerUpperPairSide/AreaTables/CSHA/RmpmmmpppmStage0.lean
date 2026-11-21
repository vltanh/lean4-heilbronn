module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1291/10000),(20209/31250)), ((53393/500000),(201211/500000)), ((14931/31250),(206781/250000)), ((606801/1000000),(907/1000)), ((242703/1000000),(763493/1000000)), ((606779/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((495777/1000000),(82711/100000)), ((208939/1000000),(308367/500000)), ((53393/500000),(139987/250000)), ((273109/1000000),(835329/1000000)), ((33237/40000),(1)), ((369087/1000000),(22591/31250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(143674294539/250000000000)⟩, ⟨areaIndex (3,4,9),false,(423083876161/1000000000000)⟩, ⟨areaIndex (2,7,9),false,(43269153681/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(847274971/976562500)⟩, ⟨areaIndex (2,5,7),false,(10062321427/15625000000)⟩, ⟨areaIndex (2,4,9),false,(21629895599/31250000000)⟩,
   ⟨areaIndex (2,3,9),false,(8778202247/31250000000)⟩, ⟨areaIndex (2,3,5),false,(29861417/31250000)⟩, ⟨areaIndex (1,5,9),false,(15162670013/15625000000)⟩,
   ⟨areaIndex (1,4,9),false,(843048802221/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(763493/1000000)⟩, ⟨areaIndex (1,3,9),false,(240235711191/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(495034451/500000000)⟩, ⟨areaIndex (1,3,4),false,(810739428483/1000000000000)⟩, ⟨areaIndex (1,2,9),false,(8136577879/15625000000)⟩,
   ⟨areaIndex (1,2,5),false,(360169/500000)⟩, ⟨areaIndex (1,2,4),false,(360169/500000)⟩, ⟨areaIndex (1,2,3),false,(326673283/500000000)⟩,
   ⟨areaIndex (0,5,9),false,(8709/10000)⟩, ⟨areaIndex (0,4,9),false,(812654435139/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(6649260537/10000000000)⟩,
   ⟨areaIndex (0,3,9),false,(537913/1000000)⟩, ⟨areaIndex (0,3,5),false,(8709/10000)⟩, ⟨areaIndex (0,3,4),false,(754960534197/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(1800855729/2500000000)⟩, ⟨areaIndex (0,2,4),false,(8189092379/10000000000)⟩,
   ⟨areaIndex (0,2,3),false,(26937446959/31250000000)⟩, ⟨areaIndex (0,1,9),false,(5291892301/7812500000)⟩, ⟨areaIndex (0,1,5),false,(1752346599/5000000000)⟩,
   ⟨areaIndex (0,1,4),false,(19872571339/31250000000)⟩, ⟨areaIndex (0,1,3),false,(46965204729/62500000000)⟩, ⟨areaIndex (0,1,2),false,(7278655321/15625000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(151695337323/250000000000)⟩, ⟨areaIndex (1,3,4),true,(270086603/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (143674294539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (423083876161/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (43269153681/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (847274971/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (10062321427/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (21629895599/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (8778202247/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (29861417/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (15162670013/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (843048802221/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (763493/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (240235711191/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495034451/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (810739428483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (8136577879/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (360169/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (360169/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (326673283/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (8709/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (812654435139/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (6649260537/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (537913/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (8709/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (754960534197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1800855729/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (8189092379/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (26937446959/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5291892301/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (1752346599/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19872571339/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (46965204729/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (7278655321/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151695337323/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (270086603/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 1 2 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 1 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 1 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 9 0 2 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 3 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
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

def terms30 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(0,3,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,5,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 8 1 2 3 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 5 0 1 7 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 3 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 7 0 1 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,2,3,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 2 3 4

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 7 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,4,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,7,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 5 1 3 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,5,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,3,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,3,5,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((-1),[(0,1,9),(1,3,9)]), ((-1156/625),[(0,1,9)]), ((1156/625),[(0,1,3)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 34],⟨areaIndex (7,8,9),false,(3347/12500)⟩⟩, .regular ⟨.polynomial 1,[29, 61, 50],⟨areaIndex (0,1,7),false,(491363/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 51, 38],⟨areaIndex (1,3,7),false,(36809/125000)⟩⟩, .regular ⟨.polynomial 2,[14, 57, 39],⟨areaIndex (1,7,9),false,(36809/125000)⟩⟩,
   .regular ⟨.polynomial 3,[77, 59, 75, 63, 35],⟨areaIndex (1,2,5),true,(877/8000)⟩⟩, .regular ⟨.polynomial 4,[51, 45, 50, 47, 12],⟨areaIndex (2,7,9),true,(11837/125000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 52, 60, 53, 23],⟨areaIndex (3,5,7),true,(92579/500000)⟩⟩, .regular ⟨.polynomial 6,[62, 44, 60, 46, 20],⟨areaIndex (3,5,9),true,(12701/125000)⟩⟩,
   .regular ⟨.polynomial 7,[79, 48, 69, 3, 16],⟨areaIndex (0,2,5),true,(98027/1000000)⟩⟩, .regular ⟨.polynomial 8,[53, 1, 49, 48, 16],⟨areaIndex (4,5,9),true,(9721/100000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 44, 51, 3, 14],⟨areaIndex (3,5,8),true,(126961/1000000)⟩⟩, .regular ⟨.polynomial 10,[52, 44, 51, 45, 15],⟨areaIndex (5,8,9),true,(28413/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(28413/250000)⟩, ⟨areaIndex (3,5,8),true,(126961/1000000)⟩, ⟨areaIndex (4,5,9),true,(9721/100000)⟩,
   ⟨areaIndex (0,2,5),true,(98027/1000000)⟩, ⟨areaIndex (3,5,9),true,(12701/125000)⟩, ⟨areaIndex (3,5,7),true,(92579/500000)⟩,
   ⟨areaIndex (2,7,9),true,(11837/125000)⟩, ⟨areaIndex (1,2,5),true,(877/8000)⟩, ⟨areaIndex (1,7,9),false,(36809/125000)⟩,
   ⟨areaIndex (1,3,7),false,(36809/125000)⟩, ⟨areaIndex (0,1,7),false,(491363/1000000)⟩, ⟨areaIndex (7,8,9),false,(3347/12500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[81, 49, 76, 65, 21],⟨areaIndex (0,3,9),true,(12311/100000)⟩⟩, .regular ⟨.polynomial 12,[74, 62, 73, 63, 41],⟨areaIndex (5,7,9),true,(13359/100000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 4, 64, 51, 23],⟨areaIndex (3,5,9),true,(13591/125000)⟩⟩, .regular ⟨.polynomial 14,[57, 84, 1, 88, 9, 86, 18],⟨areaIndex (0,1,7),true,(114189/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 76, 1, 0, 69, 79, 24],⟨areaIndex (0,3,7),true,(151159/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 87, 67, 84, 70, 79, 29],⟨areaIndex (0,8,9),true,(101609/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 67, 60, 87, 81, 75, 26],⟨areaIndex (0,2,7),true,(116347/1000000)⟩⟩, .regular ⟨.polynomial 18,[82, 64, 79, 66, 80, 65, 46],⟨areaIndex (5,7,9),true,(33769/250000)⟩⟩,
   .regular ⟨.polynomial 19,[79, 55, 67, 72, 15, 58, 32],⟨areaIndex (2,4,8),true,(50847/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 81, 70],⟨areaIndex (0,1,9),true,(300189/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 5, 68],⟨areaIndex (0,2,3),true,(180253/500000)⟩⟩, .regular ⟨.polynomial 22,[90, 85, 12],⟨areaIndex (0,3,5),true,(312961/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(312961/1000000)⟩, ⟨areaIndex (0,2,3),true,(180253/500000)⟩, ⟨areaIndex (0,1,9),true,(300189/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(50847/500000)⟩, ⟨areaIndex (5,7,9),true,(33769/250000)⟩, ⟨areaIndex (0,2,7),true,(116347/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(101609/1000000)⟩, ⟨areaIndex (0,3,7),true,(151159/1000000)⟩, ⟨areaIndex (0,1,7),true,(114189/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(13591/125000)⟩, ⟨areaIndex (5,7,9),true,(13359/100000)⟩, ⟨areaIndex (0,3,9),true,(12311/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[86, 6, 12],⟨areaIndex (0,5,9),true,(308261/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 66, 60],⟨areaIndex (2,4,5),true,(143847/500000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 20, 6],⟨areaIndex (2,5,7),false,(318919/500000)⟩⟩, .support 26 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [90, 0] ⟨areaIndex (0,2,5),true,(26261/250000)⟩,
   .regular ⟨.polynomial 27,[87],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 28,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[78],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[61, 83, 96, 101, 8, 90, 79],⟨areaIndex (2,3,8),true,(290919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[62, 84, 97, 102, 19, 85, 69],⟨areaIndex (3,8,9),true,(31151/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[61, 82, 93, 17, 106, 57],⟨areaIndex (0,2,7),false,(490663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, false⟩,[62, 83, 94, 18, 64, 53],⟨areaIndex (0,4,7),false,(135363/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[63, 84, 95, 19, 64, 53],⟨areaIndex (0,5,7),false,(5439/8000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(5439/8000)⟩, ⟨areaIndex (0,4,7),false,(135363/200000)⟩, ⟨areaIndex (0,2,7),false,(490663/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(31151/250000)⟩, ⟨areaIndex (2,3,8),true,(290919/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(26261/250000)⟩,
   ⟨areaIndex (2,5,7),false,(318919/500000)⟩, ⟨areaIndex (2,4,5),true,(143847/500000)⟩, ⟨areaIndex (0,5,9),true,(308261/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,2, true⟩,[64, 85, 96, 20, 68, 50],⟨areaIndex (1,2,7),false,(441707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[65, 86, 97, 21, 108, 45],⟨areaIndex (1,5,7),false,(691173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[66, 87, 98, 22, 10, 9, 41],⟨areaIndex (2,5,7),false,(576641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[67, 88, 99, 23, 14, 89],⟨areaIndex (5,7,9),true,(137607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[64, 34, 100, 21, 108, 88, 77],⟨areaIndex (3,4,7),true,(17913/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[65, 35, 101, 22, 17, 88, 26],⟨areaIndex (3,5,7),true,(8601/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[66, 36, 102, 23, 109, 10, 9],⟨areaIndex (3,7,8),true,(6241/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[65, 32, 105, 110, 103, 79, 3],⟨areaIndex (7,8,9),true,(97763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[55, 80, 93, 98, 114, 111, 26],⟨areaIndex (0,7,8),true,(47333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[55, 80, 96, 97, 103, 88, 87],⟨areaIndex (2,7,8),true,(14457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 4, 88, 92, 105, 17],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[17, 5, 89, 93, 92, 87],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (2,7,8),true,(14457/125000)⟩,
   ⟨areaIndex (0,7,8),true,(47333/500000)⟩, ⟨areaIndex (7,8,9),true,(97763/1000000)⟩, ⟨areaIndex (3,7,8),true,(6241/50000)⟩,
   ⟨areaIndex (3,5,7),true,(8601/40000)⟩, ⟨areaIndex (3,4,7),true,(17913/125000)⟩, ⟨areaIndex (5,7,9),true,(137607/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(576641/1000000)⟩, ⟨areaIndex (1,5,7),false,(691173/1000000)⟩, ⟨areaIndex (1,2,7),false,(441707/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 83, 89, 27, 121, 120, 119],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 83, 3, 90, 97, 88, 8],⟨areaIndex (3,4,8),true,(13111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 84, 4, 91, 97, 8],⟨areaIndex (3,5,8),true,(73303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 85, 5, 92, 91, 11],⟨areaIndex (5,8,9),true,(3353/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[55, 12, 4, 94, 125, 123, 30],⟨areaIndex (0,1,7),true,(79813/500000)⟩⟩, .support 30 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [106, 81] ⟨areaIndex (0,3,9),true,(22103/125000)⟩,
   .regular ⟨.polynomial 31,[88, 10],⟨areaIndex (1,5,9),true,(697613/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 89],⟨areaIndex (2,3,5),true,(72467/100000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 90],⟨areaIndex (3,7,8),false,(6143/20000)⟩⟩, .regular ⟨.polynomial 0,[91, 13],⟨areaIndex (2,5,9),true,(697613/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 123, 110],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 119, 108],⟨areaIndex (0,1,9),true,(172813/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(172813/500000)⟩, ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (2,5,9),true,(697613/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(72467/100000)⟩, ⟨areaIndex (1,5,9),true,(697613/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(22103/125000)⟩, ⟨areaIndex (0,1,7),true,(79813/500000)⟩, ⟨areaIndex (5,8,9),true,(3353/25000)⟩,
   ⟨areaIndex (3,5,8),true,(73303/500000)⟩, ⟨areaIndex (3,4,8),true,(13111/100000)⟩, ⟨areaIndex (0,1,8),true,(116991/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[127, 125, 10],⟨areaIndex (0,3,4),true,(31711/100000)⟩⟩, .regular ⟨.polynomial 35,[128, 123, 10],⟨areaIndex (0,3,5),true,(166303/500000)⟩⟩,
   .regular ⟨.polynomial 36,[124, 17, 96],⟨areaIndex (0,5,7),true,(140333/500000)⟩⟩, .regular ⟨.polynomial 37,[125, 45, 11],⟨areaIndex (0,5,9),true,(328729/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 118, 110],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩, .regular ⟨.polynomial 39,[111, 108, 24],⟨areaIndex (2,3,4),true,(41163/125000)⟩⟩,
   .regular ⟨.polynomial 40,[112, 20, 23],⟨areaIndex (2,3,8),true,(83369/250000)⟩⟩, .regular ⟨.polynomial 41,[108, 21, 101],⟨areaIndex (2,5,7),true,(37707/125000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 0, 39, 114, 38],⟨areaIndex (1,2,7),true,(64263/500000)⟩⟩, .regular ⟨.polynomial 4,[115, 11, 114, 1, 39],⟨areaIndex (2,7,9),true,(5123/50000)⟩⟩,
   .regular ⟨.polynomial 43,[141, 14, 8, 41, 82],⟨areaIndex (0,2,5),true,(80899/500000)⟩⟩, .regular ⟨.polynomial 44,[42, 19, 16, 112, 74],⟨areaIndex (1,5,8),true,(117907/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(117907/1000000)⟩, ⟨areaIndex (0,2,5),true,(80899/500000)⟩, ⟨areaIndex (2,7,9),true,(5123/50000)⟩,
   ⟨areaIndex (1,2,7),true,(64263/500000)⟩, ⟨areaIndex (2,5,7),true,(37707/125000)⟩, ⟨areaIndex (2,3,8),true,(83369/250000)⟩,
   ⟨areaIndex (2,3,4),true,(41163/125000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩, ⟨areaIndex (0,5,9),true,(328729/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(140333/500000)⟩, ⟨areaIndex (0,3,5),true,(166303/500000)⟩, ⟨areaIndex (0,3,4),true,(31711/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[46, 57, 14, 111, 42],⟨areaIndex (4,5,9),true,(53009/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 107, 114, 31, 34],⟨areaIndex (3,5,8),true,(2368/15625)⟩⟩,
   .regular ⟨.polynomial 13,[127, 1, 19, 111, 83],⟨areaIndex (3,5,9),true,(56021/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 137, 19, 26, 46, 142, 87],⟨areaIndex (0,2,8),true,(140057/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 121, 136, 20, 12, 122, 103],⟨areaIndex (5,7,9),true,(14393/100000)⟩⟩, .regular ⟨.polynomial 46,[126, 6, 137, 48, 17, 9, 80],⟨areaIndex (0,1,7),true,(167419/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[145, 20, 45, 7, 24, 119, 48],⟨areaIndex (0,8,9),true,(6993/62500)⟩⟩, .regular ⟨.polynomial 48,[150, 9, 15, 10, 19, 11, 87],⟨areaIndex (0,2,7),true,(160797/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 115, 24, 132, 51, 30, 92],⟨areaIndex (2,4,8),true,(133237/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 141, 130],⟨areaIndex (0,1,9),true,(353419/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[149, 144, 8],⟨areaIndex (0,3,5),true,(21097/62500)⟩⟩, .regular ⟨.polynomial 49,[14, 137, 129],⟨areaIndex (1,2,3),true,(157263/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(157263/500000)⟩, ⟨areaIndex (0,3,5),true,(21097/62500)⟩, ⟨areaIndex (0,1,9),true,(353419/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(133237/1000000)⟩, ⟨areaIndex (0,2,7),true,(160797/1000000)⟩, ⟨areaIndex (0,8,9),true,(6993/62500)⟩,
   ⟨areaIndex (0,1,7),true,(167419/1000000)⟩, ⟨areaIndex (5,7,9),true,(14393/100000)⟩, ⟨areaIndex (0,2,8),true,(140057/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(56021/500000)⟩, ⟨areaIndex (3,5,8),true,(2368/15625)⟩, ⟨areaIndex (4,5,9),true,(53009/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[3, 125, 119],⟨areaIndex (2,4,5),true,(319237/1000000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(157263/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20],⟨areaIndex (2,4,5),false,(83837/125000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(680763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[118, 140, 153, 39, 34, 141, 125],⟨areaIndex (3,8,9),true,(6623/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[117, 138, 149, 11, 18, 3, 92],⟨areaIndex (2,5,7),false,(563971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[114, 20, 150, 10, 29, 24, 127],⟨areaIndex (3,4,7),true,(157753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[115, 21, 151, 11, 8, 35, 16],⟨areaIndex (3,5,7),true,(227431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[116, 22, 152, 12, 159, 25, 3],⟨areaIndex (3,7,8),true,(134367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[115, 19, 155, 160, 153, 129, 16],⟨areaIndex (7,8,9),true,(49219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[111, 140, 148, 25, 45, 18, 161],⟨areaIndex (0,7,8),true,(103113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[105, 130, 23, 147, 11, 29, 39],⟨areaIndex (2,3,8),true,(366767/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(366767/1000000)⟩, ⟨areaIndex (0,7,8),true,(103113/1000000)⟩, ⟨areaIndex (7,8,9),true,(49219/500000)⟩,
   ⟨areaIndex (3,7,8),true,(134367/1000000)⟩, ⟨areaIndex (3,5,7),true,(227431/1000000)⟩, ⟨areaIndex (3,4,7),true,(157753/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(563971/1000000)⟩, ⟨areaIndex (3,8,9),true,(6623/50000)⟩, ⟨areaIndex (2,3,4),false,(680763/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(83837/125000)⟩, ⟨areaIndex (1,2,5),true,(157263/500000)⟩, ⟨areaIndex (2,4,5),true,(319237/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[106, 131, 24, 148, 27, 139, 28],⟨areaIndex (2,7,8),true,(122743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[67, 5, 29, 143, 13, 11],⟨areaIndex (1,2,7),true,(136857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 133, 139, 17, 171, 39, 169],⟨areaIndex (0,1,8),true,(122117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 133, 2, 140, 33, 138, 8],⟨areaIndex (3,4,8),true,(35661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 134, 3, 141, 42, 23],⟨areaIndex (5,8,9),true,(34693/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[104, 24, 31, 33, 174, 172, 19],⟨areaIndex (0,1,7),true,(22943/125000)⟩⟩,
   .regular ⟨.polynomial 31,[136, 8],⟨areaIndex (1,5,9),true,(43643/62500)⟩⟩, .regular ⟨.polynomial 32,[10, 137],⟨areaIndex (2,3,5),true,(734217/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[138, 10],⟨areaIndex (2,5,9),true,(43643/62500)⟩⟩, .regular ⟨.polynomial 33,[6, 170, 157],⟨areaIndex (0,1,4),true,(308117/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 166, 155],⟨areaIndex (0,1,9),true,(46193/125000)⟩⟩, .regular ⟨.polynomial 34,[174, 172, 7],⟨areaIndex (0,3,4),true,(82161/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(82161/250000)⟩, ⟨areaIndex (0,1,9),true,(46193/125000)⟩, ⟨areaIndex (0,1,4),true,(308117/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(43643/62500)⟩, ⟨areaIndex (2,3,5),true,(734217/1000000)⟩, ⟨areaIndex (1,5,9),true,(43643/62500)⟩,
   ⟨areaIndex (0,1,7),true,(22943/125000)⟩, ⟨areaIndex (5,8,9),true,(34693/250000)⟩, ⟨areaIndex (3,4,8),true,(35661/250000)⟩,
   ⟨areaIndex (0,1,8),true,(122117/1000000)⟩, ⟨areaIndex (1,2,7),true,(136857/1000000)⟩, ⟨areaIndex (2,7,8),true,(122743/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[170, 13, 142],⟨areaIndex (0,5,7),true,(289113/1000000)⟩⟩, .regular ⟨.polynomial 37,[171, 30, 8],⟨areaIndex (0,5,9),true,(17183/50000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 164, 156],⟨areaIndex (1,2,3),true,(322857/1000000)⟩⟩, .regular ⟨.polynomial 39,[157, 154, 20],⟨areaIndex (2,3,4),true,(343753/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[153, 15, 146],⟨areaIndex (2,5,7),true,(308743/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 0, 27, 159, 83],⟨areaIndex (1,2,7),true,(2843/20000)⟩⟩,
   .regular ⟨.polynomial 4,[160, 9, 159, 1, 84],⟨areaIndex (2,7,9),true,(12907/125000)⟩⟩, .regular ⟨.polynomial 50,[11, 152, 160, 154, 27],⟨areaIndex (3,5,9),true,(113007/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[187, 11, 6, 30, 124],⟨areaIndex (0,2,5),true,(89153/500000)⟩⟩, .regular ⟨.polynomial 44,[31, 16, 14, 158, 120],⟨areaIndex (1,5,8),true,(125157/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 2, 13, 157, 88],⟨areaIndex (4,5,9),true,(55687/500000)⟩⟩, .regular ⟨.polynomial 9,[15, 153, 160, 27, 29],⟨areaIndex (3,5,8),true,(158577/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(158577/1000000)⟩, ⟨areaIndex (4,5,9),true,(55687/500000)⟩, ⟨areaIndex (1,5,8),true,(125157/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(89153/500000)⟩, ⟨areaIndex (3,5,9),true,(113007/1000000)⟩, ⟨areaIndex (2,7,9),true,(12907/125000)⟩,
   ⟨areaIndex (1,2,7),true,(2843/20000)⟩, ⟨areaIndex (2,5,7),true,(308743/1000000)⟩, ⟨areaIndex (2,3,4),true,(343753/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(322857/1000000)⟩, ⟨areaIndex (0,5,9),true,(17183/50000)⟩, ⟨areaIndex (0,5,7),true,(289113/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[173, 1, 17, 157, 129],⟨areaIndex (3,5,9),true,(113889/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 183, 17, 22, 35, 188, 133],⟨areaIndex (0,2,8),true,(15043/100000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 167, 182, 18, 12, 168, 149],⟨areaIndex (5,7,9),true,(73741/500000)⟩⟩, .regular ⟨.polynomial 46,[172, 6, 183, 37, 16, 10, 126],⟨areaIndex (0,1,7),true,(184331/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[191, 19, 35, 7, 70, 165, 94],⟨areaIndex (0,8,9),true,(11577/100000)⟩⟩, .regular ⟨.polynomial 48,[196, 10, 15, 11, 18, 12, 133],⟨areaIndex (0,2,7),true,(177809/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 161, 22, 178, 40, 26, 138],⟨areaIndex (2,4,8),true,(144609/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 187, 176],⟨areaIndex (0,1,9),true,(370331/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 193, 1],⟨areaIndex (0,2,4),true,(388039/1000000)⟩⟩, .regular ⟨.polynomial 22,[196, 191, 9],⟨areaIndex (0,3,5),true,(344577/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 184, 176],⟨areaIndex (1,2,3),true,(6563/20000)⟩⟩, .regular ⟨.polynomial 24,[4, 172, 166],⟨areaIndex (2,4,5),true,(330609/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(330609/1000000)⟩, ⟨areaIndex (1,2,3),true,(6563/20000)⟩, ⟨areaIndex (0,3,5),true,(344577/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(388039/1000000)⟩, ⟨areaIndex (0,1,9),true,(370331/1000000)⟩, ⟨areaIndex (2,4,8),true,(144609/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(177809/1000000)⟩, ⟨areaIndex (0,8,9),true,(11577/100000)⟩, ⟨areaIndex (0,1,7),true,(184331/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(73741/500000)⟩, ⟨areaIndex (0,2,8),true,(15043/100000)⟩, ⟨areaIndex (3,5,9),true,(113889/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(6563/20000)⟩⟩, .regular ⟨.polynomial 29,[21],⟨areaIndex (2,4,5),false,(656247/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(669391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[163, 184, 195, 11, 18, 2, 138],⟨areaIndex (2,5,7),false,(279917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[160, 21, 196, 10, 28, 24, 173],⟨areaIndex (3,4,7),true,(80831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[161, 22, 197, 11, 7, 33, 16],⟨areaIndex (3,5,7),true,(231339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[162, 23, 198, 12, 205, 42, 49],⟨areaIndex (3,7,8),true,(34949/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[161, 19, 201, 206, 199, 175, 16],⟨areaIndex (7,8,9),true,(98817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[157, 186, 194, 26, 41, 18, 207],⟨areaIndex (0,7,8),true,(105319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[151, 176, 23, 193, 10, 29, 37],⟨areaIndex (2,3,8),true,(38017/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[152, 177, 24, 194, 28, 185, 29],⟨areaIndex (2,7,8),true,(62633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[113, 5, 30, 189, 12, 10],⟨areaIndex (1,2,7),true,(145349/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(145349/1000000)⟩, ⟨areaIndex (2,7,8),true,(62633/500000)⟩, ⟨areaIndex (2,3,8),true,(38017/100000)⟩,
   ⟨areaIndex (0,7,8),true,(105319/1000000)⟩, ⟨areaIndex (7,8,9),true,(98817/1000000)⟩, ⟨areaIndex (3,7,8),true,(34949/250000)⟩,
   ⟨areaIndex (3,5,7),true,(231339/1000000)⟩, ⟨areaIndex (3,4,7),true,(80831/500000)⟩, ⟨areaIndex (2,5,7),false,(279917/500000)⟩,
   ⟨areaIndex (2,3,4),false,(669391/1000000)⟩, ⟨areaIndex (2,4,5),false,(656247/1000000)⟩, ⟨areaIndex (1,2,5),true,(6563/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 179, 185, 17, 217, 38, 215],⟨areaIndex (0,1,8),true,(24697/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 179, 2, 186, 33, 184, 8],⟨areaIndex (3,4,8),true,(146061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 180, 3, 187, 41, 23],⟨areaIndex (5,8,9),true,(140499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[150, 24, 32, 34, 220, 218, 19],⟨areaIndex (0,1,7),true,(191689/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[182, 8],⟨areaIndex (1,5,9),true,(698667/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 183],⟨areaIndex (2,3,5),true,(369823/500000)⟩⟩,
   .regular ⟨.polynomial 0,[184, 10],⟨areaIndex (2,5,9),true,(698667/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 216, 203],⟨areaIndex (0,1,4),true,(61897/200000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 212, 201],⟨areaIndex (0,1,9),true,(377689/1000000)⟩⟩, .regular ⟨.polynomial 34,[220, 218, 7],⟨areaIndex (0,3,4),true,(332061/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[216, 13, 188],⟨areaIndex (0,5,7),true,(291319/1000000)⟩⟩, .regular ⟨.polynomial 37,[217, 30, 8],⟨areaIndex (0,5,9),true,(349269/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(349269/1000000)⟩, ⟨areaIndex (0,5,7),true,(291319/1000000)⟩, ⟨areaIndex (0,3,4),true,(332061/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(377689/1000000)⟩, ⟨areaIndex (0,1,4),true,(61897/200000)⟩, ⟨areaIndex (2,5,9),true,(698667/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(369823/500000)⟩, ⟨areaIndex (1,5,9),true,(698667/1000000)⟩, ⟨areaIndex (0,1,7),true,(191689/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(140499/1000000)⟩, ⟨areaIndex (3,4,8),true,(146061/1000000)⟩, ⟨areaIndex (0,1,8),true,(24697/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[12, 210, 202],⟨areaIndex (1,2,3),true,(331349/1000000)⟩⟩, .regular ⟨.polynomial 39,[203, 200, 20],⟨areaIndex (2,3,4),true,(173831/500000)⟩⟩,
   .regular ⟨.polynomial 41,[199, 15, 192],⟨areaIndex (2,5,7),true,(155633/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 0, 26, 205, 129],⟨areaIndex (1,2,7),true,(921/6250)⟩⟩,
   .regular ⟨.polynomial 4,[206, 9, 205, 1, 130],⟨areaIndex (2,7,9),true,(51777/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 198, 206, 200, 26],⟨areaIndex (3,5,9),true,(115681/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[233, 11, 6, 29, 170],⟨areaIndex (0,2,5),true,(23133/125000)⟩⟩, .regular ⟨.polynomial 44,[30, 16, 14, 204, 166],⟨areaIndex (1,5,8),true,(12803/100000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 198, 205, 26, 28],⟨areaIndex (3,5,8),true,(1613/10000)⟩⟩, .regular ⟨.polynomial 45,[8, 227, 15, 20, 32, 232, 177],⟨areaIndex (0,2,8),true,(154199/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 211, 226, 16, 10, 212, 193],⟨areaIndex (5,7,9),true,(148911/1000000)⟩⟩, .regular ⟨.polynomial 47,[234, 16, 78, 4, 113, 208, 137],⟨areaIndex (0,8,9),true,(29199/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(29199/250000)⟩, ⟨areaIndex (5,7,9),true,(148911/1000000)⟩, ⟨areaIndex (0,2,8),true,(154199/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1613/10000)⟩, ⟨areaIndex (1,5,8),true,(12803/100000)⟩, ⟨areaIndex (0,2,5),true,(23133/125000)⟩,
   ⟨areaIndex (3,5,9),true,(115681/1000000)⟩, ⟨areaIndex (2,7,9),true,(51777/500000)⟩, ⟨areaIndex (1,2,7),true,(921/6250)⟩,
   ⟨areaIndex (2,5,7),true,(155633/500000)⟩, ⟨areaIndex (2,3,4),true,(173831/500000)⟩, ⟨areaIndex (1,2,3),true,(331349/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[239, 7, 12, 8, 15, 9, 176],⟨areaIndex (0,2,7),true,(46027/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 204, 19, 221, 36, 23, 181],⟨areaIndex (2,4,8),true,(37253/250000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 230, 16, 9, 41, 206, 197],⟨areaIndex (4,7,9),true,(23853/200000)⟩⟩, .regular ⟨.polynomial 51,[5, 236, 1],⟨areaIndex (0,2,4),true,(396211/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[239, 234, 7],⟨areaIndex (0,3,5),true,(3473/10000)⟩⟩, .regular ⟨.polynomial 49,[13, 227, 219],⟨areaIndex (1,2,3),true,(4167/12500)⟩⟩,
   .regular ⟨.polynomial 53,[226, 10, 209],⟨areaIndex (1,4,5),true,(31403/100000)⟩⟩, .regular ⟨.polynomial 24,[5, 216, 210],⟨areaIndex (2,4,5),true,(83753/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(4167/12500)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (2,4,5),false,(326169/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(166247/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[207, 228, 239, 31, 16, 2, 182],⟨areaIndex (2,5,7),false,(558191/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(558191/1000000)⟩, ⟨areaIndex (2,3,4),false,(166247/250000)⟩, ⟨areaIndex (2,4,5),false,(326169/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4167/12500)⟩, ⟨areaIndex (2,4,5),true,(83753/250000)⟩, ⟨areaIndex (1,4,5),true,(31403/100000)⟩,
   ⟨areaIndex (1,2,3),true,(4167/12500)⟩, ⟨areaIndex (0,3,5),true,(3473/10000)⟩, ⟨areaIndex (0,2,4),true,(396211/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23853/200000)⟩, ⟨areaIndex (2,4,8),true,(37253/250000)⟩, ⟨areaIndex (0,2,7),true,(46027/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[204, 19, 240, 11, 26, 22, 217],⟨areaIndex (3,4,7),true,(162797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[205, 20, 241, 12, 8, 31, 19],⟨areaIndex (3,5,7),true,(3654/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[206, 21, 242, 13, 249, 40, 93],⟨areaIndex (3,7,8),true,(2839/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[205, 18, 245, 250, 243, 219, 16],⟨areaIndex (7,8,9),true,(9897/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[201, 230, 238, 24, 39, 18, 251],⟨areaIndex (0,7,8),true,(2121/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[195, 220, 21, 237, 11, 27, 35],⟨areaIndex (2,3,8),true,(385247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[196, 221, 22, 238, 26, 229, 27],⟨areaIndex (2,7,8),true,(1972/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[157, 5, 28, 233, 13, 10],⟨areaIndex (1,2,7),true,(18573/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 223, 229, 18, 261, 36, 259],⟨areaIndex (0,1,8),true,(61931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[194, 18, 28, 232, 12, 14, 40],⟨areaIndex (1,5,7),true,(369041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 224, 3, 231, 32, 229, 9],⟨areaIndex (3,4,8),true,(147057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 225, 4, 232, 40, 24],⟨areaIndex (5,8,9),true,(70607/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(70607/500000)⟩, ⟨areaIndex (3,4,8),true,(147057/1000000)⟩, ⟨areaIndex (1,5,7),true,(369041/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(61931/500000)⟩, ⟨areaIndex (1,2,7),true,(18573/125000)⟩, ⟨areaIndex (2,7,8),true,(1972/15625)⟩,
   ⟨areaIndex (2,3,8),true,(385247/1000000)⟩, ⟨areaIndex (0,7,8),true,(2121/20000)⟩, ⟨areaIndex (7,8,9),true,(9897/100000)⟩,
   ⟨areaIndex (3,7,8),true,(2839/20000)⟩, ⟨areaIndex (3,5,7),true,(3654/15625)⟩, ⟨areaIndex (3,4,7),true,(162797/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[195, 25, 31, 33, 265, 263, 39],⟨areaIndex (0,1,7),true,(39027/200000)⟩⟩, .regular ⟨.polynomial 31,[227, 9],⟨areaIndex (1,5,9),true,(34941/50000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 228],⟨areaIndex (2,3,5),true,(3709/5000)⟩⟩, .regular ⟨.polynomial 0,[229, 11],⟨areaIndex (2,5,9),true,(34941/50000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 261, 248],⟨areaIndex (0,1,4),true,(154931/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 257, 246],⟨areaIndex (0,1,9),true,(76227/200000)⟩⟩,
   .regular ⟨.polynomial 34,[265, 263, 7],⟨areaIndex (0,3,4),true,(333057/1000000)⟩⟩, .regular ⟨.polynomial 36,[261, 14, 233],⟨areaIndex (0,5,7),true,(5841/20000)⟩⟩,
   .regular ⟨.polynomial 37,[262, 32, 8],⟨areaIndex (0,5,9),true,(35101/100000)⟩⟩, .regular ⟨.polynomial 38,[13, 255, 247],⟨areaIndex (1,2,3),true,(41823/125000)⟩⟩,
   .regular ⟨.polynomial 39,[248, 245, 21],⟨areaIndex (2,3,4),true,(348797/1000000)⟩⟩, .regular ⟨.polynomial 41,[244, 16, 237],⟨areaIndex (2,5,7),true,(19513/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(19513/62500)⟩, ⟨areaIndex (2,3,4),true,(348797/1000000)⟩, ⟨areaIndex (1,2,3),true,(41823/125000)⟩,
   ⟨areaIndex (0,5,9),true,(35101/100000)⟩, ⟨areaIndex (0,5,7),true,(5841/20000)⟩, ⟨areaIndex (0,3,4),true,(333057/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(76227/200000)⟩, ⟨areaIndex (0,1,4),true,(154931/500000)⟩, ⟨areaIndex (2,5,9),true,(34941/50000)⟩,
   ⟨areaIndex (2,3,5),true,(3709/5000)⟩, ⟨areaIndex (1,5,9),true,(34941/50000)⟩, ⟨areaIndex (0,1,7),true,(39027/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[2, 0, 27, 250, 174],⟨areaIndex (1,2,7),true,(18669/125000)⟩⟩, .regular ⟨.polynomial 4,[251, 9, 250, 1, 175],⟨areaIndex (2,7,9),true,(51833/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 243, 251, 245, 27],⟨areaIndex (3,5,9),true,(29187/250000)⟩⟩, .regular ⟨.polynomial 7,[278, 11, 6, 30, 215],⟨areaIndex (0,2,5),true,(5861/31250)⟩⟩,
   .regular ⟨.polynomial 44,[31, 16, 14, 249, 211],⟨areaIndex (1,5,8),true,(25833/200000)⟩⟩, .regular ⟨.polynomial 8,[33, 2, 13, 248, 179],⟨areaIndex (4,5,9),true,(14347/125000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 244, 251, 28, 30],⟨areaIndex (3,5,8),true,(162553/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 273, 16, 22, 34, 278, 223],⟨areaIndex (0,2,8),true,(19443/125000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 22, 251, 7, 36, 266, 182],⟨areaIndex (1,4,7),true,(191583/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 258, 273, 18, 12, 259, 240],⟨areaIndex (5,7,9),true,(14941/100000)⟩⟩,
   .regular ⟨.polynomial 47,[281, 18, 125, 6, 160, 255, 184],⟨areaIndex (0,8,9),true,(4687/40000)⟩⟩, .regular ⟨.polynomial 48,[286, 9, 14, 10, 17, 11, 223],⟨areaIndex (0,2,7),true,(186579/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(186579/1000000)⟩, ⟨areaIndex (0,8,9),true,(4687/40000)⟩, ⟨areaIndex (5,7,9),true,(14941/100000)⟩,
   ⟨areaIndex (1,4,7),true,(191583/1000000)⟩, ⟨areaIndex (0,2,8),true,(19443/125000)⟩, ⟨areaIndex (3,5,8),true,(162553/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(14347/125000)⟩, ⟨areaIndex (1,5,8),true,(25833/200000)⟩, ⟨areaIndex (0,2,5),true,(5861/31250)⟩,
   ⟨areaIndex (3,5,9),true,(29187/250000)⟩, ⟨areaIndex (2,7,9),true,(51833/500000)⟩, ⟨areaIndex (1,2,7),true,(18669/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[14, 251, 21, 268, 39, 25, 228],⟨areaIndex (2,4,8),true,(75311/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 277, 18, 11, 45, 253, 244],⟨areaIndex (4,7,9),true,(7527/62500)⟩⟩,
   .regular ⟨.polynomial 22,[285, 280, 7],⟨areaIndex (0,3,5),true,(348553/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 273, 265],⟨areaIndex (1,2,3),true,(41919/125000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 269, 2],⟨areaIndex (1,4,9),true,(81003/200000)⟩⟩, .regular ⟨.polynomial 24,[4, 262, 256],⟨areaIndex (2,4,5),true,(168311/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(41919/125000)⟩⟩, .regular ⟨.polynomial 29,[20],⟨areaIndex (2,4,5),false,(651203/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(331689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[253, 274, 285, 32, 17, 2, 228],⟨areaIndex (2,5,7),false,(69697/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[250, 20, 286, 10, 27, 23, 263],⟨areaIndex (3,4,7),true,(2549/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[251, 21, 287, 11, 8, 32, 20],⟨areaIndex (3,5,7),true,(117567/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(117567/500000)⟩, ⟨areaIndex (3,4,7),true,(2549/15625)⟩, ⟨areaIndex (2,5,7),false,(69697/125000)⟩,
   ⟨areaIndex (2,3,4),false,(331689/500000)⟩, ⟨areaIndex (2,4,5),false,(651203/1000000)⟩, ⟨areaIndex (1,2,5),true,(41919/125000)⟩,
   ⟨areaIndex (2,4,5),true,(168311/500000)⟩, ⟨areaIndex (1,4,9),true,(81003/200000)⟩, ⟨areaIndex (1,2,3),true,(41919/125000)⟩,
   ⟨areaIndex (0,3,5),true,(348553/1000000)⟩, ⟨areaIndex (4,7,9),true,(7527/62500)⟩, ⟨areaIndex (2,4,8),true,(75311/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[252, 22, 288, 12, 295, 42, 139],⟨areaIndex (3,7,8),true,(142771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[251, 18, 291, 296, 36, 283, 39],⟨areaIndex (1,7,8),true,(7077/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[252, 19, 292, 297, 290, 266, 16],⟨areaIndex (7,8,9),true,(99023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[248, 277, 285, 26, 42, 19, 298],⟨areaIndex (0,7,8),true,(21259/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[242, 267, 23, 284, 12, 29, 37],⟨areaIndex (2,3,8),true,(77427/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[243, 268, 24, 285, 28, 276, 29],⟨areaIndex (2,7,8),true,(25313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[196, 268, 4, 25, 13, 24, 16],⟨areaIndex (4,8,9),true,(30977/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[205, 7, 31, 281, 15, 12],⟨areaIndex (1,2,7),true,(7491/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 271, 277, 19, 309, 39, 307],⟨areaIndex (0,1,8),true,(12397/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 271, 3, 278, 34, 276, 10],⟨areaIndex (3,4,8),true,(147363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 272, 4, 279, 42, 24],⟨areaIndex (5,8,9),true,(141479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[242, 25, 33, 35, 312, 310, 41],⟨areaIndex (0,1,7),true,(49171/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(49171/250000)⟩, ⟨areaIndex (5,8,9),true,(141479/1000000)⟩, ⟨areaIndex (3,4,8),true,(147363/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12397/100000)⟩, ⟨areaIndex (1,2,7),true,(7491/50000)⟩, ⟨areaIndex (4,8,9),true,(30977/200000)⟩,
   ⟨areaIndex (2,7,8),true,(25313/200000)⟩, ⟨areaIndex (2,3,8),true,(77427/200000)⟩, ⟨areaIndex (0,7,8),true,(21259/200000)⟩,
   ⟨areaIndex (7,8,9),true,(99023/1000000)⟩, ⟨areaIndex (1,7,8),true,(7077/50000)⟩, ⟨areaIndex (3,7,8),true,(142771/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[274, 9],⟨areaIndex (1,5,9),true,(698873/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 275],⟨areaIndex (2,3,5),true,(742621/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[276, 11],⟨areaIndex (2,5,9),true,(698873/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 303, 292],⟨areaIndex (0,1,9),true,(95671/250000)⟩⟩,
   .regular ⟨.polynomial 34,[311, 309, 6],⟨areaIndex (0,3,4),true,(333363/1000000)⟩⟩, .regular ⟨.polynomial 36,[307, 13, 279],⟨areaIndex (0,5,7),true,(58459/200000)⟩⟩,
   .regular ⟨.polynomial 37,[308, 31, 7],⟨areaIndex (0,5,9),true,(175827/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 301, 293],⟨areaIndex (1,2,3),true,(16791/50000)⟩⟩,
   .regular ⟨.polynomial 39,[294, 291, 21],⟨areaIndex (2,3,4),true,(21821/62500)⟩⟩, .regular ⟨.polynomial 41,[290, 15, 283],⟨areaIndex (2,5,7),true,(62513/200000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 0, 27, 296, 220],⟨areaIndex (1,2,7),true,(150113/1000000)⟩⟩, .regular ⟨.polynomial 4,[297, 8, 296, 1, 221],⟨areaIndex (2,7,9),true,(25927/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(25927/250000)⟩, ⟨areaIndex (1,2,7),true,(150113/1000000)⟩, ⟨areaIndex (2,5,7),true,(62513/200000)⟩,
   ⟨areaIndex (2,3,4),true,(21821/62500)⟩, ⟨areaIndex (1,2,3),true,(16791/50000)⟩, ⟨areaIndex (0,5,9),true,(175827/500000)⟩,
   ⟨areaIndex (0,5,7),true,(58459/200000)⟩, ⟨areaIndex (0,3,4),true,(333363/1000000)⟩, ⟨areaIndex (0,1,9),true,(95671/250000)⟩,
   ⟨areaIndex (2,5,9),true,(698873/1000000)⟩, ⟨areaIndex (2,3,5),true,(742621/1000000)⟩, ⟨areaIndex (1,5,9),true,(698873/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[10, 289, 297, 291, 27],⟨areaIndex (3,5,9),true,(117147/1000000)⟩⟩, .regular ⟨.polynomial 7,[324, 10, 6, 30, 261],⟨areaIndex (0,2,5),true,(377/2000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 15, 13, 295, 257],⟨areaIndex (1,5,8),true,(129597/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 289, 296, 27, 29],⟨areaIndex (3,5,8),true,(163083/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 318, 14, 19, 33, 323, 268],⟨areaIndex (0,2,8),true,(156031/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 302, 317, 15, 10, 303, 284],⟨areaIndex (5,7,9),true,(29919/200000)⟩⟩,
   .regular ⟨.polynomial 47,[325, 15, 169, 4, 204, 299, 228],⟨areaIndex (0,8,9),true,(117319/1000000)⟩⟩, .regular ⟨.polynomial 48,[330, 7, 12, 8, 15, 9, 267],⟨areaIndex (0,2,7),true,(187597/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 295, 18, 312, 37, 22, 272],⟨areaIndex (2,4,8),true,(30243/200000)⟩⟩, .regular ⟨.polynomial 22,[328, 323, 5],⟨areaIndex (0,3,5),true,(349083/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 316, 308],⟨areaIndex (1,2,3),true,(336113/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 304, 298],⟨areaIndex (2,4,5),true,(67443/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(67443/200000)⟩, ⟨areaIndex (1,2,3),true,(336113/1000000)⟩, ⟨areaIndex (0,3,5),true,(349083/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(30243/200000)⟩, ⟨areaIndex (0,2,7),true,(187597/1000000)⟩, ⟨areaIndex (0,8,9),true,(117319/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29919/200000)⟩, ⟨areaIndex (0,2,8),true,(156031/1000000)⟩, ⟨areaIndex (3,5,8),true,(163083/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(129597/1000000)⟩, ⟨areaIndex (0,2,5),true,(377/2000)⟩, ⟨areaIndex (3,5,9),true,(117147/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 56,[30, 12, 33],⟨areaIndex (2,8,9),true,(20581/62500)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(336113/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(132557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[295, 316, 327, 27, 13, 1, 270],⟨areaIndex (2,5,7),false,(557341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[292, 16, 328, 8, 23, 19, 305],⟨areaIndex (3,4,7),true,(81621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[293, 17, 329, 9, 7, 27, 16],⟨areaIndex (3,5,7),true,(235623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[294, 18, 330, 10, 337, 37, 181],⟨areaIndex (3,7,8),true,(71541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[293, 15, 333, 338, 331, 307, 13],⟨areaIndex (7,8,9),true,(99043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[291, 37, 13, 337, 296, 277],⟨areaIndex (2,8,9),false,(614313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[290, 319, 327, 22, 36, 16, 340],⟨areaIndex (0,7,8),true,(5319/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[284, 309, 19, 326, 11, 25, 32],⟨areaIndex (2,3,8),true,(387839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[285, 310, 20, 327, 24, 318, 25],⟨areaIndex (2,7,8),true,(126701/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(126701/1000000)⟩, ⟨areaIndex (2,3,8),true,(387839/1000000)⟩, ⟨areaIndex (0,7,8),true,(5319/50000)⟩,
   ⟨areaIndex (2,8,9),false,(614313/1000000)⟩, ⟨areaIndex (7,8,9),true,(99043/1000000)⟩, ⟨areaIndex (3,7,8),true,(71541/500000)⟩,
   ⟨areaIndex (3,5,7),true,(235623/1000000)⟩, ⟨areaIndex (3,4,7),true,(81621/500000)⟩, ⟨areaIndex (2,5,7),false,(557341/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(132557/200000)⟩, ⟨areaIndex (1,2,5),true,(336113/1000000)⟩, ⟨areaIndex (2,8,9),true,(20581/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[246, 6, 26, 322, 13, 10],⟨areaIndex (1,2,7),true,(37573/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 311, 1, 318, 28, 316, 8],⟨areaIndex (3,4,8),true,(7373/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 312, 2, 319, 35, 20],⟨areaIndex (5,8,9),true,(70789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[282, 21, 27, 29, 352, 350, 35],⟨areaIndex (0,1,7),true,(197361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[283, 1, 15, 321, 353, 351, 36],⟨areaIndex (0,1,8),true,(124051/1000000)⟩⟩, .regular ⟨.polynomial 31,[315, 9],⟨areaIndex (1,5,9),true,(698893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 316],⟨areaIndex (2,3,5),true,(185733/250000)⟩⟩, .regular ⟨.polynomial 0,[317, 11],⟨areaIndex (2,5,9),true,(698893/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 344, 333],⟨areaIndex (0,1,9),true,(383361/1000000)⟩⟩, .regular ⟨.polynomial 34,[352, 350, 7],⟨areaIndex (0,3,4),true,(16673/50000)⟩⟩,
   .regular ⟨.polynomial 36,[348, 12, 320],⟨areaIndex (0,5,7),true,(14619/50000)⟩⟩, .regular ⟨.polynomial 37,[349, 28, 8],⟨areaIndex (0,5,9),true,(351897/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(351897/1000000)⟩, ⟨areaIndex (0,5,7),true,(14619/50000)⟩, ⟨areaIndex (0,3,4),true,(16673/50000)⟩,
   ⟨areaIndex (0,1,9),true,(383361/1000000)⟩, ⟨areaIndex (2,5,9),true,(698893/1000000)⟩, ⟨areaIndex (2,3,5),true,(185733/250000)⟩,
   ⟨areaIndex (1,5,9),true,(698893/1000000)⟩, ⟨areaIndex (0,1,8),true,(124051/1000000)⟩, ⟨areaIndex (0,1,7),true,(197361/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(70789/500000)⟩, ⟨areaIndex (3,4,8),true,(7373/50000)⟩, ⟨areaIndex (1,2,7),true,(37573/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[11, 342, 334],⟨areaIndex (1,2,3),true,(84073/250000)⟩⟩, .regular ⟨.polynomial 39,[335, 332, 20],⟨areaIndex (2,3,4),true,(174621/500000)⟩⟩,
   .regular ⟨.polynomial 41,[331, 14, 324],⟨areaIndex (2,5,7),true,(312701/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 0, 25, 337, 261],⟨areaIndex (1,2,7),true,(30081/200000)⟩⟩,
   .regular ⟨.polynomial 4,[338, 8, 337, 1, 262],⟨areaIndex (2,7,9),true,(25931/250000)⟩⟩, .regular ⟨.polynomial 50,[10, 330, 338, 332, 26],⟨areaIndex (3,5,9),true,(23459/200000)⟩⟩,
   .regular ⟨.polynomial 7,[365, 10, 6, 28, 302],⟨areaIndex (0,2,5),true,(94431/500000)⟩⟩, .regular ⟨.polynomial 44,[29, 16, 13, 336, 298],⟨areaIndex (1,5,8),true,(64881/500000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 330, 337, 26, 28],⟨areaIndex (3,5,8),true,(32657/200000)⟩⟩, .regular ⟨.polynomial 45,[8, 359, 14, 16, 31, 364, 309],⟨areaIndex (0,2,8),true,(78123/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 343, 358, 15, 10, 344, 325],⟨areaIndex (5,7,9),true,(4677/31250)⟩⟩, .regular ⟨.polynomial 47,[366, 15, 210, 4, 245, 340, 269],⟨areaIndex (0,8,9),true,(58687/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(58687/500000)⟩, ⟨areaIndex (5,7,9),true,(4677/31250)⟩, ⟨areaIndex (0,2,8),true,(78123/500000)⟩,
   ⟨areaIndex (3,5,8),true,(32657/200000)⟩, ⟨areaIndex (1,5,8),true,(64881/500000)⟩, ⟨areaIndex (0,2,5),true,(94431/500000)⟩,
   ⟨areaIndex (3,5,9),true,(23459/200000)⟩, ⟨areaIndex (2,7,9),true,(25931/250000)⟩, ⟨areaIndex (1,2,7),true,(30081/200000)⟩,
   ⟨areaIndex (2,5,7),true,(312701/1000000)⟩, ⟨areaIndex (2,3,4),true,(174621/500000)⟩, ⟨areaIndex (1,2,3),true,(84073/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 48,[371, 7, 12, 8, 15, 9, 308],⟨areaIndex (0,2,7),true,(188013/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 336, 18, 353, 35, 23, 313],⟨areaIndex (2,4,8),true,(75717/500000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 367, 0],⟨areaIndex (0,2,4),true,(10017/25000)⟩⟩, .regular ⟨.polynomial 22,[370, 365, 6],⟨areaIndex (0,3,5),true,(69857/200000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 358, 350],⟨areaIndex (1,2,3),true,(67281/200000)⟩⟩, .regular ⟨.polynomial 24,[3, 346, 340],⟨areaIndex (2,4,5),true,(168717/500000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 13, 34],⟨areaIndex (2,8,9),true,(82367/250000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(67281/200000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(331283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[337, 358, 369, 29, 14, 1, 312],⟨areaIndex (2,5,7),false,(557251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[334, 17, 370, 9, 24, 20, 347],⟨areaIndex (3,4,7),true,(40819/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[335, 18, 371, 10, 7, 28, 17],⟨areaIndex (3,5,7),true,(117903/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(117903/500000)⟩, ⟨areaIndex (3,4,7),true,(40819/250000)⟩, ⟨areaIndex (2,5,7),false,(557251/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(331283/500000)⟩, ⟨areaIndex (1,2,5),true,(67281/200000)⟩, ⟨areaIndex (2,8,9),true,(82367/250000)⟩,
   ⟨areaIndex (2,4,5),true,(168717/500000)⟩, ⟨areaIndex (1,2,3),true,(67281/200000)⟩, ⟨areaIndex (0,3,5),true,(69857/200000)⟩,
   ⟨areaIndex (0,2,4),true,(10017/25000)⟩, ⟨areaIndex (2,4,8),true,(75717/500000)⟩, ⟨areaIndex (0,2,7),true,(188013/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[336, 19, 372, 11, 379, 37, 223],⟨areaIndex (3,7,8),true,(179/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[335, 16, 375, 380, 373, 349, 14],⟨areaIndex (7,8,9),true,(1981/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[331, 360, 368, 22, 33, 16, 381],⟨areaIndex (0,7,8),true,(53211/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[325, 350, 19, 367, 10, 25, 32],⟨areaIndex (2,3,8),true,(77621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[326, 351, 20, 368, 24, 359, 25],⟨areaIndex (2,7,8),true,(126753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[287, 5, 26, 363, 12, 9],⟨areaIndex (1,2,7),true,(150473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 352, 1, 359, 28, 357, 7],⟨areaIndex (3,4,8),true,(36873/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 353, 2, 360, 35, 20],⟨areaIndex (5,8,9),true,(8851/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[323, 21, 27, 29, 393, 391, 35],⟨areaIndex (0,1,7),true,(3953/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[324, 1, 14, 362, 394, 392, 36],⟨areaIndex (0,1,8),true,(31031/250000)⟩⟩,
   .regular ⟨.polynomial 31,[356, 8],⟨areaIndex (1,5,9),true,(6989/10000)⟩⟩, .regular ⟨.polynomial 32,[10, 357],⟨areaIndex (2,3,5),true,(14861/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(14861/20000)⟩, ⟨areaIndex (1,5,9),true,(6989/10000)⟩, ⟨areaIndex (0,1,8),true,(31031/250000)⟩,
   ⟨areaIndex (0,1,7),true,(3953/20000)⟩, ⟨areaIndex (5,8,9),true,(8851/62500)⟩, ⟨areaIndex (3,4,8),true,(36873/250000)⟩,
   ⟨areaIndex (1,2,7),true,(150473/1000000)⟩, ⟨areaIndex (2,7,8),true,(126753/1000000)⟩, ⟨areaIndex (2,3,8),true,(77621/200000)⟩,
   ⟨areaIndex (0,7,8),true,(53211/500000)⟩, ⟨areaIndex (7,8,9),true,(1981/20000)⟩, ⟨areaIndex (3,7,8),true,(179/1250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 0,[358, 10],⟨areaIndex (2,5,9),true,(6989/10000)⟩⟩, .regular ⟨.polynomial 1,[4, 385, 374],⟨areaIndex (0,1,9),true,(7673/20000)⟩⟩,
   .regular ⟨.polynomial 34,[393, 391, 7],⟨areaIndex (0,3,4),true,(83373/250000)⟩⟩, .regular ⟨.polynomial 36,[389, 12, 361],⟨areaIndex (0,5,7),true,(146211/500000)⟩⟩,
   .regular ⟨.polynomial 37,[390, 28, 8],⟨areaIndex (0,5,9),true,(35199/100000)⟩⟩, .regular ⟨.polynomial 38,[11, 383, 375],⟨areaIndex (1,2,3),true,(336473/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[376, 373, 19],⟨areaIndex (2,3,4),true,(87319/250000)⟩⟩, .regular ⟨.polynomial 41,[372, 14, 365],⟨areaIndex (2,5,7),true,(312753/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 0, 24, 378, 302],⟨areaIndex (1,2,7),true,(37629/250000)⟩⟩, .regular ⟨.polynomial 4,[379, 8, 378, 1, 303],⟨areaIndex (2,7,9),true,(10373/100000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 371, 379, 373, 25],⟨areaIndex (3,5,9),true,(2347/20000)⟩⟩, .regular ⟨.polynomial 7,[406, 10, 6, 27, 343],⟨areaIndex (0,2,5),true,(189001/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(189001/1000000)⟩, ⟨areaIndex (3,5,9),true,(2347/20000)⟩, ⟨areaIndex (2,7,9),true,(10373/100000)⟩,
   ⟨areaIndex (1,2,7),true,(37629/250000)⟩, ⟨areaIndex (2,5,7),true,(312753/1000000)⟩, ⟨areaIndex (2,3,4),true,(87319/250000)⟩,
   ⟨areaIndex (1,2,3),true,(336473/1000000)⟩, ⟨areaIndex (0,5,9),true,(35199/100000)⟩, ⟨areaIndex (0,5,7),true,(146211/500000)⟩,
   ⟨areaIndex (0,3,4),true,(83373/250000)⟩, ⟨areaIndex (0,1,9),true,(7673/20000)⟩, ⟨areaIndex (2,5,9),true,(6989/10000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[28, 16, 13, 377, 339],⟨areaIndex (1,5,8),true,(5193/40000)⟩⟩, .regular ⟨.polynomial 9,[13, 371, 378, 25, 27],⟨areaIndex (3,5,8),true,(163361/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 400, 14, 16, 30, 405, 350],⟨areaIndex (0,2,8),true,(3909/25000)⟩⟩, .regular ⟨.polynomial 18,[11, 384, 399, 15, 10, 385, 366],⟨areaIndex (5,7,9),true,(149691/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[407, 15, 251, 4, 286, 381, 310],⟨areaIndex (0,8,9),true,(23479/200000)⟩⟩, .regular ⟨.polynomial 48,[412, 7, 12, 8, 15, 9, 349],⟨areaIndex (0,2,7),true,(94091/500000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 377, 18, 394, 34, 23, 354],⟨areaIndex (2,4,8),true,(151517/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 403, 16, 9, 40, 379, 370],⟨areaIndex (4,7,9),true,(121043/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 409, 1],⟨areaIndex (0,2,4),true,(400877/1000000)⟩⟩, .regular ⟨.polynomial 22,[412, 407, 7],⟨areaIndex (0,3,5),true,(349361/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 400, 392],⟨areaIndex (1,2,3),true,(84129/250000)⟩⟩, .regular ⟨.polynomial 53,[399, 10, 382],⟨areaIndex (1,4,5),true,(12633/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(12633/40000)⟩, ⟨areaIndex (1,2,3),true,(84129/250000)⟩, ⟨areaIndex (0,3,5),true,(349361/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(400877/1000000)⟩, ⟨areaIndex (4,7,9),true,(121043/1000000)⟩, ⟨areaIndex (2,4,8),true,(151517/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(94091/500000)⟩, ⟨areaIndex (0,8,9),true,(23479/200000)⟩, ⟨areaIndex (5,7,9),true,(149691/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3909/25000)⟩, ⟨areaIndex (3,5,8),true,(163361/1000000)⟩, ⟨areaIndex (1,5,8),true,(5193/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 24,[5, 389, 383],⟨areaIndex (2,4,5),true,(337517/1000000)⟩⟩, .regular ⟨.polynomial 56,[32, 15, 35],⟨areaIndex (2,8,9),true,(329533/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(84129/250000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(662483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[380, 401, 412, 31, 16, 1, 355],⟨areaIndex (2,5,7),false,(557217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[377, 19, 413, 11, 26, 22, 390],⟨areaIndex (3,4,7),true,(20411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[378, 20, 414, 12, 8, 30, 19],⟨areaIndex (3,5,7),true,(1887/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[379, 21, 415, 13, 422, 39, 266],⟨areaIndex (3,7,8),true,(28649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[378, 18, 418, 423, 416, 392, 16],⟨areaIndex (7,8,9),true,(99053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[374, 403, 411, 24, 35, 18, 424],⟨areaIndex (0,7,8),true,(106449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[368, 393, 21, 410, 11, 27, 34],⟨areaIndex (2,3,8),true,(77641/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[369, 394, 22, 411, 26, 402, 27],⟨areaIndex (2,7,8),true,(126773/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(126773/1000000)⟩, ⟨areaIndex (2,3,8),true,(77641/200000)⟩, ⟨areaIndex (0,7,8),true,(106449/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(99053/1000000)⟩, ⟨areaIndex (3,7,8),true,(28649/200000)⟩, ⟨areaIndex (3,5,7),true,(1887/8000)⟩,
   ⟨areaIndex (3,4,7),true,(20411/125000)⟩, ⟨areaIndex (2,5,7),false,(557217/1000000)⟩, ⟨areaIndex (2,3,4),false,(662483/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84129/250000)⟩, ⟨areaIndex (2,8,9),true,(329533/1000000)⟩, ⟨areaIndex (2,4,5),true,(337517/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[330, 5, 28, 406, 13, 9],⟨areaIndex (1,2,7),true,(75271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[366, 17, 27, 404, 10, 13, 38],⟨areaIndex (1,5,7),true,(185457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 396, 2, 403, 31, 401, 8],⟨areaIndex (3,4,8),true,(147503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 397, 3, 404, 38, 23],⟨areaIndex (5,8,9),true,(14163/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[367, 24, 30, 32, 437, 435, 38],⟨areaIndex (0,1,7),true,(49443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[368, 1, 15, 406, 438, 436, 39],⟨areaIndex (0,1,8),true,(24831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[369, 2, 16, 407, 15, 43],⟨areaIndex (1,5,8),true,(129849/1000000)⟩⟩, .regular ⟨.polynomial 31,[401, 10],⟨areaIndex (1,5,9),true,(698903/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 402],⟨areaIndex (2,3,5),true,(148619/200000)⟩⟩, .regular ⟨.polynomial 0,[403, 12],⟨areaIndex (2,5,9),true,(698903/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 430, 419],⟨areaIndex (0,1,9),true,(95943/250000)⟩⟩, .regular ⟨.polynomial 34,[438, 436, 8],⟨areaIndex (0,3,4),true,(333503/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(333503/1000000)⟩, ⟨areaIndex (0,1,9),true,(95943/250000)⟩, ⟨areaIndex (2,5,9),true,(698903/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(148619/200000)⟩, ⟨areaIndex (1,5,9),true,(698903/1000000)⟩, ⟨areaIndex (1,5,8),true,(129849/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(24831/200000)⟩, ⟨areaIndex (0,1,7),true,(49443/250000)⟩, ⟨areaIndex (5,8,9),true,(14163/100000)⟩,
   ⟨areaIndex (3,4,8),true,(147503/1000000)⟩, ⟨areaIndex (1,5,7),true,(185457/500000)⟩, ⟨areaIndex (1,2,7),true,(75271/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[434, 14, 406],⟨areaIndex (0,5,7),true,(292449/1000000)⟩⟩, .regular ⟨.polynomial 37,[435, 32, 9],⟨areaIndex (0,5,9),true,(14081/40000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 428, 420],⟨areaIndex (1,2,3),true,(168271/500000)⟩⟩, .regular ⟨.polynomial 57,[427, 8, 410],⟨areaIndex (1,4,5),true,(315849/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[422, 419, 22],⟨areaIndex (2,3,4),true,(43661/125000)⟩⟩, .regular ⟨.polynomial 41,[418, 17, 411],⟨areaIndex (2,5,7),true,(312773/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 0, 27, 424, 348],⟨areaIndex (1,2,7),true,(150559/1000000)⟩⟩, .regular ⟨.polynomial 4,[425, 9, 424, 1, 349],⟨areaIndex (2,7,9),true,(103733/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 417, 425, 419, 28],⟨areaIndex (3,5,9),true,(117371/1000000)⟩⟩, .regular ⟨.polynomial 7,[452, 11, 7, 30, 389],⟨areaIndex (0,2,5),true,(189053/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 1, 12, 421, 352],⟨areaIndex (4,5,9),true,(115339/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 417, 424, 28, 30],⟨areaIndex (3,5,8),true,(16339/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(16339/100000)⟩, ⟨areaIndex (4,5,9),true,(115339/1000000)⟩, ⟨areaIndex (0,2,5),true,(189053/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(117371/1000000)⟩, ⟨areaIndex (2,7,9),true,(103733/1000000)⟩, ⟨areaIndex (1,2,7),true,(150559/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(312773/1000000)⟩, ⟨areaIndex (2,3,4),true,(43661/125000)⟩, ⟨areaIndex (1,4,5),true,(315849/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(168271/500000)⟩, ⟨areaIndex (0,5,9),true,(14081/40000)⟩, ⟨areaIndex (0,5,7),true,(292449/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 45,[9, 446, 15, 18, 33, 451, 396],⟨areaIndex (0,2,8),true,(78203/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 23, 424, 6, 36, 439, 355],⟨areaIndex (1,4,7),true,(38577/200000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 431, 446, 17, 12, 432, 413],⟨areaIndex (5,7,9),true,(149703/1000000)⟩⟩, .regular ⟨.polynomial 47,[454, 17, 298, 5, 333, 428, 357],⟨areaIndex (0,8,9),true,(117403/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[459, 8, 14, 9, 17, 10, 396],⟨areaIndex (0,2,7),true,(188251/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 424, 20, 441, 38, 26, 401],⟨areaIndex (2,4,8),true,(37887/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 450, 18, 10, 45, 426, 417],⟨areaIndex (4,7,9),true,(30267/250000)⟩⟩, .regular ⟨.polynomial 51,[6, 456, 1],⟨areaIndex (0,2,4),true,(200477/500000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 452, 12],⟨areaIndex (0,2,9),true,(48123/125000)⟩⟩, .regular ⟨.polynomial 22,[460, 455, 9],⟨areaIndex (0,3,5),true,(34939/100000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 448, 440],⟨areaIndex (1,2,3),true,(336559/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 444, 4],⟨areaIndex (1,4,9),true,(406953/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(406953/1000000)⟩, ⟨areaIndex (1,2,3),true,(336559/1000000)⟩, ⟨areaIndex (0,3,5),true,(34939/100000)⟩,
   ⟨areaIndex (0,2,9),true,(48123/125000)⟩, ⟨areaIndex (0,2,4),true,(200477/500000)⟩, ⟨areaIndex (4,7,9),true,(30267/250000)⟩,
   ⟨areaIndex (2,4,8),true,(37887/250000)⟩, ⟨areaIndex (0,2,7),true,(188251/1000000)⟩, ⟨areaIndex (0,8,9),true,(117403/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(149703/1000000)⟩, ⟨areaIndex (1,4,7),true,(38577/200000)⟩, ⟨areaIndex (0,2,8),true,(78203/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[6, 437, 431],⟨areaIndex (2,4,5),true,(84387/250000)⟩⟩, .regular ⟨.polynomial 56,[37, 17, 40],⟨areaIndex (2,8,9),true,(329559/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(336559/1000000)⟩⟩, .regular ⟨.polynomial 29,[22],⟨areaIndex (2,4,5),false,(81339/125000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,3,4),false,(165613/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[429, 450, 461, 36, 19, 2, 404],⟨areaIndex (2,5,7),false,(139301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[426, 22, 462, 13, 30, 25, 439],⟨areaIndex (3,4,7),true,(40823/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[427, 23, 463, 14, 9, 34, 22],⟨areaIndex (3,5,7),true,(235901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[428, 24, 464, 15, 471, 45, 315],⟨areaIndex (3,7,8),true,(71631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[427, 21, 467, 472, 40, 459, 43],⟨areaIndex (1,7,8),true,(142333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[428, 22, 468, 473, 466, 442, 19],⟨areaIndex (7,8,9),true,(19811/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[424, 453, 461, 28, 41, 22, 474],⟨areaIndex (0,7,8),true,(5323/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5323/50000)⟩, ⟨areaIndex (7,8,9),true,(19811/200000)⟩, ⟨areaIndex (1,7,8),true,(142333/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(71631/500000)⟩, ⟨areaIndex (3,5,7),true,(235901/1000000)⟩, ⟨areaIndex (3,4,7),true,(40823/250000)⟩,
   ⟨areaIndex (2,5,7),false,(139301/250000)⟩, ⟨areaIndex (2,3,4),false,(165613/250000)⟩, ⟨areaIndex (2,4,5),false,(81339/125000)⟩,
   ⟨areaIndex (1,2,5),true,(336559/1000000)⟩, ⟨areaIndex (2,8,9),true,(329559/1000000)⟩, ⟨areaIndex (2,4,5),true,(84387/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[418, 443, 41, 460, 13, 31, 39],⟨areaIndex (2,3,8),true,(388243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[419, 444, 42, 461, 30, 452, 31],⟨areaIndex (2,7,8),true,(126781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[372, 444, 4, 43, 14, 27, 19],⟨areaIndex (4,8,9),true,(155653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[381, 7, 33, 457, 16, 12],⟨areaIndex (1,2,7),true,(150569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[417, 21, 32, 455, 13, 36, 44],⟨areaIndex (1,5,7),true,(370939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[11, 447, 3, 454, 20, 431, 473],⟨areaIndex (0,8,9),false,(62551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[12, 448, 4, 455, 471, 422, 410],⟨areaIndex (1,8,9),false,(340053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[13, 449, 5, 456, 15, 458],⟨areaIndex (2,4,8),false,(52247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 450, 6, 457, 39, 455, 13],⟨areaIndex (3,4,8),true,(147507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 451, 7, 458, 47, 30],⟨areaIndex (5,8,9),true,(35409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[421, 31, 38, 40, 491, 489, 47],⟨areaIndex (0,1,7),true,(197823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[422, 1, 21, 460, 492, 490, 48],⟨areaIndex (0,1,8),true,(15521/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(15521/125000)⟩, ⟨areaIndex (0,1,7),true,(197823/1000000)⟩, ⟨areaIndex (5,8,9),true,(35409/250000)⟩,
   ⟨areaIndex (3,4,8),true,(147507/1000000)⟩, ⟨areaIndex (2,4,8),false,(52247/125000)⟩, ⟨areaIndex (1,8,9),false,(340053/500000)⟩,
   ⟨areaIndex (0,8,9),false,(62551/125000)⟩, ⟨areaIndex (1,5,7),true,(370939/1000000)⟩, ⟨areaIndex (1,2,7),true,(150569/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(155653/1000000)⟩, ⟨areaIndex (2,7,8),true,(126781/1000000)⟩, ⟨areaIndex (2,3,8),true,(388243/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 31,[454, 13],⟨areaIndex (1,5,9),true,(139781/200000)⟩⟩, .regular ⟨.polynomial 32,[16, 455],⟨areaIndex (2,3,5),true,(92889/125000)⟩⟩,
   .regular ⟨.polynomial 0,[456, 15],⟨areaIndex (2,5,9),true,(139781/200000)⟩⟩, .regular ⟨.polynomial 33,[3, 488, 475],⟨areaIndex (0,1,4),true,(38771/125000)⟩⟩,
   .regular ⟨.polynomial 33,[454, 4, 476],⟨areaIndex (0,4,8),false,(83751/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 485, 474],⟨areaIndex (0,1,9),true,(383823/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[493, 491, 9],⟨areaIndex (0,3,4),true,(333507/1000000)⟩⟩, .regular ⟨.polynomial 36,[489, 19, 461],⟨areaIndex (0,5,7),true,(14623/50000)⟩⟩,
   .regular ⟨.polynomial 37,[490, 40, 10],⟨areaIndex (0,5,9),true,(352039/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 483, 475],⟨areaIndex (1,2,3),true,(336569/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[476, 473, 27],⟨areaIndex (2,3,4),true,(87323/250000)⟩⟩, .regular ⟨.polynomial 41,[472, 21, 465],⟨areaIndex (2,5,7),true,(312781/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(312781/1000000)⟩, ⟨areaIndex (2,3,4),true,(87323/250000)⟩, ⟨areaIndex (1,2,3),true,(336569/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(352039/1000000)⟩, ⟨areaIndex (0,5,7),true,(14623/50000)⟩, ⟨areaIndex (0,3,4),true,(333507/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(383823/1000000)⟩, ⟨areaIndex (0,4,8),false,(83751/200000)⟩, ⟨areaIndex (0,1,4),true,(38771/125000)⟩,
   ⟨areaIndex (2,5,9),true,(139781/200000)⟩, ⟨areaIndex (2,3,5),true,(92889/125000)⟩, ⟨areaIndex (1,5,9),true,(139781/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 59,[2, 35, 33, 1, 402],⟨areaIndex (1,2,4),true,(63717/250000)⟩⟩, .regular ⟨.polynomial 42,[3, 1, 34, 479, 403],⟨areaIndex (1,2,7),true,(6023/40000)⟩⟩,
   .regular ⟨.polynomial 4,[480, 11, 479, 2, 404],⟨areaIndex (2,7,9),true,(51867/500000)⟩⟩, .regular ⟨.polynomial 50,[13, 472, 480, 474, 34],⟨areaIndex (3,5,9),true,(117379/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[507, 13, 7, 37, 444],⟨areaIndex (0,2,5),true,(94537/500000)⟩⟩, .regular ⟨.polynomial 44,[38, 19, 16, 478, 440],⟨areaIndex (1,5,8),true,(129859/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 2, 15, 477, 408],⟨areaIndex (4,5,9),true,(57673/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 473, 480, 35, 37],⟨areaIndex (3,5,8),true,(163401/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[495, 500, 4, 21, 493, 12, 448],⟨areaIndex (0,3,7),true,(166163/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 503, 19, 21, 42, 508, 453],⟨areaIndex (0,2,8),true,(6257/40000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 29, 481, 8, 45, 496, 412],⟨areaIndex (1,4,7),true,(192901/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 488, 503, 21, 14, 489, 470],⟨areaIndex (5,7,9),true,(149707/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(149707/1000000)⟩, ⟨areaIndex (1,4,7),true,(192901/1000000)⟩, ⟨areaIndex (0,2,8),true,(6257/40000)⟩,
   ⟨areaIndex (0,3,7),true,(166163/1000000)⟩, ⟨areaIndex (3,5,8),true,(163401/1000000)⟩, ⟨areaIndex (4,5,9),true,(57673/500000)⟩,
   ⟨areaIndex (1,5,8),true,(129859/1000000)⟩, ⟨areaIndex (0,2,5),true,(94537/500000)⟩, ⟨areaIndex (3,5,9),true,(117379/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(51867/500000)⟩, ⟨areaIndex (1,2,7),true,(6023/40000)⟩, ⟨areaIndex (1,2,4),true,(63717/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 47,[511, 21, 355, 7, 390, 485, 414],⟨areaIndex (0,8,9),true,(58703/500000)⟩⟩, .regular ⟨.polynomial 60,[501, 486, 28, 46, 497, 23, 45],⟨areaIndex (1,3,8),true,(221099/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[517, 11, 17, 12, 20, 14, 454],⟨areaIndex (0,2,7),true,(188279/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 482, 25, 499, 48, 30, 459],⟨areaIndex (2,4,8),true,(3789/25000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 508, 21, 13, 56, 484, 475],⟨areaIndex (4,7,9),true,(121077/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 8, 495],⟨areaIndex (0,2,3),true,(223721/500000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 515, 2],⟨areaIndex (0,2,4),true,(80197/200000)⟩⟩, .regular ⟨.polynomial 58,[4, 511, 16],⟨areaIndex (0,2,9),true,(385013/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[519, 514, 12],⟨areaIndex (0,3,5),true,(349401/1000000)⟩⟩, .regular ⟨.polynomial 61,[518, 8, 42],⟨areaIndex (0,4,9),true,(366059/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[516, 9, 36],⟨areaIndex (0,5,9),true,(176021/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 509, 501],⟨areaIndex (1,2,3),true,(13463/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(13463/40000)⟩, ⟨areaIndex (0,5,9),true,(176021/500000)⟩, ⟨areaIndex (0,4,9),true,(366059/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(349401/1000000)⟩, ⟨areaIndex (0,2,9),true,(385013/1000000)⟩, ⟨areaIndex (0,2,4),true,(80197/200000)⟩,
   ⟨areaIndex (0,2,3),true,(223721/500000)⟩, ⟨areaIndex (4,7,9),true,(121077/1000000)⟩, ⟨areaIndex (2,4,8),true,(3789/25000)⟩,
   ⟨areaIndex (0,2,7),true,(188279/1000000)⟩, ⟨areaIndex (1,3,8),true,(221099/1000000)⟩, ⟨areaIndex (0,8,9),true,(58703/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 53,[508, 18, 491],⟨areaIndex (1,4,5),true,(315859/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 506, 8],⟨areaIndex (1,4,9),true,(203489/500000)⟩⟩,
   .regular ⟨.polynomial 62,[428, 504, 26],⟨areaIndex (3,5,7),false,(501219/1000000)⟩⟩, .regular ⟨.polynomial 63,[429, 500, 19],⟨areaIndex (2,3,8),false,(650599/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[430, 466, 37],⟨areaIndex (3,5,9),false,(244499/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 502, 496],⟨areaIndex (2,4,5),true,(8439/25000)⟩⟩,
   .regular ⟨.polynomial 65,[505, 27, 13],⟨areaIndex (2,4,9),true,(317811/1000000)⟩⟩, .regular ⟨.polynomial 56,[53, 28, 56],⟨areaIndex (2,8,9),true,(32957/100000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(13463/40000)⟩⟩, .regular ⟨.polynomial 28,[43],⟨areaIndex (3,4,5),false,(32111/125000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (2,4,5),false,(162677/250000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(16561/25000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(16561/25000)⟩, ⟨areaIndex (2,4,5),false,(162677/250000)⟩, ⟨areaIndex (3,4,5),false,(32111/125000)⟩,
   ⟨areaIndex (1,2,5),true,(13463/40000)⟩, ⟨areaIndex (2,8,9),true,(32957/100000)⟩, ⟨areaIndex (2,4,9),true,(317811/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(8439/25000)⟩, ⟨areaIndex (3,5,9),false,(244499/500000)⟩, ⟨areaIndex (2,3,8),false,(650599/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(501219/1000000)⟩, ⟨areaIndex (1,4,9),true,(203489/500000)⟩, ⟨areaIndex (1,4,5),true,(315859/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[496, 517, 528, 49, 44, 477],⟨areaIndex (1,4,7),false,(568967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[497, 518, 529, 50, 32, 4, 472],⟨areaIndex (2,5,7),false,(557199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[496, 22, 535, 28, 500, 37],⟨areaIndex (1,4,8),false,(51661/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[495, 36, 531, 24, 44, 40, 508],⟨areaIndex (3,4,7),true,(163293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[496, 37, 532, 25, 19, 50, 36],⟨areaIndex (3,5,7),true,(235911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[497, 38, 533, 26, 540, 64, 384],⟨areaIndex (3,7,8),true,(143269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[496, 34, 536, 541, 55, 528, 61],⟨areaIndex (1,7,8),true,(142347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[497, 35, 537, 542, 49, 528, 54],⟨areaIndex (1,8,9),true,(343507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[493, 522, 530, 42, 52, 25, 49],⟨areaIndex (0,4,7),true,(164237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[494, 523, 531, 43, 57, 35, 544],⟨areaIndex (0,7,8),true,(3327/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[495, 524, 532, 44, 21, 16, 517],⟨areaIndex (4,5,7),true,(79767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[490, 515, 528, 533, 531, 62, 68],⟨areaIndex (4,7,8),true,(115677/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(115677/1000000)⟩, ⟨areaIndex (4,5,7),true,(79767/500000)⟩, ⟨areaIndex (0,7,8),true,(3327/31250)⟩,
   ⟨areaIndex (0,4,7),true,(164237/500000)⟩, ⟨areaIndex (1,8,9),true,(343507/1000000)⟩, ⟨areaIndex (1,7,8),true,(142347/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(143269/1000000)⟩, ⟨areaIndex (3,5,7),true,(235911/1000000)⟩, ⟨areaIndex (3,4,7),true,(163293/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(51661/125000)⟩, ⟨areaIndex (2,5,7),false,(557199/1000000)⟩, ⟨areaIndex (1,4,7),false,(568967/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[490, 515, 42, 532, 24, 49, 58],⟨areaIndex (2,3,8),true,(388257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[491, 516, 43, 533, 47, 524, 49],⟨areaIndex (2,7,8),true,(1981/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[444, 516, 7, 44, 511, 480],⟨areaIndex (0,1,8),false,(49529/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[445, 517, 8, 45, 445],⟨areaIndex (1,5,8),false,(227913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[446, 518, 9, 46, 19, 14],⟨areaIndex (2,5,8),false,(40273/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[447, 519, 10, 47, 27, 46, 36],⟨areaIndex (4,8,9),true,(77831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,8, false⟩,[71, 79, 535, 11, 3, 72],⟨areaIndex (0,7,8),false,(52101/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[457, 14, 55, 533, 514, 34],⟨areaIndex (0,3,7),false,(17621/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,9, false⟩,[458, 15, 56, 534, 512, 434, 33],⟨areaIndex (0,7,9),false,(143219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[459, 16, 57, 535, 33, 24],⟨areaIndex (1,2,7),true,(150579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[460, 17, 58, 536, 460],⟨areaIndex (2,3,7),false,(89577/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[461, 18, 59, 537, 23, 29],⟨areaIndex (2,4,7),false,(96901/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(96901/250000)⟩, ⟨areaIndex (2,3,7),false,(89577/250000)⟩, ⟨areaIndex (1,2,7),true,(150579/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(143219/500000)⟩, ⟨areaIndex (0,3,7),false,(17621/40000)⟩, ⟨areaIndex (0,7,8),false,(52101/125000)⟩,
   ⟨areaIndex (4,8,9),true,(77831/500000)⟩, ⟨areaIndex (2,5,8),false,(40273/125000)⟩, ⟨areaIndex (1,5,8),false,(227913/500000)⟩,
   ⟨areaIndex (0,1,8),false,(49529/125000)⟩, ⟨areaIndex (2,7,8),true,(1981/15625)⟩, ⟨areaIndex (2,3,8),true,(388257/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[462, 19, 60, 538, 24, 26],⟨areaIndex (3,4,7),false,(392413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[463, 20, 61, 539, 499, 32],⟨areaIndex (3,7,9),false,(266241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[464, 21, 62, 540, 27, 28],⟨areaIndex (4,5,7),false,(224089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[465, 22, 63, 541, 500, 532, 495],⟨areaIndex (4,7,9),false,(8187/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[466, 23, 64, 542, 499, 60],⟨areaIndex (5,7,9),false,(438973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, false⟩,[467, 57, 538, 16, 522, 519],⟨areaIndex (0,5,8),false,(470973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[468, 58, 539, 17, 42, 33],⟨areaIndex (1,2,8),true,(178587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[469, 59, 540, 18, 31, 33],⟨areaIndex (3,4,8),false,(420913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[470, 60, 541, 19, 470],⟨areaIndex (3,5,8),false,(425743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[471, 61, 542, 20, 507, 40],⟨areaIndex (3,8,9),false,(401369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[472, 62, 543, 21, 35, 36],⟨areaIndex (4,5,8),false,(331781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[473, 63, 544, 22, 508, 540, 503],⟨areaIndex (4,8,9),false,(56137/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(56137/100000)⟩, ⟨areaIndex (4,5,8),false,(331781/1000000)⟩, ⟨areaIndex (3,8,9),false,(401369/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(425743/1000000)⟩, ⟨areaIndex (3,4,8),false,(420913/1000000)⟩, ⟨areaIndex (1,2,8),true,(178587/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(470973/1000000)⟩, ⟨areaIndex (5,7,9),false,(438973/1000000)⟩, ⟨areaIndex (4,7,9),false,(8187/20000)⟩,
   ⟨areaIndex (4,5,7),false,(224089/500000)⟩, ⟨areaIndex (3,7,9),false,(266241/1000000)⟩, ⟨areaIndex (3,4,7),false,(392413/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,5,7, false⟩,[474, 64, 545, 23, 34, 31],⟨areaIndex (5,7,8),false,(237359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[475, 65, 546, 24, 508, 69],⟨areaIndex (5,8,9),false,(197609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, true⟩,[46, 32, 24, 552, 90, 6],⟨areaIndex (4,7,8),false,(360099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[512, 58, 72, 550, 42, 50, 86],⟨areaIndex (1,5,7),true,(370949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[38, 542, 26, 549, 533, 474],⟨areaIndex (0,2,8),false,(280889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[39, 543, 27, 550, 59, 531, 68],⟨areaIndex (0,3,8),false,(477769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[40, 544, 28, 551, 58, 528, 570],⟨areaIndex (0,8,9),false,(1251/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[41, 545, 29, 552, 526, 474],⟨areaIndex (1,2,8),false,(138401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[42, 546, 30, 553, 56, 524, 566],⟨areaIndex (1,3,8),false,(587873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[43, 547, 31, 554, 23, 475],⟨areaIndex (1,7,8),false,(435319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[44, 548, 32, 555, 571, 522, 510],⟨areaIndex (1,8,9),false,(680103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[45, 549, 33, 556, 48, 558],⟨areaIndex (2,4,8),false,(104493/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(104493/250000)⟩, ⟨areaIndex (1,8,9),false,(680103/1000000)⟩, ⟨areaIndex (1,7,8),false,(435319/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(587873/1000000)⟩, ⟨areaIndex (1,2,8),false,(138401/250000)⟩, ⟨areaIndex (0,8,9),false,(1251/2500)⟩,
   ⟨areaIndex (0,3,8),false,(477769/1000000)⟩, ⟨areaIndex (0,2,8),false,(280889/500000)⟩, ⟨areaIndex (1,5,7),true,(370949/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(360099/1000000)⟩, ⟨areaIndex (5,8,9),false,(197609/500000)⟩, ⟨areaIndex (5,7,8),false,(237359/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[46, 550, 34, 557, 46],⟨areaIndex (2,7,8),false,(371199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[47, 551, 35, 558, 86, 556, 45],⟨areaIndex (3,4,8),true,(147509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[48, 552, 36, 559, 96, 45],⟨areaIndex (3,5,8),true,(32681/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[49, 553, 37, 560, 96, 75],⟨areaIndex (5,8,9),true,(70819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[523, 76, 85, 88, 593, 591, 94],⟨areaIndex (0,1,7),true,(49461/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[524, 1, 57, 562, 594, 592, 95],⟨areaIndex (0,1,8),true,(124173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[525, 2, 58, 563, 57, 101],⟨areaIndex (1,5,8),true,(64931/500000)⟩⟩, .support 66 ⟨areaIndex (0,1,9), areaIndex (1,3,9), areaIndex (0,1,3), (1156/625)⟩ [97, 534] ⟨areaIndex (0,1,3),true,(284117/1000000)⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(284117/1000000)⟩, ⟨areaIndex (1,5,8),true,(64931/500000)⟩, ⟨areaIndex (0,1,8),true,(124173/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(49461/250000)⟩, ⟨areaIndex (5,8,9),true,(70819/500000)⟩, ⟨areaIndex (3,5,8),true,(32681/200000)⟩,
   ⟨areaIndex (3,4,8),true,(147509/1000000)⟩, ⟨areaIndex (2,7,8),false,(371199/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(7278655321/15625000000)⟩, ⟨areaIndex (0,1,3),true,(284117/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(46965204729/62500000000)⟩, ⟨areaIndex (0,1,4),true,(38771/125000)⟩, ⟨areaIndex (0,1,4),false,(19872571339/31250000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(1752346599/5000000000)⟩, ⟨areaIndex (0,1,7),true,(49461/250000)⟩,
   ⟨areaIndex (0,1,7),false,(491363/1000000)⟩, ⟨areaIndex (0,1,8),true,(124173/1000000)⟩, ⟨areaIndex (0,1,8),false,(49529/125000)⟩,
   ⟨areaIndex (0,1,9),true,(383823/1000000)⟩, ⟨areaIndex (0,1,9),false,(5291892301/7812500000)⟩, ⟨areaIndex (0,2,3),true,(223721/500000)⟩,
   ⟨areaIndex (0,2,3),false,(26937446959/31250000000)⟩, ⟨areaIndex (0,2,4),true,(80197/200000)⟩, ⟨areaIndex (0,2,4),false,(8189092379/10000000000)⟩,
   ⟨areaIndex (0,2,5),true,(94537/500000)⟩, ⟨areaIndex (0,2,5),false,(1800855729/2500000000)⟩, ⟨areaIndex (0,2,7),true,(188279/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(490663/1000000)⟩, ⟨areaIndex (0,2,8),true,(6257/40000)⟩, ⟨areaIndex (0,2,8),false,(280889/500000)⟩,
   ⟨areaIndex (0,2,9),true,(385013/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(333507/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(754960534197/1000000000000)⟩, ⟨areaIndex (0,3,5),true,(349401/1000000)⟩, ⟨areaIndex (0,3,5),false,(8709/10000)⟩,
   ⟨areaIndex (0,3,7),true,(166163/1000000)⟩, ⟨areaIndex (0,3,7),false,(17621/40000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),false,(477769/1000000)⟩, ⟨areaIndex (0,3,9),true,(22103/125000)⟩, ⟨areaIndex (0,3,9),false,(537913/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(6649260537/10000000000)⟩, ⟨areaIndex (0,4,7),true,(164237/500000)⟩,
   ⟨areaIndex (0,4,7),false,(135363/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(83751/200000)⟩,
   ⟨areaIndex (0,4,9),true,(366059/1000000)⟩, ⟨areaIndex (0,4,9),false,(812654435139/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(14623/50000)⟩,
   ⟨areaIndex (0,5,7),false,(5439/8000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(470973/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(176021/500000)⟩, ⟨areaIndex (0,5,9),false,(8709/10000)⟩, ⟨areaIndex (0,7,8),true,(3327/31250)⟩,
   ⟨areaIndex (0,7,8),false,(52101/125000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(143219/500000)⟩,
   ⟨areaIndex (0,8,9),true,(58703/500000)⟩, ⟨areaIndex (0,8,9),false,(1251/2500)⟩, ⟨areaIndex (1,2,3),true,(13463/40000)⟩,
   ⟨areaIndex (1,2,3),false,(326673283/500000000)⟩, ⟨areaIndex (1,2,4),true,(63717/250000)⟩, ⟨areaIndex (1,2,4),false,(360169/500000)⟩,
   ⟨areaIndex (1,2,5),true,(13463/40000)⟩, ⟨areaIndex (1,2,5),false,(360169/500000)⟩, ⟨areaIndex (1,2,7),true,(150579/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(441707/1000000)⟩, ⟨areaIndex (1,2,8),true,(178587/1000000)⟩, ⟨areaIndex (1,2,8),false,(138401/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(8136577879/15625000000)⟩, ⟨areaIndex (1,3,4),true,(270086603/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(810739428483/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(151695337323/250000000000)⟩, ⟨areaIndex (1,3,5),false,(495034451/500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(36809/125000)⟩, ⟨areaIndex (1,3,8),true,(221099/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(587873/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),false,(240235711191/500000000000)⟩,
   ⟨areaIndex (1,4,5),true,(315859/1000000)⟩, ⟨areaIndex (1,4,5),false,(763493/1000000)⟩, ⟨areaIndex (1,4,7),true,(192901/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(568967/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(51661/125000)⟩,
   ⟨areaIndex (1,4,9),true,(203489/500000)⟩, ⟨areaIndex (1,4,9),false,(843048802221/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(370949/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(691173/1000000)⟩, ⟨areaIndex (1,5,8),true,(64931/500000)⟩, ⟨areaIndex (1,5,8),false,(227913/500000)⟩,
   ⟨areaIndex (1,5,9),true,(139781/200000)⟩, ⟨areaIndex (1,5,9),false,(15162670013/15625000000)⟩, ⟨areaIndex (1,7,8),true,(142347/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(435319/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(36809/125000)⟩,
   ⟨areaIndex (1,8,9),true,(343507/1000000)⟩, ⟨areaIndex (1,8,9),false,(680103/1000000)⟩, ⟨areaIndex (2,3,4),true,(87323/250000)⟩,
   ⟨areaIndex (2,3,4),false,(16561/25000)⟩, ⟨areaIndex (2,3,5),true,(92889/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(89577/250000)⟩, ⟨areaIndex (2,3,8),true,(388257/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(650599/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(8778202247/31250000000)⟩,
   ⟨areaIndex (2,4,5),true,(8439/25000)⟩, ⟨areaIndex (2,4,5),false,(162677/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(96901/250000)⟩, ⟨areaIndex (2,4,8),true,(3789/25000)⟩, ⟨areaIndex (2,4,8),false,(104493/250000)⟩,
   ⟨areaIndex (2,4,9),true,(317811/1000000)⟩, ⟨areaIndex (2,4,9),false,(21629895599/31250000000)⟩, ⟨areaIndex (2,5,7),true,(312781/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(557199/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(40273/125000)⟩,
   ⟨areaIndex (2,5,9),true,(139781/200000)⟩, ⟨areaIndex (2,5,9),false,(847274971/976562500)⟩, ⟨areaIndex (2,7,8),true,(1981/15625)⟩,
   ⟨areaIndex (2,7,8),false,(371199/1000000)⟩, ⟨areaIndex (2,7,9),true,(51867/500000)⟩, ⟨areaIndex (2,7,9),false,(43269153681/125000000000)⟩,
   ⟨areaIndex (2,8,9),true,(32957/100000)⟩, ⟨areaIndex (2,8,9),false,(614313/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(32111/125000)⟩, ⟨areaIndex (3,4,7),true,(163293/1000000)⟩, ⟨areaIndex (3,4,7),false,(392413/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(147509/1000000)⟩, ⟨areaIndex (3,4,8),false,(420913/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(423083876161/1000000000000)⟩, ⟨areaIndex (3,5,7),true,(235911/1000000)⟩, ⟨areaIndex (3,5,7),false,(501219/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(32681/200000)⟩, ⟨areaIndex (3,5,8),false,(425743/1000000)⟩, ⟨areaIndex (3,5,9),true,(117379/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(244499/500000)⟩, ⟨areaIndex (3,7,8),true,(143269/1000000)⟩, ⟨areaIndex (3,7,8),false,(6143/20000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(266241/1000000)⟩, ⟨areaIndex (3,8,9),true,(6623/50000)⟩,
   ⟨areaIndex (3,8,9),false,(401369/1000000)⟩, ⟨areaIndex (4,5,7),true,(79767/500000)⟩, ⟨areaIndex (4,5,7),false,(224089/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(331781/1000000)⟩, ⟨areaIndex (4,5,9),true,(57673/500000)⟩,
   ⟨areaIndex (4,5,9),false,(143674294539/250000000000)⟩, ⟨areaIndex (4,7,8),true,(115677/1000000)⟩, ⟨areaIndex (4,7,8),false,(360099/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(121077/1000000)⟩, ⟨areaIndex (4,7,9),false,(8187/20000)⟩, ⟨areaIndex (4,8,9),true,(77831/500000)⟩,
   ⟨areaIndex (4,8,9),false,(56137/100000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(237359/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(149707/1000000)⟩, ⟨areaIndex (5,7,9),false,(438973/1000000)⟩, ⟨areaIndex (5,8,9),true,(70819/500000)⟩,
   ⟨areaIndex (5,8,9),false,(197609/500000)⟩, ⟨areaIndex (7,8,9),true,(19811/200000)⟩, ⟨areaIndex (7,8,9),false,(3347/12500)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage0
