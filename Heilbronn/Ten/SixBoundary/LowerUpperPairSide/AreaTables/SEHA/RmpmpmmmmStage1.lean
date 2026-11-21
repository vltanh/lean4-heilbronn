module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((27951/125000),(519651/1000000)), ((127789/1000000),(274739/1000000)), ((270719/500000),(375011/500000)), ((409359/500000),(907/1000)), ((127789/1000000),(274739/1000000)), ((409359/500000),(187751/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((299393/500000),(201149/250000)), ((521047/1000000),(725953/1000000)), ((16793/50000),(50759/100000)), ((67171/125000),(360907/500000)), ((104789/125000),(1)), ((146167/1000000),(8807/40000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(115841457929/250000000000)⟩, ⟨areaIndex (4,5,9),false,(366057989189/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(19149185061/25000000000)⟩,
   ⟨areaIndex (3,4,9),false,(678643895763/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(90641/500000)⟩, ⟨areaIndex (2,5,9),false,(13742212049/25000000000)⟩,
   ⟨areaIndex (2,4,9),false,(21985486743/40000000000)⟩, ⟨areaIndex (2,4,7),false,(563447732497/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(174444551073/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(92156163631/100000000000)⟩, ⟨areaIndex (2,3,4),false,(833741643/1000000000)⟩, ⟨areaIndex (1,4,5),false,(274739/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(462365899/976562500)⟩, ⟨areaIndex (1,3,5),false,(186939412061/200000000000)⟩, ⟨areaIndex (1,3,4),false,(872211/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(715147/1000000)⟩, ⟨areaIndex (0,3,4),false,(70034348821/100000000000)⟩, ⟨areaIndex (0,1,4),false,(274739/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(12113/125000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(90956538947/500000000000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(30624586601/200000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(409359/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(501565134827/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(563573/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(301723018739/1000000000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(409359/500000)⟩, ⟨areaIndex (1,3,4),true,(725261/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(109175635941/500000000000)⟩, ⟨areaIndex (1,2,4),true,(266699/1000000)⟩, ⟨areaIndex (1,2,3),true,(109175635941/500000000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(5022232131/50000000000)⟩, ⟨areaIndex (0,4,9),true,(110238017363/250000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(6279010679/12500000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(29493811717/100000000000)⟩, ⟨areaIndex (0,2,5),true,(80963119173/500000000000)⟩,
   ⟨areaIndex (0,2,4),true,(326484883501/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(27291158409/50000000000)⟩, ⟨areaIndex (0,1,9),true,(166177206797/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(171902772259/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (115841457929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (366057989189/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (19149185061/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (678643895763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (90641/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (13742212049/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (21985486743/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (563447732497/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (174444551073/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (92156163631/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (833741643/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (274739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (462365899/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (186939412061/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (872211/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (715147/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (70034348821/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (274739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,8) true true
      [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10])] (12113/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (90956538947/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (30624586601/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (409359/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (501565134827/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (563573/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false true
      [((1),[13]), ((-1),[1, 13]), ((-1),[3, 12]), ((1),[1, 3])] (301723018739/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (409359/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (725261/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (109175635941/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (266699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (109175635941/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (5022232131/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (110238017363/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (6279010679/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (29493811717/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (80963119173/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (326484883501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (27291158409/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (166177206797/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (171902772259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,7) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,1,4,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 4 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 5 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 4 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 1 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 8 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 1 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 1 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 3 4 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (5,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((853833/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((853833/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,4,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (4,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 3 2 4 5 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 3 2 4 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 4 3 5 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 8 0 1 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 3 5 0 2 4 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 3 5 1 2 4 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 7 0 2 4 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 2 3 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 7 0 2 4 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 7 2 3 4 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 9 0 2 3 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 8 2 3 4 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 7 9 1 2 3 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,3,4,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 54, 41],⟨areaIndex (0,1,3),true,(178951/500000)⟩⟩, .regular ⟨.polynomial 1,[50, 49, 21],⟨areaIndex (0,5,7),true,(71611/250000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 33, 36, 34, 12],⟨areaIndex (2,5,8),true,(35641/250000)⟩⟩, .regular ⟨.polynomial 3,[45, 28, 44, 30, 15],⟨areaIndex (3,5,7),true,(179851/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 30, 43, 0, 17],⟨areaIndex (3,7,9),true,(127107/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 31, 13, 9, 14],⟨areaIndex (3,4,9),true,(453999/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 27, 56, 37, 12],⟨areaIndex (0,4,8),true,(32463/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 28, 38, 1, 13],⟨areaIndex (3,4,8),true,(48561/250000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 31, 59, 45, 19],⟨areaIndex (0,5,9),true,(264223/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 32, 14, 13, 11],⟨areaIndex (2,4,5),true,(168119/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 29, 39, 6, 12],⟨areaIndex (2,5,7),true,(340927/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 29, 37, 31, 11],⟨areaIndex (3,5,8),true,(87693/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(87693/500000)⟩, ⟨areaIndex (2,5,7),true,(340927/1000000)⟩, ⟨areaIndex (2,4,5),true,(168119/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(264223/1000000)⟩, ⟨areaIndex (3,4,8),true,(48561/250000)⟩, ⟨areaIndex (0,4,8),true,(32463/250000)⟩,
   ⟨areaIndex (3,4,9),true,(453999/1000000)⟩, ⟨areaIndex (3,7,9),true,(127107/1000000)⟩, ⟨areaIndex (3,5,7),true,(179851/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(35641/250000)⟩, ⟨areaIndex (0,5,7),true,(71611/250000)⟩, ⟨areaIndex (0,1,3),true,(178951/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 30, 49, 33, 13],⟨areaIndex (1,8,9),true,(135303/500000)⟩⟩, .regular ⟨.polynomial 13,[44, 65, 34, 71, 43, 66, 29],⟨areaIndex (2,8,9),true,(88117/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 67, 34, 72, 11, 68, 29],⟨areaIndex (2,7,8),true,(26771/200000)⟩⟩, .regular ⟨.polynomial 15,[35, 67, 33, 69, 34, 68, 30],⟨areaIndex (7,8,9),true,(113699/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 56, 40, 63, 47, 58, 30],⟨areaIndex (2,5,8),true,(32871/200000)⟩⟩, .regular ⟨.polynomial 17,[15, 48, 37, 74, 65, 7, 24],⟨areaIndex (0,5,8),true,(32229/250000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 49, 6, 64, 58, 8, 28],⟨areaIndex (1,5,8),true,(40737/200000)⟩⟩, .regular ⟨.polynomial 19,[66, 43, 61, 50, 64, 11, 28],⟨areaIndex (1,4,8),true,(150679/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 41, 45, 58, 60, 42, 23],⟨areaIndex (1,7,8),true,(128209/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 40, 62, 12, 75, 58, 23],⟨areaIndex (0,1,7),true,(111671/500000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 6, 45, 47, 16, 42, 24],⟨areaIndex (4,7,8),true,(102801/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 77, 64],⟨areaIndex (0,1,3),true,(204671/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(204671/500000)⟩, ⟨areaIndex (4,7,8),true,(102801/1000000)⟩, ⟨areaIndex (0,1,7),true,(111671/500000)⟩,
   ⟨areaIndex (1,7,8),true,(128209/1000000)⟩, ⟨areaIndex (1,4,8),true,(150679/1000000)⟩, ⟨areaIndex (1,5,8),true,(40737/200000)⟩,
   ⟨areaIndex (0,5,8),true,(32229/250000)⟩, ⟨areaIndex (2,5,8),true,(32871/200000)⟩, ⟨areaIndex (7,8,9),true,(113699/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(26771/200000)⟩, ⟨areaIndex (2,8,9),true,(88117/500000)⟩, ⟨areaIndex (1,8,9),true,(135303/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[77, 17, 16],⟨areaIndex (0,3,4),true,(52137/125000)⟩⟩, .regular ⟨.polynomial 25,[78, 7, 13],⟨areaIndex (0,3,5),true,(198651/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 74, 46],⟨areaIndex (0,5,7),true,(78729/250000)⟩⟩, .regular ⟨.polynomial 27,[68, 6, 52],⟨areaIndex (1,3,8),true,(314209/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 7, 5],⟨areaIndex (1,4,7),true,(381689/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 8, 49],⟨areaIndex (1,5,7),true,(212447/500000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 15, 7],⟨areaIndex (2,4,7),true,(41207/125000)⟩⟩, .regular ⟨.polynomial 31,[62, 17, 52],⟨areaIndex (2,4,9),true,(181117/500000)⟩⟩,
   .regular ⟨.polynomial 32,[57, 27, 16],⟨areaIndex (3,8,9),true,(166903/500000)⟩⟩, .regular ⟨.polynomial 33,[53, 51, 17],⟨areaIndex (5,7,9),true,(299699/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (0,1,3),false,(72863/125000)⟩⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (0,3,4),false,(295329/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(295329/500000)⟩, ⟨areaIndex (0,1,3),false,(72863/125000)⟩, ⟨areaIndex (5,7,9),true,(299699/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(166903/500000)⟩, ⟨areaIndex (2,4,9),true,(181117/500000)⟩, ⟨areaIndex (2,4,7),true,(41207/125000)⟩,
   ⟨areaIndex (1,5,7),true,(212447/500000)⟩, ⟨areaIndex (1,4,7),true,(381689/1000000)⟩, ⟨areaIndex (1,3,8),true,(314209/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(78729/250000)⟩, ⟨areaIndex (0,3,5),true,(198651/500000)⟩, ⟨areaIndex (0,3,4),true,(52137/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[59],⟨areaIndex (3,4,9),false,(574833/1000000)⟩⟩, .regular ⟨.polynomial 36,[65],⟨areaIndex (3,5,9),false,(760833/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[64],⟨areaIndex (3,4,5),false,(159833/1000000)⟩⟩, .regular ⟨.polynomial 37,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[30],⟨areaIndex (2,3,4),false,(831881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 82, 95, 19, 58, 5],⟨areaIndex (0,4,7),false,(223009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[7, 83, 96, 20, 103, 55],⟨areaIndex (1,5,7),false,(124321/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[8, 84, 97, 21, 100, 89, 2],⟨areaIndex (2,4,7),false,(94359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[9, 85, 98, 22, 100, 89, 4],⟨areaIndex (2,5,7),false,(34807/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 86, 99, 23, 20, 88],⟨areaIndex (3,4,7),true,(91129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 87, 100, 24, 20, 88],⟨areaIndex (3,5,7),true,(194011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[12, 88, 101, 25, 38, 84, 9],⟨areaIndex (5,7,9),false,(395879/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(395879/1000000)⟩, ⟨areaIndex (3,5,7),true,(194011/1000000)⟩, ⟨areaIndex (3,4,7),true,(91129/500000)⟩,
   ⟨areaIndex (2,5,7),false,(34807/62500)⟩, ⟨areaIndex (2,4,7),false,(94359/200000)⟩, ⟨areaIndex (1,5,7),false,(124321/200000)⟩,
   ⟨areaIndex (0,4,7),false,(223009/500000)⟩, ⟨areaIndex (2,3,4),false,(831881/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,4,5),false,(159833/1000000)⟩, ⟨areaIndex (3,5,9),false,(760833/1000000)⟩, ⟨areaIndex (3,4,9),false,(574833/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[6, 25, 96, 41, 26, 19],⟨areaIndex (1,7,8),true,(131063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,7, false⟩,[7, 26, 97, 42, 104, 18],⟨areaIndex (2,7,8),true,(34179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[64, 4, 21, 91, 94, 83, 18],⟨areaIndex (2,7,9),true,(121707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[65, 43, 31, 23, 95, 84, 19],⟨areaIndex (2,8,9),true,(18999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[66, 44, 32, 24, 63, 13],⟨areaIndex (4,5,8),false,(38979/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[66, 6, 23, 94, 100, 88],⟨areaIndex (2,3,7),true,(63391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[67, 7, 24, 95, 93, 80],⟨areaIndex (3,7,9),true,(65839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[67, 80, 6, 96, 97, 43],⟨areaIndex (3,5,7),true,(195267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[12, 33, 6, 87, 112, 107, 29],⟨areaIndex (0,5,8),true,(75881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,9, false⟩,[63, 78, 5, 88, 65, 20],⟨areaIndex (3,8,9),false,(21967/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 78, 8, 41, 93, 2],⟨areaIndex (3,5,8),true,(97173/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[21, 25, 4, 3, 35, 120, 118],⟨areaIndex (0,1,7),true,(23639/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(23639/100000)⟩, ⟨areaIndex (3,5,8),true,(97173/500000)⟩, ⟨areaIndex (3,8,9),false,(21967/50000)⟩,
   ⟨areaIndex (0,5,8),true,(75881/500000)⟩, ⟨areaIndex (3,5,7),true,(195267/1000000)⟩, ⟨areaIndex (3,7,9),true,(65839/500000)⟩,
   ⟨areaIndex (2,3,7),true,(63391/500000)⟩, ⟨areaIndex (4,5,8),false,(38979/250000)⟩, ⟨areaIndex (2,8,9),true,(18999/100000)⟩,
   ⟨areaIndex (2,7,9),true,(121707/1000000)⟩, ⟨areaIndex (2,7,8),true,(34179/250000)⟩, ⟨areaIndex (1,7,8),true,(131063/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[22, 26, 5, 4, 21, 23],⟨areaIndex (3,4,7),false,(276577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[23, 27, 6, 5, 23],⟨areaIndex (3,5,7),false,(20591/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[24, 80, 29, 3, 23, 25],⟨areaIndex (3,4,8),false,(322493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[5, 47, 8, 88, 35, 50],⟨areaIndex (1,7,8),true,(138597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[6, 48, 9, 89, 5, 90],⟨areaIndex (3,5,7),true,(41031/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[7, 49, 10, 90, 93, 89, 88],⟨areaIndex (4,5,7),true,(33093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[67, 84, 87, 90, 112, 111, 110],⟨areaIndex (1,2,8),true,(10561/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[19, 51, 85, 87, 2, 93],⟨areaIndex (3,5,8),true,(211229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[20, 52, 86, 88, 2, 91],⟨areaIndex (4,5,8),true,(96639/1000000)⟩⟩, .regular ⟨.polynomial 39,[94, 46],⟨areaIndex (2,3,4),true,(702651/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 124, 111],⟨areaIndex (0,1,3),true,(42239/100000)⟩⟩, .regular ⟨.polynomial 40,[124, 14, 3],⟨areaIndex (0,3,5),true,(455991/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(455991/1000000)⟩, ⟨areaIndex (0,1,3),true,(42239/100000)⟩, ⟨areaIndex (2,3,4),true,(702651/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(96639/1000000)⟩, ⟨areaIndex (3,5,8),true,(211229/1000000)⟩, ⟨areaIndex (1,2,8),true,(10561/62500)⟩,
   ⟨areaIndex (4,5,7),true,(33093/250000)⟩, ⟨areaIndex (3,5,7),true,(41031/200000)⟩, ⟨areaIndex (1,7,8),true,(138597/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(322493/1000000)⟩, ⟨areaIndex (3,5,7),false,(20591/62500)⟩, ⟨areaIndex (3,4,7),false,(276577/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[15, 120, 92],⟨areaIndex (0,5,7),true,(168881/500000)⟩⟩, .regular ⟨.polynomial 41,[114, 9, 98],⟨areaIndex (1,3,8),true,(324597/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[54, 10, 51],⟨areaIndex (1,4,7),true,(392077/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 25, 100],⟨areaIndex (2,3,8),true,(178249/500000)⟩⟩,
   .regular ⟨.polynomial 44,[107, 26, 53],⟨areaIndex (2,4,7),true,(332517/1000000)⟩⟩, .regular ⟨.polynomial 45,[108, 25, 98],⟨areaIndex (2,4,9),true,(37599/100000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 99, 96],⟨areaIndex (4,5,9),true,(282639/1000000)⟩⟩, .regular ⟨.polynomial 47,[126, 14, 120, 114, 92],⟨areaIndex (2,3,7),true,(25877/200000)⟩⟩,
   .regular ⟨.polynomial 4,[121, 106, 119, 15, 93],⟨areaIndex (3,7,9),true,(5411/40000)⟩⟩, .regular ⟨.polynomial 48,[13, 0, 107, 106, 23],⟨areaIndex (3,5,7),true,(42389/200000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 3, 88, 43, 45],⟨areaIndex (2,4,5),true,(96329/500000)⟩⟩, .regular ⟨.polynomial 50,[144, 118, 11, 128, 96],⟨areaIndex (0,2,5),true,(93991/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(93991/500000)⟩, ⟨areaIndex (2,4,5),true,(96329/500000)⟩, ⟨areaIndex (3,5,7),true,(42389/200000)⟩,
   ⟨areaIndex (3,7,9),true,(5411/40000)⟩, ⟨areaIndex (2,3,7),true,(25877/200000)⟩, ⟨areaIndex (4,5,9),true,(282639/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(37599/100000)⟩, ⟨areaIndex (2,4,7),true,(332517/1000000)⟩, ⟨areaIndex (2,3,8),true,(178249/500000)⟩,
   ⟨areaIndex (1,4,7),true,(392077/1000000)⟩, ⟨areaIndex (1,3,8),true,(324597/1000000)⟩, ⟨areaIndex (0,5,7),true,(168881/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[145, 50, 11, 121, 41],⟨areaIndex (0,5,9),true,(158687/500000)⟩⟩, .regular ⟨.polynomial 52,[127, 103, 122, 17, 47],⟨areaIndex (1,5,8),true,(59831/250000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 104, 7, 106, 38],⟨areaIndex (4,5,8),true,(48747/500000)⟩⟩, .regular ⟨.polynomial 54,[128, 64, 12, 112, 26],⟨areaIndex (1,7,8),true,(41601/250000)⟩⟩,
   .regular ⟨.polynomial 55,[113, 54, 7, 108, 26],⟨areaIndex (7,8,9),true,(24557/200000)⟩⟩, .regular ⟨.polynomial 56,[6, 142, 2, 147, 120, 17, 53],⟨areaIndex (2,5,8),true,(6007/31250)⟩⟩,
   .regular ⟨.polynomial 57,[13, 143, 67, 148, 121, 144, 54],⟨areaIndex (2,7,8),true,(40499/250000)⟩⟩, .regular ⟨.polynomial 13,[122, 143, 112, 149, 13, 144, 55],⟨areaIndex (2,8,9),true,(28029/125000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 123, 112, 22, 117, 9, 48],⟨areaIndex (3,5,8),true,(218261/1000000)⟩⟩, .regular ⟨.polynomial 59,[22, 3, 21, 26, 154, 17, 106],⟨areaIndex (0,2,8),true,(204771/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[151, 1, 125, 22, 0, 122, 54],⟨areaIndex (0,4,8),true,(146317/1000000)⟩⟩, .regular ⟨.polynomial 61,[141, 2, 126, 137, 28, 123, 55],⟨areaIndex (1,4,8),true,(41363/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(41363/250000)⟩, ⟨areaIndex (0,4,8),true,(146317/1000000)⟩, ⟨areaIndex (0,2,8),true,(204771/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(218261/1000000)⟩, ⟨areaIndex (2,8,9),true,(28029/125000)⟩, ⟨areaIndex (2,7,8),true,(40499/250000)⟩,
   ⟨areaIndex (2,5,8),true,(6007/31250)⟩, ⟨areaIndex (7,8,9),true,(24557/200000)⟩, ⟨areaIndex (1,7,8),true,(41601/250000)⟩,
   ⟨areaIndex (4,5,8),true,(48747/500000)⟩, ⟨areaIndex (1,5,8),true,(59831/250000)⟩, ⟨areaIndex (0,5,9),true,(158687/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[153, 121, 127, 150, 1, 16, 35],⟨areaIndex (0,2,8),true,(209501/1000000)⟩⟩, .regular ⟨.polynomial 63,[132, 118, 123, 128, 105, 44, 34],⟨areaIndex (2,5,9),true,(267557/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[155, 118, 129, 25, 1, 32, 53],⟨areaIndex (0,4,8),true,(2009/12500)⟩⟩, .regular ⟨.polynomial 65,[29, 119, 130, 17, 23, 33, 54],⟨areaIndex (3,4,8),true,(118733/500000)⟩⟩,
   .regular ⟨.polynomial 21,[29, 66, 141, 15, 154, 137, 62],⟨areaIndex (0,1,7),true,(53297/200000)⟩⟩, .regular ⟨.polynomial 66,[159, 67, 21, 16, 155, 3, 63],⟨areaIndex (0,2,7),true,(301681/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[32, 122, 130, 11, 19, 127, 62],⟨areaIndex (4,7,8),true,(108411/1000000)⟩⟩, .regular ⟨.polynomial 68,[150, 69, 145, 52, 148, 22, 63],⟨areaIndex (1,7,9),true,(13411/62500)⟩⟩,
   .regular ⟨.polynomial 23,[3, 158, 145],⟨areaIndex (0,1,3),true,(90497/200000)⟩⟩, .regular ⟨.polynomial 24,[158, 6, 5],⟨areaIndex (0,3,4),true,(245593/500000)⟩⟩,
   .regular ⟨.polynomial 69,[32, 10, 6],⟨areaIndex (1,3,4),true,(145503/200000)⟩⟩, .regular ⟨.polynomial 28,[11, 19, 4],⟨areaIndex (1,4,7),true,(440267/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(440267/1000000)⟩, ⟨areaIndex (1,3,4),true,(145503/200000)⟩, ⟨areaIndex (0,3,4),true,(245593/500000)⟩,
   ⟨areaIndex (0,1,3),true,(90497/200000)⟩, ⟨areaIndex (1,7,9),true,(13411/62500)⟩, ⟨areaIndex (4,7,8),true,(108411/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(301681/1000000)⟩, ⟨areaIndex (0,1,7),true,(53297/200000)⟩, ⟨areaIndex (3,4,8),true,(118733/500000)⟩,
   ⟨areaIndex (0,4,8),true,(2009/12500)⟩, ⟨areaIndex (2,5,9),true,(267557/1000000)⟩, ⟨areaIndex (0,2,8),true,(209501/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[139, 17, 5],⟨areaIndex (2,4,7),true,(363407/1000000)⟩⟩, .regular ⟨.polynomial 33,[129, 127, 20],⟨areaIndex (5,7,9),true,(61757/200000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (0,1,3),false,(254407/500000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (0,3,4),false,(109503/200000)⟩⟩,
   .regular ⟨.polynomial 70,[5],⟨areaIndex (0,1,4),false,(54497/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 154, 167, 12, 0, 1],⟨areaIndex (0,4,7),false,(99293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[3, 155, 168, 13, 175, 127],⟨areaIndex (1,5,7),false,(115203/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 156, 169, 14, 31, 160, 75],⟨areaIndex (2,5,7),false,(125293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[5, 157, 170, 15, 31, 153, 78],⟨areaIndex (5,7,9),false,(166511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, false⟩,[3, 14, 165, 18, 16, 9],⟨areaIndex (1,7,8),true,(175829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,7, false⟩,[4, 15, 166, 19, 16, 9],⟨areaIndex (2,7,8),true,(167439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[4, 139, 1, 33, 164, 3],⟨areaIndex (2,5,8),false,(232019/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(232019/1000000)⟩, ⟨areaIndex (2,7,8),true,(167439/1000000)⟩, ⟨areaIndex (1,7,8),true,(175829/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(166511/500000)⟩, ⟨areaIndex (2,5,7),false,(125293/250000)⟩, ⟨areaIndex (1,5,7),false,(115203/200000)⟩,
   ⟨areaIndex (0,4,7),false,(99293/250000)⟩, ⟨areaIndex (0,1,4),false,(54497/200000)⟩, ⟨areaIndex (0,3,4),false,(109503/200000)⟩,
   ⟨areaIndex (0,1,3),false,(254407/500000)⟩, ⟨areaIndex (5,7,9),true,(61757/200000)⟩, ⟨areaIndex (2,4,7),true,(363407/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,7,9, true⟩,[5, 140, 2, 34, 16, 10],⟨areaIndex (7,8,9),true,(128901/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(128901/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def zeroTest : BaryTest := ⟨(5,9,7), 8,2,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (5,7,9),false,(166511/500000)⟩, ⟨areaIndex (7,8,9),true,(128901/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(232019/1000000)⟩, ⟨areaIndex (2,7,8),true,(167439/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(28029/125000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state10.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-1156752791/166511000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmmmStage1
