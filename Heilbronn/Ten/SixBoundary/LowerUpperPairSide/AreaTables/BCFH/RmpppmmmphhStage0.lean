module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121629/1000000),(57029/100000)), ((105877/1000000),(255161/500000)), ((61877/100000),(869989/1000000)), ((8321/20000),(836553/1000000)), ((61877/100000),(869989/1000000)), ((1533549/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((154479/500000),(715367/1000000)), ((214629/1000000),(76597/125000)), ((437631/1000000),(26349/40000)), ((134013/200000),(893163/1000000)), ((785181/1000000),(1)), ((121631/1000000),(523819/1000000))]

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
  [⟨areaIndex (3,4,5),false,(1076703914061/2000000000000)⟩, ⟨areaIndex (2,5,8),false,(615050137239/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(216179/500000)⟩,
   ⟨areaIndex (2,4,5),false,(869989/1000000)⟩, ⟨areaIndex (2,3,5),false,(89886389981/100000000000)⟩, ⟨areaIndex (2,3,4),false,(38123/100000)⟩,
   ⟨areaIndex (1,5,9),false,(949583384263/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(982694721981/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(13614677347/20000000000)⟩,
   ⟨areaIndex (1,2,4),false,(47757/62500)⟩, ⟨areaIndex (0,5,9),false,(878371/1000000)⟩, ⟨areaIndex (0,4,9),false,(43918488123/50000000000)⟩,
   ⟨areaIndex (0,4,5),false,(764173107919/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(751346156151/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(764173107919/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(869989/1000000)⟩, ⟨areaIndex (0,2,3),false,(801935881107/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(353084933343/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(35002441583/200000000000)⟩, ⟨areaIndex (2,3,5),true,(923296085939/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(130011/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(26925791093/100000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(998300547257/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(587792071711/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(339779344241/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(15565717987/50000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(61877/100000)⟩, ⟨areaIndex (0,2,3),true,(30380788217/100000000000)⟩,
   ⟨areaIndex (0,1,8),true,(111295379271/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(168259662697/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (1076703914061/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (615050137239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (216179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (869989/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (89886389981/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (38123/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (949583384263/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (982694721981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (13614677347/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (47757/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878371/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (43918488123/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (764173107919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (751346156151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (764173107919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (869989/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (801935881107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (353084933343/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (35002441583/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (923296085939/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (130011/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (26925791093/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (998300547257/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (587792071711/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (339779344241/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (15565717987/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (61877/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30380788217/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (111295379271/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (168259662697/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 7 2 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 4 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 5 8 2 3 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (4,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (4,5,8,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (0,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 7 0 2 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 7 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 39, 41, 40, 8],⟨areaIndex (1,5,7),true,(29699/200000)⟩⟩, .regular ⟨.polynomial 1,[36, 28, 33, 32, 5],⟨areaIndex (2,4,9),true,(56079/500000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 28, 35, 31, 3],⟨areaIndex (2,3,7),true,(96267/1000000)⟩⟩, .regular ⟨.polynomial 3,[34, 29, 33, 32, 4],⟨areaIndex (2,4,7),true,(119/1000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 25, 54, 35, 16],⟨areaIndex (2,4,8),true,(39941/250000)⟩⟩, .regular ⟨.polynomial 5,[58, 26, 55, 33, 7],⟨areaIndex (0,5,8),true,(1984/15625)⟩⟩,
   .regular ⟨.polynomial 6,[41, 54, 31, 60, 37, 58, 10],⟨areaIndex (0,4,7),true,(114121/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 45, 33, 47, 35, 46, 16],⟨areaIndex (5,7,8),true,(106027/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 36, 6, 30, 40, 29, 13],⟨areaIndex (5,8,9),true,(29527/250000)⟩⟩, .regular ⟨.polynomial 9,[59, 3, 30],⟨areaIndex (0,4,5),true,(19561/62500)⟩⟩,
   .regular ⟨.polynomial 10,[55, 49, 6],⟨areaIndex (1,2,4),true,(61/200)⟩⟩, .regular ⟨.polynomial 11,[40, 37, 3],⟨areaIndex (2,5,8),true,(292027/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(292027/1000000)⟩, ⟨areaIndex (1,2,4),true,(61/200)⟩, ⟨areaIndex (0,4,5),true,(19561/62500)⟩,
   ⟨areaIndex (5,8,9),true,(29527/250000)⟩, ⟨areaIndex (5,7,8),true,(106027/1000000)⟩, ⟨areaIndex (0,4,7),true,(114121/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1984/15625)⟩, ⟨areaIndex (2,4,8),true,(39941/250000)⟩, ⟨areaIndex (2,4,7),true,(119/1000)⟩,
   ⟨areaIndex (2,3,7),true,(96267/1000000)⟩, ⟨areaIndex (2,4,9),true,(56079/500000)⟩, ⟨areaIndex (1,5,7),true,(29699/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 32, 4],⟨areaIndex (4,5,7),true,(292027/1000000)⟩⟩, .regular ⟨.polynomial 13,[34, 32, 4],⟨areaIndex (4,5,9),true,(76027/250000)⟩⟩,
   .regular ⟨.polynomial 14,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 15,[42],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .support 16 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 16] ⟨areaIndex (3,5,7),true,(34587/250000)⟩, .regular ⟨.polynomial 17,[7],⟨areaIndex (0,2,5),true,(19561/62500)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[37, 61, 72, 78, 14, 57, 42],⟨areaIndex (5,7,8),true,(120687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[37, 18, 73, 75, 11, 52, 46],⟨areaIndex (4,5,7),true,(66241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[38, 19, 74, 76, 72, 17, 46],⟨areaIndex (4,7,8),true,(50371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[38, 19, 16, 77, 74, 55, 46],⟨areaIndex (3,7,9),true,(118441/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(118441/1000000)⟩, ⟨areaIndex (4,7,8),true,(50371/500000)⟩, ⟨areaIndex (4,5,7),true,(66241/200000)⟩,
   ⟨areaIndex (5,7,8),true,(120687/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(19561/62500)⟩, ⟨areaIndex (3,5,7),true,(34587/250000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(76027/250000)⟩, ⟨areaIndex (4,5,7),true,(292027/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[37, 50, 71, 78, 73, 22, 43],⟨areaIndex (4,7,9),true,(125917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[37, 46, 19, 75, 40, 39],⟨areaIndex (0,2,8),false,(375617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[38, 47, 20, 76, 84, 65, 25],⟨areaIndex (1,7,8),true,(99753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[39, 48, 21, 77, 83, 62, 61],⟨areaIndex (2,3,8),true,(95761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[39, 3, 74, 21, 90, 17, 72],⟨areaIndex (1,2,7),true,(57723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[38, 25, 68, 0, 86, 82, 79],⟨areaIndex (0,7,8),true,(6121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[37, 13, 29, 71, 74, 62, 57],⟨areaIndex (2,7,9),true,(55301/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[37, 49, 67, 30, 74, 56, 54],⟨areaIndex (3,4,7),true,(16179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 15, 61, 29, 94, 93, 91],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[36, 54, 21, 28, 15, 23],⟨areaIndex (0,5,8),true,(8657/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[35, 13, 60, 63, 68, 6],⟨areaIndex (2,3,7),true,(24691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[36, 14, 61, 64, 66, 30],⟨areaIndex (2,4,7),true,(25819/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(25819/200000)⟩, ⟨areaIndex (2,3,7),true,(24691/250000)⟩, ⟨areaIndex (0,5,8),true,(8657/62500)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (3,4,7),true,(16179/125000)⟩, ⟨areaIndex (2,7,9),true,(55301/500000)⟩,
   ⟨areaIndex (0,7,8),true,(6121/50000)⟩, ⟨areaIndex (1,2,7),true,(57723/500000)⟩, ⟨areaIndex (2,3,8),true,(95761/500000)⟩,
   ⟨areaIndex (1,7,8),true,(99753/1000000)⟩, ⟨areaIndex (0,2,8),false,(375617/500000)⟩, ⟨areaIndex (4,7,9),true,(125917/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[37, 15, 62, 65, 34, 22, 55],⟨areaIndex (4,7,9),true,(3217/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[37, 58, 59, 61, 98, 97, 96],⟨areaIndex (0,1,8),true,(34533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[38, 59, 60, 62, 94, 93, 20],⟨areaIndex (0,2,8),true,(359801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[39, 60, 61, 63, 15, 2, 57],⟨areaIndex (7,8,9),true,(51779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[24, 31, 59, 61, 51, 50],⟨areaIndex (0,8,9),false,(47817/62500)⟩⟩, .regular ⟨.polynomial 20,[67, 18],⟨areaIndex (2,4,5),true,(43787/62500)⟩⟩,
   .regular ⟨.polynomial 21,[9, 94, 83],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 22,[95, 89, 19],⟨areaIndex (0,3,9),true,(304441/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[94, 10, 65],⟨areaIndex (0,4,5),true,(10141/31250)⟩⟩, .regular ⟨.polynomial 24,[16, 18, 71],⟨areaIndex (1,2,8),true,(308199/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[87, 85, 14],⟨areaIndex (1,3,4),true,(39429/125000)⟩⟩, .regular ⟨.polynomial 26,[76, 73, 26],⟨areaIndex (2,5,8),true,(306687/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(306687/1000000)⟩, ⟨areaIndex (1,3,4),true,(39429/125000)⟩, ⟨areaIndex (1,2,8),true,(308199/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(10141/31250)⟩, ⟨areaIndex (0,3,9),true,(304441/1000000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(43787/62500)⟩, ⟨areaIndex (0,8,9),false,(47817/62500)⟩, ⟨areaIndex (7,8,9),true,(51779/500000)⟩,
   ⟨areaIndex (0,2,8),true,(359801/1000000)⟩, ⟨areaIndex (0,1,8),true,(34533/250000)⟩, ⟨areaIndex (4,7,9),true,(3217/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[77, 17, 66],⟨areaIndex (2,5,9),true,(148301/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 89, 108, 2, 56],⟨areaIndex (0,1,4),true,(183753/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[105, 79, 32, 14, 53],⟨areaIndex (0,2,7),true,(56293/500000)⟩⟩, .regular ⟨.polynomial 1,[86, 2, 83, 9, 32],⟨areaIndex (2,4,9),true,(143851/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 78, 47, 81, 53],⟨areaIndex (2,4,7),true,(32523/250000)⟩⟩, .regular ⟨.polynomial 30,[87, 76, 85, 78, 33],⟨areaIndex (3,5,9),true,(112549/500000)⟩⟩,
   .regular ⟨.polynomial 31,[109, 79, 9, 89, 57],⟨areaIndex (0,3,4),true,(24693/100000)⟩⟩, .regular ⟨.polynomial 4,[110, 76, 105, 13, 67],⟨areaIndex (2,4,8),true,(80283/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 79, 4, 81, 40],⟨areaIndex (2,3,4),true,(9127/62500)⟩⟩, .regular ⟨.polynomial 33,[39, 78, 12, 9, 60],⟨areaIndex (0,5,8),true,(36963/250000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 25, 13, 29, 40, 97, 73],⟨areaIndex (1,5,7),true,(17073/100000)⟩⟩, .regular ⟨.polynomial 35,[82, 30, 7, 100, 91, 98, 39],⟨areaIndex (1,7,9),true,(10707/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(10707/100000)⟩, ⟨areaIndex (1,5,7),true,(17073/100000)⟩, ⟨areaIndex (0,5,8),true,(36963/250000)⟩,
   ⟨areaIndex (2,3,4),true,(9127/62500)⟩, ⟨areaIndex (2,4,8),true,(80283/500000)⟩, ⟨areaIndex (0,3,4),true,(24693/100000)⟩,
   ⟨areaIndex (3,5,9),true,(112549/500000)⟩, ⟨areaIndex (2,4,7),true,(32523/250000)⟩, ⟨areaIndex (2,4,9),true,(143851/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(56293/500000)⟩, ⟨areaIndex (0,1,4),true,(183753/1000000)⟩, ⟨areaIndex (2,5,9),true,(148301/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[5, 89, 28, 42, 112, 18, 41],⟨areaIndex (0,4,7),true,(178403/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 5, 12, 85, 93, 82, 42],⟨areaIndex (4,8,9),true,(50191/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 80, 85, 91, 94, 40, 47],⟨areaIndex (3,5,7),true,(173307/1000000)⟩⟩, .regular ⟨.polynomial 8,[86, 15, 11, 85, 95, 84, 43],⟨areaIndex (5,8,9),true,(20649/125000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 82, 89, 33, 22, 40, 45],⟨areaIndex (4,7,9),true,(176723/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 117, 30],⟨areaIndex (0,2,3),true,(6087/20000)⟩⟩,
   .regular ⟨.polynomial 9,[116, 8, 87],⟨areaIndex (0,4,5),true,(83463/250000)⟩⟩, .regular ⟨.polynomial 14,[25],⟨areaIndex (2,4,9),false,(18713/62500)⟩⟩,
   .regular ⟨.polynomial 15,[19],⟨areaIndex (4,5,9),false,(351699/500000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(83463/250000)⟩⟩,
   .regular ⟨.polynomial 19,[13],⟨areaIndex (2,4,5),false,(53373/62500)⟩⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (2,3,4),false,(18713/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(18713/62500)⟩, ⟨areaIndex (2,4,5),false,(53373/62500)⟩, ⟨areaIndex (0,2,5),true,(83463/250000)⟩,
   ⟨areaIndex (4,5,9),false,(351699/500000)⟩, ⟨areaIndex (2,4,9),false,(18713/62500)⟩, ⟨areaIndex (0,4,5),true,(83463/250000)⟩,
   ⟨areaIndex (0,2,3),true,(6087/20000)⟩, ⟨areaIndex (4,7,9),true,(176723/1000000)⟩, ⟨areaIndex (5,8,9),true,(20649/125000)⟩,
   ⟨areaIndex (3,5,7),true,(173307/1000000)⟩, ⟨areaIndex (4,8,9),true,(50191/500000)⟩, ⟨areaIndex (0,4,7),true,(178403/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[88, 37, 124, 21, 5, 30, 97],⟨areaIndex (4,5,7),true,(334647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[89, 38, 125, 22, 123, 17, 97],⟨areaIndex (4,7,8),true,(20167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[90, 39, 126, 23, 16, 26, 96],⟨areaIndex (5,7,8),true,(15567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[90, 22, 14, 24, 31, 107, 98],⟨areaIndex (3,7,9),true,(124617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[88, 97, 18, 126, 43, 115, 17],⟨areaIndex (1,7,8),true,(105379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[89, 98, 19, 127, 11, 20, 111],⟨areaIndex (2,3,8),true,(203709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[90, 99, 20, 128, 34, 101, 24],⟨areaIndex (3,8,9),true,(16851/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 39, 125, 49, 141, 33, 123],⟨areaIndex (1,2,7),true,(59579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[89, 27, 119, 0, 42, 41, 130],⟨areaIndex (0,7,8),true,(33289/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[88, 18, 22, 122, 125, 113, 32],⟨areaIndex (2,7,9),true,(28067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[88, 100, 22, 23, 35, 107, 105],⟨areaIndex (3,4,7),true,(33939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 20, 112, 48, 145, 40, 142],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,4,7),true,(33939/250000)⟩, ⟨areaIndex (2,7,9),true,(28067/250000)⟩,
   ⟨areaIndex (0,7,8),true,(33289/250000)⟩, ⟨areaIndex (1,2,7),true,(59579/500000)⟩, ⟨areaIndex (3,8,9),true,(16851/125000)⟩,
   ⟨areaIndex (2,3,8),true,(203709/1000000)⟩, ⟨areaIndex (1,7,8),true,(105379/1000000)⟩, ⟨areaIndex (3,7,9),true,(124617/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(15567/125000)⟩, ⟨areaIndex (4,7,8),true,(20167/200000)⟩, ⟨areaIndex (4,5,7),true,(334647/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 105, 36, 28, 14, 17],⟨areaIndex (0,5,8),true,(78127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 106, 37, 29, 14],⟨areaIndex (2,5,8),false,(300201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 11, 112, 115, 120, 8],⟨areaIndex (2,3,7),true,(103061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 12, 113, 116, 45, 31],⟨areaIndex (2,4,7),true,(13339/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[88, 109, 110, 112, 45, 38, 147],⟨areaIndex (0,1,8),true,(144953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[89, 110, 111, 113, 23, 144, 19],⟨areaIndex (0,2,8),true,(181881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[90, 111, 112, 114, 14, 25, 108],⟨areaIndex (7,8,9),true,(28231/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 27, 29, 112, 102, 101],⟨areaIndex (0,8,9),false,(762237/1000000)⟩⟩,
   .support 41 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 100] ⟨areaIndex (0,1,4),true,(191477/1000000)⟩, .regular ⟨.polynomial 20,[119, 19],⟨areaIndex (2,4,5),true,(140137/200000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 146, 135],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 22,[147, 141, 19],⟨areaIndex (0,3,9),true,(310617/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(310617/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(140137/200000)⟩,
   ⟨areaIndex (0,1,4),true,(191477/1000000)⟩, ⟨areaIndex (0,8,9),false,(762237/1000000)⟩, ⟨areaIndex (7,8,9),true,(28231/250000)⟩,
   ⟨areaIndex (0,2,8),true,(181881/500000)⟩, ⟨areaIndex (0,1,8),true,(144953/1000000)⟩, ⟨areaIndex (2,4,7),true,(13339/100000)⟩,
   ⟨areaIndex (2,3,7),true,(103061/1000000)⟩, ⟨areaIndex (2,5,8),false,(300201/500000)⟩, ⟨areaIndex (0,5,8),true,(78127/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[146, 11, 117],⟨areaIndex (0,4,5),true,(171127/500000)⟩⟩, .regular ⟨.polynomial 24,[17, 20, 123],⟨areaIndex (1,2,8),true,(317537/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[139, 137, 15],⟨areaIndex (1,3,4),true,(80439/250000)⟩⟩, .regular ⟨.polynomial 26,[128, 125, 24],⟨areaIndex (2,5,8),true,(38817/125000)⟩⟩,
   .regular ⟨.polynomial 27,[129, 18, 118],⟨areaIndex (2,5,9),true,(74567/250000)⟩⟩, .regular ⟨.polynomial 29,[156, 130, 31, 13, 30],⟨areaIndex (0,2,7),true,(119533/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[45, 1, 134, 8, 83],⟨areaIndex (2,4,9),true,(150791/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 129, 47, 132, 17],⟨areaIndex (2,4,7),true,(33351/250000)⟩⟩,
   .regular ⟨.polynomial 30,[138, 127, 136, 129, 32],⟨areaIndex (3,5,9),true,(115027/500000)⟩⟩, .regular ⟨.polynomial 4,[160, 126, 155, 11, 117],⟨areaIndex (2,4,8),true,(160577/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 129, 3, 131, 37],⟨areaIndex (2,3,4),true,(152451/1000000)⟩⟩, .regular ⟨.polynomial 33,[37, 128, 10, 7, 36],⟨areaIndex (0,5,8),true,(80407/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(80407/500000)⟩, ⟨areaIndex (2,3,4),true,(152451/1000000)⟩, ⟨areaIndex (2,4,8),true,(160577/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(115027/500000)⟩, ⟨areaIndex (2,4,7),true,(33351/250000)⟩, ⟨areaIndex (2,4,9),true,(150791/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(119533/1000000)⟩, ⟨areaIndex (2,5,9),true,(74567/250000)⟩, ⟨areaIndex (2,5,8),true,(38817/125000)⟩,
   ⟨areaIndex (1,3,4),true,(80439/250000)⟩, ⟨areaIndex (1,2,8),true,(317537/1000000)⟩, ⟨areaIndex (0,4,5),true,(171127/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[14, 24, 11, 28, 38, 147, 123],⟨areaIndex (1,5,7),true,(179281/1000000)⟩⟩, .regular ⟨.polynomial 35,[132, 29, 6, 150, 141, 148, 37],⟨areaIndex (1,7,9),true,(3523/31250)⟩⟩,
   .regular ⟨.polynomial 37,[5, 4, 9, 134, 142, 131, 91],⟨areaIndex (4,8,9),true,(20341/200000)⟩⟩, .regular ⟨.polynomial 38,[4, 129, 134, 140, 143, 38, 43],⟨areaIndex (3,5,7),true,(36037/200000)⟩⟩,
   .regular ⟨.polynomial 8,[135, 12, 9, 134, 144, 133, 40],⟨areaIndex (5,8,9),true,(172181/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 131, 138, 31, 19, 37, 94],⟨areaIndex (4,7,9),true,(184213/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 166, 27],⟨areaIndex (0,2,3),true,(157797/500000)⟩⟩, .regular ⟨.polynomial 9,[165, 7, 136],⟨areaIndex (0,4,5),true,(173407/500000)⟩⟩,
   .regular ⟨.polynomial 14,[22],⟨areaIndex (2,4,9),false,(59863/200000)⟩⟩, .regular ⟨.polynomial 15,[16],⟨areaIndex (4,5,9),false,(175433/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (0,2,5),true,(173407/500000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(847549/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(847549/1000000)⟩, ⟨areaIndex (0,2,5),true,(173407/500000)⟩, ⟨areaIndex (4,5,9),false,(175433/250000)⟩,
   ⟨areaIndex (2,4,9),false,(59863/200000)⟩, ⟨areaIndex (0,4,5),true,(173407/500000)⟩, ⟨areaIndex (0,2,3),true,(157797/500000)⟩,
   ⟨areaIndex (4,7,9),true,(184213/1000000)⟩, ⟨areaIndex (5,8,9),true,(172181/1000000)⟩, ⟨areaIndex (3,5,7),true,(36037/200000)⟩,
   ⟨areaIndex (4,8,9),true,(20341/200000)⟩, ⟨areaIndex (1,7,9),true,(3523/31250)⟩, ⟨areaIndex (1,5,7),true,(179281/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[26],⟨areaIndex (2,3,4),false,(59863/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[137, 34, 173, 19, 5, 27, 146],⟨areaIndex (4,5,7),true,(336617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[138, 35, 174, 20, 172, 16, 146],⟨areaIndex (4,7,8),true,(25209/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[139, 36, 175, 21, 15, 23, 145],⟨areaIndex (5,7,8),true,(63471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[98, 150, 43, 22, 28, 156, 45],⟨areaIndex (3,7,9),true,(1978/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[137, 146, 17, 175, 41, 164, 16],⟨areaIndex (1,7,8),true,(26699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[138, 147, 18, 176, 11, 19, 160],⟨areaIndex (2,3,8),true,(104967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[139, 148, 19, 177, 31, 150, 22],⟨areaIndex (3,8,9),true,(136163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 37, 174, 47, 190, 30, 172],⟨areaIndex (1,2,7),true,(24079/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[138, 25, 168, 0, 40, 39, 179],⟨areaIndex (0,7,8),true,(8439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[137, 18, 21, 171, 174, 162, 29],⟨areaIndex (2,7,9),true,(56213/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[137, 149, 21, 22, 32, 156, 154],⟨areaIndex (3,4,7),true,(68743/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(68743/500000)⟩, ⟨areaIndex (2,7,9),true,(56213/500000)⟩, ⟨areaIndex (0,7,8),true,(8439/62500)⟩,
   ⟨areaIndex (1,2,7),true,(24079/200000)⟩, ⟨areaIndex (3,8,9),true,(136163/1000000)⟩, ⟨areaIndex (2,3,8),true,(104967/500000)⟩,
   ⟨areaIndex (1,7,8),true,(26699/250000)⟩, ⟨areaIndex (3,7,9),true,(1978/15625)⟩, ⟨areaIndex (5,7,8),true,(63471/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25209/250000)⟩, ⟨areaIndex (4,5,7),true,(336617/1000000)⟩, ⟨areaIndex (2,3,4),false,(59863/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[113, 20, 161, 45, 194, 37, 191],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 154, 33, 27, 14, 17],⟨areaIndex (0,5,8),true,(1321/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 155, 34, 28, 14],⟨areaIndex (2,5,8),false,(148493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 11, 161, 164, 169, 8],⟨areaIndex (2,3,7),true,(105151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 12, 162, 165, 42, 30],⟨areaIndex (2,4,7),true,(2697/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[137, 158, 159, 161, 42, 44, 196],⟨areaIndex (0,1,8),true,(73411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[138, 159, 160, 162, 23, 193, 19],⟨areaIndex (0,2,8),true,(4667/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[139, 160, 161, 163, 14, 25, 157],⟨areaIndex (7,8,9),true,(114559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 27, 29, 161, 151, 150],⟨areaIndex (0,8,9),false,(761961/1000000)⟩⟩, .support 41 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [46, 149] ⟨areaIndex (0,1,4),true,(24179/125000)⟩,
   .regular ⟨.polynomial 20,[168, 19],⟨areaIndex (2,4,5),true,(350343/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 195, 184],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(350343/500000)⟩, ⟨areaIndex (0,1,4),true,(24179/125000)⟩,
   ⟨areaIndex (0,8,9),false,(761961/1000000)⟩, ⟨areaIndex (7,8,9),true,(114559/1000000)⟩, ⟨areaIndex (0,2,8),true,(4667/12500)⟩,
   ⟨areaIndex (0,1,8),true,(73411/500000)⟩, ⟨areaIndex (2,4,7),true,(2697/20000)⟩, ⟨areaIndex (2,3,7),true,(105151/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(148493/250000)⟩, ⟨areaIndex (0,5,8),true,(1321/8000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[196, 190, 19],⟨areaIndex (0,3,9),true,(19537/62500)⟩⟩, .regular ⟨.polynomial 23,[195, 11, 166],⟨areaIndex (0,4,5),true,(2809/8000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 20, 172],⟨areaIndex (1,2,8),true,(320191/1000000)⟩⟩, .regular ⟨.polynomial 25,[188, 186, 15],⟨areaIndex (1,3,4),true,(161743/500000)⟩⟩,
   .regular ⟨.polynomial 26,[177, 174, 24],⟨areaIndex (2,5,8),true,(156471/500000)⟩⟩, .regular ⟨.polynomial 27,[178, 18, 167],⟨areaIndex (2,5,9),true,(149213/500000)⟩⟩,
   .regular ⟨.polynomial 29,[205, 179, 31, 13, 30],⟨areaIndex (0,2,7),true,(30769/250000)⟩⟩, .regular ⟨.polynomial 1,[44, 1, 183, 8, 132],⟨areaIndex (2,4,9),true,(3837/25000)⟩⟩,
   .regular ⟨.polynomial 30,[186, 175, 184, 177, 31],⟨areaIndex (3,5,9),true,(115063/500000)⟩⟩, .regular ⟨.polynomial 31,[208, 178, 7, 46, 33],⟨areaIndex (0,3,4),true,(266847/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[209, 175, 204, 11, 166],⟨areaIndex (2,4,8),true,(80289/500000)⟩⟩, .regular ⟨.polynomial 32,[12, 178, 3, 180, 37],⟨areaIndex (2,3,4),true,(153883/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(153883/1000000)⟩, ⟨areaIndex (2,4,8),true,(80289/500000)⟩, ⟨areaIndex (0,3,4),true,(266847/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(115063/500000)⟩, ⟨areaIndex (2,4,9),true,(3837/25000)⟩, ⟨areaIndex (0,2,7),true,(30769/250000)⟩,
   ⟨areaIndex (2,5,9),true,(149213/500000)⟩, ⟨areaIndex (2,5,8),true,(156471/500000)⟩, ⟨areaIndex (1,3,4),true,(161743/500000)⟩,
   ⟨areaIndex (1,2,8),true,(320191/1000000)⟩, ⟨areaIndex (0,4,5),true,(2809/8000)⟩, ⟨areaIndex (0,3,9),true,(19537/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[37, 177, 10, 7, 36],⟨areaIndex (0,5,8),true,(167701/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 24, 11, 28, 38, 196, 172],⟨areaIndex (1,5,7),true,(91351/500000)⟩⟩,
   .regular ⟨.polynomial 35,[181, 29, 6, 199, 190, 197, 37],⟨areaIndex (1,7,9),true,(113991/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 188, 27, 40, 211, 16, 140],⟨areaIndex (0,4,7),true,(47733/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 5, 10, 184, 192, 181, 141],⟨areaIndex (4,8,9),true,(101741/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 179, 184, 190, 193, 39, 44],⟨areaIndex (3,5,7),true,(90649/500000)⟩⟩,
   .regular ⟨.polynomial 8,[185, 13, 10, 184, 194, 183, 41],⟨areaIndex (5,8,9),true,(173817/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 181, 188, 32, 20, 38, 144],⟨areaIndex (4,7,9),true,(93189/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 216, 28],⟨areaIndex (0,2,3),true,(321227/1000000)⟩⟩, .regular ⟨.polynomial 9,[215, 8, 186],⟨areaIndex (0,4,5),true,(353701/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 212, 2],⟨areaIndex (0,4,9),true,(47031/100000)⟩⟩, .regular ⟨.polynomial 13,[188, 6, 4],⟨areaIndex (4,5,9),true,(184279/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(184279/500000)⟩, ⟨areaIndex (0,4,9),true,(47031/100000)⟩, ⟨areaIndex (0,4,5),true,(353701/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(321227/1000000)⟩, ⟨areaIndex (4,7,9),true,(93189/500000)⟩, ⟨areaIndex (5,8,9),true,(173817/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(90649/500000)⟩, ⟨areaIndex (4,8,9),true,(101741/1000000)⟩, ⟨areaIndex (0,4,7),true,(47733/250000)⟩,
   ⟨areaIndex (1,7,9),true,(113991/1000000)⟩, ⟨areaIndex (1,5,7),true,(91351/500000)⟩, ⟨areaIndex (0,5,8),true,(167701/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[25],⟨areaIndex (2,4,9),false,(149657/500000)⟩⟩, .regular ⟨.polynomial 15,[19],⟨areaIndex (4,5,9),false,(350787/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (0,2,5),true,(353701/1000000)⟩⟩, .regular ⟨.polynomial 19,[15],⟨areaIndex (2,4,5),false,(846117/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[29],⟨areaIndex (2,3,4),false,(149657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[189, 37, 225, 22, 7, 30, 198],⟨areaIndex (4,5,7),true,(337697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[190, 38, 226, 23, 17, 25, 196],⟨areaIndex (5,7,8),true,(128301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[149, 201, 45, 24, 30, 207, 47],⟨areaIndex (3,7,9),true,(15907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[188, 197, 19, 226, 43, 215, 18],⟨areaIndex (1,7,8),true,(107261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[189, 198, 20, 227, 12, 21, 211],⟨areaIndex (2,3,8),true,(211703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[190, 199, 21, 228, 33, 201, 25],⟨areaIndex (3,8,9),true,(34103/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[191, 200, 22, 229, 12, 11],⟨areaIndex (4,8,9),true,(10209/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(10209/100000)⟩, ⟨areaIndex (3,8,9),true,(34103/250000)⟩, ⟨areaIndex (2,3,8),true,(211703/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(107261/1000000)⟩, ⟨areaIndex (3,7,9),true,(15907/125000)⟩, ⟨areaIndex (5,7,8),true,(128301/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(337697/1000000)⟩, ⟨areaIndex (2,3,4),false,(149657/500000)⟩, ⟨areaIndex (2,4,5),false,(846117/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(353701/1000000)⟩, ⟨areaIndex (4,5,9),false,(350787/500000)⟩, ⟨areaIndex (2,4,9),false,(149657/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[39, 40, 226, 50, 242, 33, 224],⟨areaIndex (1,2,7),true,(120729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[190, 44, 220, 0, 43, 42, 231],⟨areaIndex (0,7,8),true,(136621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[189, 20, 24, 223, 226, 214, 32],⟨areaIndex (2,7,9),true,(112441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[189, 201, 24, 25, 35, 208, 206],⟨areaIndex (3,4,7),true,(137901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[165, 22, 213, 48, 246, 40, 243],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 206, 36, 30, 14, 19],⟨areaIndex (0,5,8),true,(33939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 207, 37, 31, 14],⟨areaIndex (2,5,8),false,(592539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 12, 213, 216, 221, 9],⟨areaIndex (2,3,7),true,(105683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 13, 214, 217, 45, 33],⟨areaIndex (2,4,7),true,(16897/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[189, 210, 211, 213, 45, 47, 248],⟨areaIndex (0,1,8),true,(36807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[190, 211, 212, 214, 25, 245, 19],⟨areaIndex (0,2,8),true,(378237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[191, 212, 213, 215, 15, 27, 209],⟨areaIndex (7,8,9),true,(14381/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(14381/125000)⟩, ⟨areaIndex (0,2,8),true,(378237/1000000)⟩, ⟨areaIndex (0,1,8),true,(36807/250000)⟩,
   ⟨areaIndex (2,4,7),true,(16897/125000)⟩, ⟨areaIndex (2,3,7),true,(105683/1000000)⟩, ⟨areaIndex (2,5,8),false,(592539/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(33939/200000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (3,4,7),true,(137901/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112441/1000000)⟩, ⟨areaIndex (0,7,8),true,(136621/1000000)⟩, ⟨areaIndex (1,2,7),true,(120729/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 29, 12, 213, 203, 202],⟨areaIndex (0,8,9),false,(152387/200000)⟩⟩, .support 41 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 201] ⟨areaIndex (0,1,4),true,(38737/200000)⟩,
   .regular ⟨.polynomial 21,[9, 246, 235],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 22,[247, 241, 19],⟨areaIndex (0,3,9),true,(39157/125000)⟩⟩,
   .regular ⟨.polynomial 23,[246, 10, 217],⟨areaIndex (0,4,5),true,(71139/200000)⟩⟩, .regular ⟨.polynomial 24,[16, 20, 223],⟨areaIndex (1,2,8),true,(32099/100000)⟩⟩,
   .regular ⟨.polynomial 25,[239, 237, 14],⟨areaIndex (1,3,4),true,(323901/1000000)⟩⟩, .regular ⟨.polynomial 26,[228, 225, 24],⟨areaIndex (2,5,8),true,(314301/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[229, 17, 218],⟨areaIndex (2,5,9),true,(298441/1000000)⟩⟩, .regular ⟨.polynomial 43,[222, 21, 38],⟨areaIndex (4,5,9),true,(368907/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[257, 231, 31, 13, 30],⟨areaIndex (0,2,7),true,(62259/500000)⟩⟩, .regular ⟨.polynomial 1,[47, 2, 235, 60, 184],⟨areaIndex (2,4,9),true,(6163/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6163/40000)⟩, ⟨areaIndex (0,2,7),true,(62259/500000)⟩, ⟨areaIndex (4,5,9),true,(368907/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(298441/1000000)⟩, ⟨areaIndex (2,5,8),true,(314301/1000000)⟩, ⟨areaIndex (1,3,4),true,(323901/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(32099/100000)⟩, ⟨areaIndex (0,4,5),true,(71139/200000)⟩, ⟨areaIndex (0,3,9),true,(39157/125000)⟩,
   ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (0,1,4),true,(38737/200000)⟩, ⟨areaIndex (0,8,9),false,(152387/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[238, 227, 236, 229, 31],⟨areaIndex (3,5,9),true,(230127/1000000)⟩⟩, .regular ⟨.polynomial 31,[260, 230, 8, 49, 33],⟨areaIndex (0,3,4),true,(67181/250000)⟩⟩,
   .regular ⟨.polynomial 44,[256, 4, 39, 227, 218],⟨areaIndex (4,8,9),true,(25533/250000)⟩⟩, .regular ⟨.polynomial 32,[64, 230, 3, 232, 37],⟨areaIndex (2,3,4),true,(77077/500000)⟩⟩,
   .regular ⟨.polynomial 33,[37, 229, 11, 8, 36],⟨areaIndex (0,5,8),true,(42751/250000)⟩⟩, .regular ⟨.polynomial 34,[66, 24, 12, 28, 38, 248, 224],⟨areaIndex (1,5,7),true,(184249/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[233, 29, 6, 251, 242, 249, 37],⟨areaIndex (1,7,9),true,(2857/25000)⟩⟩, .regular ⟨.polynomial 36,[5, 240, 27, 40, 263, 68, 192],⟨areaIndex (0,4,7),true,(192691/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 230, 235, 241, 244, 38, 43],⟨areaIndex (3,5,7),true,(181719/1000000)⟩⟩, .regular ⟨.polynomial 8,[236, 13, 9, 235, 245, 234, 40],⟨areaIndex (5,8,9),true,(6977/40000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 232, 239, 31, 71, 38, 195],⟨areaIndex (4,7,9),true,(23383/125000)⟩⟩, .regular ⟨.polynomial 40,[12, 267, 27],⟨areaIndex (0,2,3),true,(323201/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(323201/1000000)⟩, ⟨areaIndex (4,7,9),true,(23383/125000)⟩, ⟨areaIndex (5,8,9),true,(6977/40000)⟩,
   ⟨areaIndex (3,5,7),true,(181719/1000000)⟩, ⟨areaIndex (0,4,7),true,(192691/1000000)⟩, ⟨areaIndex (1,7,9),true,(2857/25000)⟩,
   ⟨areaIndex (1,5,7),true,(184249/1000000)⟩, ⟨areaIndex (0,5,8),true,(42751/250000)⟩, ⟨areaIndex (2,3,4),true,(77077/500000)⟩,
   ⟨areaIndex (4,8,9),true,(25533/250000)⟩, ⟨areaIndex (0,3,4),true,(67181/250000)⟩, ⟨areaIndex (3,5,9),true,(230127/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[266, 7, 237],⟨areaIndex (0,4,5),true,(89251/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 263, 2],⟨areaIndex (0,4,9),true,(94551/200000)⟩⟩,
   .regular ⟨.polynomial 13,[239, 11, 4],⟨areaIndex (4,5,9),true,(369557/1000000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (4,5,9),false,(701559/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (0,2,5),true,(89251/250000)⟩⟩, .regular ⟨.polynomial 19,[13],⟨areaIndex (2,4,5),false,(422923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[238, 34, 274, 19, 5, 79, 247],⟨areaIndex (4,5,7),true,(169091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[239, 35, 275, 20, 14, 23, 245],⟨areaIndex (5,7,8),true,(128943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[198, 250, 42, 21, 28, 256, 45],⟨areaIndex (3,7,9),true,(63731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[237, 246, 16, 275, 40, 264, 15],⟨areaIndex (1,7,8),true,(1679/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[238, 247, 17, 276, 10, 18, 260],⟨areaIndex (2,3,8),true,(212149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[239, 248, 18, 277, 31, 250, 22],⟨areaIndex (3,8,9),true,(136493/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(136493/1000000)⟩, ⟨areaIndex (2,3,8),true,(212149/1000000)⟩, ⟨areaIndex (1,7,8),true,(1679/15625)⟩,
   ⟨areaIndex (3,7,9),true,(63731/500000)⟩, ⟨areaIndex (5,7,8),true,(128943/1000000)⟩, ⟨areaIndex (4,5,7),true,(169091/500000)⟩,
   ⟨areaIndex (2,4,5),false,(422923/500000)⟩, ⟨areaIndex (0,2,5),true,(89251/250000)⟩, ⟨areaIndex (4,5,9),false,(701559/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(369557/1000000)⟩, ⟨areaIndex (0,4,9),true,(94551/200000)⟩, ⟨areaIndex (0,4,5),true,(89251/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[240, 249, 19, 278, 10, 9],⟨areaIndex (4,8,9),true,(102509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 37, 275, 47, 291, 31, 273],⟨areaIndex (1,2,7),true,(120827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[239, 41, 269, 0, 40, 39, 280],⟨areaIndex (0,7,8),true,(137309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[238, 18, 21, 272, 275, 263, 30],⟨areaIndex (2,7,9),true,(56221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[238, 250, 21, 22, 33, 257, 255],⟨areaIndex (3,4,7),true,(68999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[214, 20, 262, 45, 295, 38, 292],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 255, 34, 79, 13, 17],⟨areaIndex (0,5,8),true,(42977/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 256, 35, 80, 13],⟨areaIndex (2,5,8),false,(148067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 12, 262, 265, 270, 9],⟨areaIndex (2,3,7),true,(105801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 13, 263, 266, 94, 82],⟨areaIndex (2,4,7),true,(67619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[238, 259, 260, 262, 43, 44, 297],⟨areaIndex (0,1,8),true,(147281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[239, 260, 261, 263, 23, 294, 18],⟨areaIndex (0,2,8),true,(380099/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(380099/1000000)⟩, ⟨areaIndex (0,1,8),true,(147281/1000000)⟩, ⟨areaIndex (2,4,7),true,(67619/500000)⟩,
   ⟨areaIndex (2,3,7),true,(105801/1000000)⟩, ⟨areaIndex (2,5,8),false,(148067/250000)⟩, ⟨areaIndex (0,5,8),true,(42977/250000)⟩,
   ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (3,4,7),true,(68999/500000)⟩, ⟨areaIndex (2,7,9),true,(56221/500000)⟩,
   ⟨areaIndex (0,7,8),true,(137309/1000000)⟩, ⟨areaIndex (1,2,7),true,(120827/1000000)⟩, ⟨areaIndex (4,8,9),true,(102509/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[240, 261, 262, 264, 15, 25, 258],⟨areaIndex (7,8,9),true,(57601/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 27, 12, 262, 252, 251],⟨areaIndex (0,8,9),false,(761933/1000000)⟩⟩,
   .support 41 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [47, 250] ⟨areaIndex (0,1,4),true,(193717/1000000)⟩, .regular ⟨.polynomial 21,[9, 295, 284],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[296, 290, 19],⟨areaIndex (0,3,9),true,(156731/500000)⟩⟩, .regular ⟨.polynomial 23,[295, 10, 266],⟨areaIndex (0,4,5),true,(89477/250000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 20, 272],⟨areaIndex (1,2,8),true,(321283/1000000)⟩⟩, .regular ⟨.polynomial 26,[276, 273, 23],⟨areaIndex (2,5,8),true,(314943/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[277, 16, 266],⟨areaIndex (2,5,9),true,(149221/500000)⟩⟩, .regular ⟨.polynomial 43,[270, 20, 35],⟨areaIndex (4,5,9),true,(184967/500000)⟩⟩,
   .regular ⟨.polynomial 29,[305, 279, 29, 12, 28],⟨areaIndex (0,2,7),true,(15639/125000)⟩⟩, .regular ⟨.polynomial 1,[43, 2, 283, 108, 232],⟨areaIndex (2,4,9),true,(38547/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38547/250000)⟩, ⟨areaIndex (0,2,7),true,(15639/125000)⟩, ⟨areaIndex (4,5,9),true,(184967/500000)⟩,
   ⟨areaIndex (2,5,9),true,(149221/500000)⟩, ⟨areaIndex (2,5,8),true,(314943/1000000)⟩, ⟨areaIndex (1,2,8),true,(321283/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(89477/250000)⟩, ⟨areaIndex (0,3,9),true,(156731/500000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(193717/1000000)⟩, ⟨areaIndex (0,8,9),false,(761933/1000000)⟩, ⟨areaIndex (7,8,9),true,(57601/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[307, 277, 6, 44, 30],⟨areaIndex (0,3,4),true,(269327/1000000)⟩⟩, .regular ⟨.polynomial 44,[303, 3, 35, 274, 265],⟨areaIndex (4,8,9),true,(20511/200000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 277, 2, 279, 34],⟨areaIndex (2,3,4),true,(77101/500000)⟩⟩, .regular ⟨.polynomial 33,[34, 276, 9, 7, 33],⟨areaIndex (0,5,8),true,(43129/250000)⟩⟩,
   .regular ⟨.polynomial 34,[113, 22, 10, 26, 35, 295, 271],⟨areaIndex (1,5,7),true,(36991/200000)⟩⟩, .regular ⟨.polynomial 36,[4, 286, 24, 36, 309, 114, 238],⟨areaIndex (0,4,7),true,(193449/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 276, 281, 287, 290, 35, 89],⟨areaIndex (3,5,7),true,(45471/250000)⟩⟩, .regular ⟨.polynomial 8,[282, 11, 7, 281, 291, 280, 86],⟨areaIndex (5,8,9),true,(174659/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 278, 285, 28, 117, 35, 241],⟨areaIndex (4,7,9),true,(187271/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 313, 24],⟨areaIndex (0,2,3),true,(323913/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[312, 6, 283],⟨areaIndex (0,4,5),true,(89629/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 309, 2],⟨areaIndex (0,4,9),true,(11843/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(11843/25000)⟩, ⟨areaIndex (0,4,5),true,(89629/250000)⟩, ⟨areaIndex (0,2,3),true,(323913/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(187271/1000000)⟩, ⟨areaIndex (5,8,9),true,(174659/1000000)⟩, ⟨areaIndex (3,5,7),true,(45471/250000)⟩,
   ⟨areaIndex (0,4,7),true,(193449/1000000)⟩, ⟨areaIndex (1,5,7),true,(36991/200000)⟩, ⟨areaIndex (0,5,8),true,(43129/250000)⟩,
   ⟨areaIndex (2,3,4),true,(77101/500000)⟩, ⟨areaIndex (4,8,9),true,(20511/200000)⟩, ⟨areaIndex (0,3,4),true,(269327/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[285, 10, 4],⟨areaIndex (4,5,9),true,(185107/500000)⟩⟩, .regular ⟨.polynomial 15,[16],⟨areaIndex (4,5,9),false,(350779/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (0,2,5),true,(89629/250000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(422899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[284, 31, 320, 17, 12, 20, 290],⟨areaIndex (5,7,8),true,(129229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[243, 295, 38, 18, 24, 301, 41],⟨areaIndex (3,7,9),true,(25507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[282, 291, 14, 320, 36, 309, 13],⟨areaIndex (1,7,8),true,(53771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[283, 292, 15, 321, 9, 16, 305],⟨areaIndex (2,3,8),true,(13267/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[284, 293, 16, 322, 27, 295, 67],⟨areaIndex (3,8,9),true,(68259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[285, 294, 17, 323, 9, 8],⟨areaIndex (4,8,9),true,(51353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 33, 320, 43, 336, 27, 318],⟨areaIndex (1,2,7),true,(120863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[284, 37, 314, 0, 36, 35, 325],⟨areaIndex (0,7,8),true,(137549/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(137549/1000000)⟩, ⟨areaIndex (1,2,7),true,(120863/1000000)⟩, ⟨areaIndex (4,8,9),true,(51353/500000)⟩,
   ⟨areaIndex (3,8,9),true,(68259/500000)⟩, ⟨areaIndex (2,3,8),true,(13267/62500)⟩, ⟨areaIndex (1,7,8),true,(53771/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25507/200000)⟩, ⟨areaIndex (5,7,8),true,(129229/1000000)⟩, ⟨areaIndex (2,4,5),false,(422899/500000)⟩,
   ⟨areaIndex (0,2,5),true,(89629/250000)⟩, ⟨areaIndex (4,5,9),false,(350779/500000)⟩, ⟨areaIndex (4,5,9),true,(185107/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[257, 17, 305, 39, 338, 32, 335],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 298, 29, 122, 10, 14],⟨areaIndex (0,5,8),true,(86459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 299, 30, 123, 10],⟨areaIndex (2,5,8),false,(29611/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 10, 305, 308, 313, 7],⟨areaIndex (2,3,7),true,(105829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 11, 306, 309, 137, 125],⟨areaIndex (2,4,7),true,(135249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[281, 302, 303, 305, 37, 38, 340],⟨areaIndex (0,1,8),true,(18411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[282, 303, 304, 306, 20, 337, 15],⟨areaIndex (0,2,8),true,(380827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[283, 304, 305, 307, 13, 22, 301],⟨areaIndex (7,8,9),true,(115251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[18, 24, 10, 305, 295, 294],⟨areaIndex (0,8,9),false,(190483/250000)⟩⟩, .support 41 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [41, 293] ⟨areaIndex (0,1,4),true,(193721/1000000)⟩,
   .regular ⟨.polynomial 21,[9, 338, 327],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩, .regular ⟨.polynomial 22,[339, 333, 17],⟨areaIndex (0,3,9),true,(62707/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(62707/200000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (0,1,4),true,(193721/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(190483/250000)⟩, ⟨areaIndex (7,8,9),true,(115251/1000000)⟩, ⟨areaIndex (0,2,8),true,(380827/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(18411/125000)⟩, ⟨areaIndex (2,4,7),true,(135249/1000000)⟩, ⟨areaIndex (2,3,7),true,(105829/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(29611/50000)⟩, ⟨areaIndex (0,5,8),true,(86459/500000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[338, 10, 309],⟨areaIndex (0,4,5),true,(179459/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 18, 315],⟨areaIndex (1,2,8),true,(64281/200000)⟩⟩,
   .regular ⟨.polynomial 26,[319, 316, 21],⟨areaIndex (2,5,8),true,(315229/1000000)⟩⟩, .regular ⟨.polynomial 29,[346, 320, 24, 10, 23],⟨areaIndex (0,2,7),true,(62683/500000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 43, 324, 149, 273],⟨areaIndex (2,4,9),true,(4819/31250)⟩⟩, .regular ⟨.polynomial 32,[150, 316, 0, 318, 27],⟨areaIndex (2,3,4),true,(15421/100000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 315, 5, 3, 26],⟨areaIndex (0,5,8),true,(173189/1000000)⟩⟩, .regular ⟨.polynomial 34,[152, 18, 6, 20, 28, 334, 310],⟨areaIndex (1,5,7),true,(23159/125000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 314, 321, 64, 153, 26, 277],⟨areaIndex (4,7,9),true,(187343/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 349, 17],⟨areaIndex (0,2,3),true,(64839/200000)⟩⟩,
   .regular ⟨.polynomial 9,[348, 3, 319],⟨areaIndex (0,4,5),true,(359189/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(359189/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(359189/1000000)⟩, ⟨areaIndex (0,4,5),true,(359189/1000000)⟩, ⟨areaIndex (0,2,3),true,(64839/200000)⟩,
   ⟨areaIndex (4,7,9),true,(187343/1000000)⟩, ⟨areaIndex (1,5,7),true,(23159/125000)⟩, ⟨areaIndex (0,5,8),true,(173189/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15421/100000)⟩, ⟨areaIndex (2,4,9),true,(4819/31250)⟩, ⟨areaIndex (0,2,7),true,(62683/500000)⟩,
   ⟨areaIndex (2,5,8),true,(315229/1000000)⟩, ⟨areaIndex (1,2,8),true,(64281/200000)⟩, ⟨areaIndex (0,4,5),true,(179459/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(84579/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[317, 21, 353, 9, 2, 158, 326],⟨areaIndex (4,5,7),true,(84621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[318, 22, 354, 10, 7, 11, 324],⟨areaIndex (5,7,8),true,(64677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[277, 329, 27, 11, 15, 335, 30],⟨areaIndex (3,7,9),true,(127563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[316, 325, 9, 354, 27, 343, 8],⟨areaIndex (1,7,8),true,(107581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[317, 326, 10, 355, 7, 11, 339],⟨areaIndex (2,3,8),true,(26539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[318, 327, 11, 356, 18, 329, 101],⟨areaIndex (3,8,9),true,(136527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[22, 23, 353, 31, 369, 17, 351],⟨areaIndex (1,2,7),true,(60439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[317, 27, 347, 0, 26, 25, 358],⟨areaIndex (0,7,8),true,(3441/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 7, 338, 28, 364, 9],⟨areaIndex (0,2,7),true,(5019/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 331, 19, 155, 10, 11],⟨areaIndex (0,5,8),true,(86683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 332, 20, 156, 10],⟨areaIndex (2,5,8),false,(148053/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(148053/250000)⟩, ⟨areaIndex (0,5,8),true,(86683/500000)⟩, ⟨areaIndex (0,2,7),true,(5019/40000)⟩,
   ⟨areaIndex (0,7,8),true,(3441/25000)⟩, ⟨areaIndex (1,2,7),true,(60439/500000)⟩, ⟨areaIndex (3,8,9),true,(136527/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26539/125000)⟩, ⟨areaIndex (1,7,8),true,(107581/1000000)⟩, ⟨areaIndex (3,7,9),true,(127563/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(64677/500000)⟩, ⟨areaIndex (4,5,7),true,(84621/250000)⟩, ⟨areaIndex (2,4,5),false,(84579/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 9, 338, 341, 346, 6],⟨areaIndex (2,3,7),true,(105837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 10, 339, 342, 170, 158],⟨areaIndex (2,4,7),true,(135251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[314, 335, 336, 338, 27, 28, 373],⟨areaIndex (0,1,8),true,(147289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[315, 336, 337, 339, 17, 370, 15],⟨areaIndex (0,2,8),true,(381127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[316, 337, 338, 340, 12, 19, 334],⟨areaIndex (7,8,9),true,(28817/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 369, 4],⟨areaIndex (0,2,3),true,(40539/125000)⟩⟩,
   .regular ⟨.polynomial 22,[370, 364, 14],⟨areaIndex (0,3,9),true,(313563/1000000)⟩⟩, .regular ⟨.polynomial 23,[369, 8, 340],⟨areaIndex (0,4,5),true,(179683/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 15, 346],⟨areaIndex (1,2,8),true,(321459/1000000)⟩⟩, .regular ⟨.polynomial 26,[350, 347, 18],⟨areaIndex (2,5,8),true,(157677/500000)⟩⟩,
   .regular ⟨.polynomial 1,[28, 73, 354, 179, 303],⟨areaIndex (2,4,9),true,(154211/1000000)⟩⟩, .regular ⟨.polynomial 32,[180, 346, 0, 348, 57],⟨areaIndex (2,3,4),true,(38553/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(38553/250000)⟩, ⟨areaIndex (2,4,9),true,(154211/1000000)⟩, ⟨areaIndex (2,5,8),true,(157677/500000)⟩,
   ⟨areaIndex (1,2,8),true,(321459/1000000)⟩, ⟨areaIndex (0,4,5),true,(179683/500000)⟩, ⟨areaIndex (0,3,9),true,(313563/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(40539/125000)⟩, ⟨areaIndex (7,8,9),true,(28817/250000)⟩, ⟨areaIndex (0,2,8),true,(381127/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(147289/1000000)⟩, ⟨areaIndex (2,4,7),true,(135251/1000000)⟩, ⟨areaIndex (2,3,7),true,(105837/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[24, 345, 4, 2, 23],⟨areaIndex (0,5,8),true,(34697/200000)⟩⟩, .regular ⟨.polynomial 34,[182, 48, 5, 17, 25, 364, 340],⟨areaIndex (1,5,7),true,(185413/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 344, 351, 94, 183, 22, 307],⟨areaIndex (4,7,9),true,(187371/1000000)⟩⟩, .regular ⟨.polynomial 9,[377, 2, 348],⟨areaIndex (0,4,5),true,(71897/200000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(71897/200000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(211447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[346, 17, 382, 20, 2, 187, 355],⟨areaIndex (4,5,7),true,(84631/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[347, 18, 383, 21, 6, 9, 353],⟨areaIndex (5,7,8),true,(2022/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[306, 358, 23, 22, 13, 364, 25],⟨areaIndex (3,7,9),true,(63787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[345, 354, 8, 383, 56, 372, 7],⟨areaIndex (1,7,8),true,(53799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[346, 355, 9, 384, 16, 10, 368],⟨areaIndex (2,3,8),true,(26541/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[347, 356, 10, 385, 16, 358, 130],⟨areaIndex (3,8,9),true,(13653/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(13653/100000)⟩, ⟨areaIndex (2,3,8),true,(26541/125000)⟩, ⟨areaIndex (1,7,8),true,(53799/500000)⟩,
   ⟨areaIndex (3,7,9),true,(63787/500000)⟩, ⟨areaIndex (5,7,8),true,(2022/15625)⟩, ⟨areaIndex (4,5,7),true,(84631/250000)⟩,
   ⟨areaIndex (2,4,5),false,(211447/250000)⟩, ⟨areaIndex (0,2,5),true,(71897/200000)⟩, ⟨areaIndex (0,4,5),true,(71897/200000)⟩,
   ⟨areaIndex (4,7,9),true,(187371/1000000)⟩, ⟨areaIndex (1,5,7),true,(185413/1000000)⟩, ⟨areaIndex (0,5,8),true,(34697/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[51, 19, 382, 27, 398, 15, 380],⟨areaIndex (1,2,7),true,(24177/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[346, 23, 376, 0, 22, 21, 387],⟨areaIndex (0,7,8),true,(137677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 7, 367, 24, 393, 9],⟨areaIndex (0,2,7),true,(125523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 360, 17, 184, 10, 11],⟨areaIndex (0,5,8),true,(86781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[10, 361, 18, 185, 10],⟨areaIndex (2,5,8),false,(59221/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 9, 367, 370, 375, 6],⟨areaIndex (2,3,7),true,(1323/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[342, 363, 364, 366, 9, 15, 360],⟨areaIndex (7,8,9),true,(4611/40000)⟩⟩, .regular ⟨.polynomial 45,[4, 395, 1],⟨areaIndex (0,2,3),true,(324363/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[396, 390, 11],⟨areaIndex (0,3,9),true,(156787/500000)⟩⟩, .regular ⟨.polynomial 23,[395, 5, 366],⟨areaIndex (0,4,5),true,(179781/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 12, 372],⟨areaIndex (1,2,8),true,(321483/1000000)⟩⟩, .regular ⟨.polynomial 26,[376, 373, 15],⟨areaIndex (2,5,8),true,(19713/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(19713/62500)⟩, ⟨areaIndex (1,2,8),true,(321483/1000000)⟩, ⟨areaIndex (0,4,5),true,(179781/500000)⟩,
   ⟨areaIndex (0,3,9),true,(156787/500000)⟩, ⟨areaIndex (0,2,3),true,(324363/1000000)⟩, ⟨areaIndex (7,8,9),true,(4611/40000)⟩,
   ⟨areaIndex (2,3,7),true,(1323/12500)⟩, ⟨areaIndex (2,5,8),false,(59221/100000)⟩, ⟨areaIndex (0,5,8),true,(86781/500000)⟩,
   ⟨areaIndex (0,2,7),true,(125523/1000000)⟩, ⟨areaIndex (0,7,8),true,(137677/1000000)⟩, ⟨areaIndex (1,2,7),true,(24177/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[19, 369, 2, 0, 18],⟨areaIndex (0,5,8),true,(86807/500000)⟩⟩, .regular ⟨.polynomial 34,[206, 72, 3, 12, 20, 388, 364],⟨areaIndex (1,5,7),true,(7419/40000)⟩⟩,
   .regular ⟨.polynomial 9,[400, 1, 371],⟨areaIndex (0,4,5),true,(179807/500000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (0,2,5),true,(179807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[368, 10, 404, 13, 1, 209, 377],⟨areaIndex (4,5,7),true,(169271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[369, 11, 405, 14, 4, 5, 375],⟨areaIndex (5,7,8),true,(16179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[328, 380, 16, 15, 9, 386, 18],⟨areaIndex (3,7,9),true,(127579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[367, 376, 6, 405, 78, 394, 5],⟨areaIndex (1,7,8),true,(53803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[368, 377, 7, 406, 12, 32, 390],⟨areaIndex (2,3,8),true,(106167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[72, 14, 403, 19, 419, 10, 401],⟨areaIndex (1,2,7),true,(15111/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[28, 5, 387, 44, 413, 6],⟨areaIndex (0,2,7),true,(15693/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[29, 380, 11, 204, 7, 8],⟨areaIndex (0,5,8),true,(173647/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(173647/1000000)⟩, ⟨areaIndex (0,2,7),true,(15693/125000)⟩, ⟨areaIndex (1,2,7),true,(15111/125000)⟩,
   ⟨areaIndex (2,3,8),true,(106167/500000)⟩, ⟨areaIndex (1,7,8),true,(53803/500000)⟩, ⟨areaIndex (3,7,9),true,(127579/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(16179/125000)⟩, ⟨areaIndex (4,5,7),true,(169271/500000)⟩, ⟨areaIndex (0,2,5),true,(179807/500000)⟩,
   ⟨areaIndex (0,4,5),true,(179807/500000)⟩, ⟨areaIndex (1,5,7),true,(7419/40000)⟩, ⟨areaIndex (0,5,8),true,(86807/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 6, 386, 389, 394, 3],⟨areaIndex (2,3,7),true,(105841/1000000)⟩⟩, .regular ⟨.polynomial 22,[413, 407, 6],⟨areaIndex (0,3,9),true,(313579/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[412, 2, 383],⟨areaIndex (0,4,5),true,(359647/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 7, 389],⟨areaIndex (1,2,8),true,(160747/500000)⟩⟩,
   .regular ⟨.polynomial 26,[393, 390, 10],⟨areaIndex (2,5,8),true,(39429/125000)⟩⟩, .regular ⟨.polynomial 33,[13, 386, 2, 0, 35],⟨areaIndex (0,5,8),true,(17367/100000)⟩⟩,
   .regular ⟨.polynomial 9,[416, 0, 387],⟨areaIndex (0,4,5),true,(35967/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[383, 6, 419, 8, 0, 224, 392],⟨areaIndex (4,5,7),true,(338549/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(338549/1000000)⟩, ⟨areaIndex (0,4,5),true,(35967/100000)⟩, ⟨areaIndex (0,5,8),true,(17367/100000)⟩,
   ⟨areaIndex (2,5,8),true,(39429/125000)⟩, ⟨areaIndex (1,2,8),true,(160747/500000)⟩, ⟨areaIndex (0,4,5),true,(359647/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(313579/1000000)⟩, ⟨areaIndex (2,3,7),true,(105841/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(313579/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(160747/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(350343/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(338549/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage0
