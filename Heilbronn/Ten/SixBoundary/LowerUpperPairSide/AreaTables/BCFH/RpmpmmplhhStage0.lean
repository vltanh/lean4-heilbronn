module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((140267/400000),(580763/1000000)), ((52871/500000),(501883/1000000)), ((590903/1000000),(871889/1000000)), ((415981/1000000),(423227/500000)), ((590903/1000000),(871889/1000000)), ((539809/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176439/500000),(87743/125000)), ((317701/1000000),(163309/250000)), ((845329/2000000),(678563/1000000)), ((650411/1000000),(907/1000)), ((759019/1000000),(1)), ((30143/250000),(840139/2000000))]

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
  [⟨areaIndex (3,4,5),false,(142038817773/250000000000)⟩, ⟨areaIndex (2,4,9),false,(409097/1000000)⟩, ⟨areaIndex (2,4,8),false,(898449/2000000)⟩,
   ⟨areaIndex (2,4,5),false,(871889/1000000)⟩, ⟨areaIndex (2,3,4),false,(409097/1000000)⟩, ⟨areaIndex (1,5,9),false,(938676989069/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(208940291977/250000000000)⟩, ⟨areaIndex (1,4,5),false,(871889/1000000)⟩, ⟨areaIndex (1,3,5),false,(245940934717/250000000000)⟩,
   ⟨areaIndex (1,3,4),false,(692440242059/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(766147/1000000)⟩, ⟨areaIndex (0,5,9),false,(259733/400000)⟩,
   ⟨areaIndex (0,4,5),false,(226458345637/400000000000)⟩, ⟨areaIndex (0,3,8),false,(2114907208717/4000000000000)⟩, ⟨areaIndex (0,3,5),false,(259733/400000)⟩,
   ⟨areaIndex (0,3,4),false,(1221477113819/2000000000000)⟩, ⟨areaIndex (0,2,8),false,(144602035579/200000000000)⟩, ⟨areaIndex (0,2,5),false,(226458345637/400000000000)⟩,
   ⟨areaIndex (0,2,4),false,(871889/1000000)⟩, ⟨areaIndex (0,1,7),false,(444036069931/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(685365344483/2000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(107961182227/250000000000)⟩, ⟨areaIndex (2,3,4),true,(128111/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(479706755529/2000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(119415457969/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(826326239467/2000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(114649246063/400000000000)⟩, ⟨areaIndex (0,2,4),true,(590903/1000000)⟩, ⟨areaIndex (0,2,3),true,(778522886181/2000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(37670568839/250000000000)⟩, ⟨areaIndex (0,1,8),true,(719640722923/4000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(110348877987/400000000000)⟩, ⟨areaIndex (0,1,3),true,(357573880117/1000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (142038817773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (409097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (898449/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (871889/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (409097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (938676989069/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (208940291977/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (871889/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (245940934717/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (692440242059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (766147/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (259733/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (226458345637/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (2114907208717/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (259733/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1221477113819/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (144602035579/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (226458345637/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (871889/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (444036069931/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (685365344483/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (107961182227/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (128111/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (479706755529/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (119415457969/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (826326239467/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (114649246063/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (590903/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (778522886181/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (37670568839/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (719640722923/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110348877987/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (357573880117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 1 2 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 1 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 2 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 4 1 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 7 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 7 2 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 0 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 4) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,3,5) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,4,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 3 4 5 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 7 2 3 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 8 0 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 8 2 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 5 9 0 1 3 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (4,5,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .fan (0,4,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (4,5,9) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 4 0 3 7 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 0 3 1 4 7 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,2,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,3,4) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 8 0 1 3 4

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,2,4,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def terms79 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   clause79_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 40, 23],⟨areaIndex (1,4,5),true,(425853/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 51, 56, 52, 16],⟨areaIndex (0,2,7),true,(74627/500000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 28, 53, 46, 16],⟨areaIndex (1,3,7),true,(957/8000)⟩⟩, .regular ⟨.polynomial 3,[59, 30, 56, 38, 7],⟨areaIndex (0,3,9),true,(30383/200000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 31, 39, 33, 8],⟨areaIndex (3,5,9),true,(40399/250000)⟩⟩, .regular ⟨.polynomial 5,[65, 28, 54, 4, 17],⟨areaIndex (1,4,8),true,(115271/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 29, 55, 40, 18],⟨areaIndex (2,4,8),true,(211069/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 30, 56, 39, 9],⟨areaIndex (0,5,8),true,(117097/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 69, 46, 64, 55, 59, 21],⟨areaIndex (1,2,7),true,(90219/500000)⟩⟩, .regular ⟨.polynomial 9,[8, 60, 33, 70, 51, 61, 24],⟨areaIndex (1,5,7),true,(270679/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 6, 30, 71, 49, 61, 24],⟨areaIndex (1,7,9),true,(154499/1000000)⟩⟩, .regular ⟨.polynomial 11,[32, 67, 41, 64, 4, 62, 24],⟨areaIndex (2,4,7),true,(154669/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(154669/1000000)⟩, ⟨areaIndex (1,7,9),true,(154499/1000000)⟩, ⟨areaIndex (1,5,7),true,(270679/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(90219/500000)⟩, ⟨areaIndex (0,5,8),true,(117097/1000000)⟩, ⟨areaIndex (2,4,8),true,(211069/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(115271/1000000)⟩, ⟨areaIndex (3,5,9),true,(40399/250000)⟩, ⟨areaIndex (0,3,9),true,(30383/200000)⟩,
   ⟨areaIndex (1,3,7),true,(957/8000)⟩, ⟨areaIndex (0,2,7),true,(74627/500000)⟩, ⟨areaIndex (1,4,5),true,(425853/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 8, 32, 68, 43, 63, 26],⟨areaIndex (2,7,9),true,(29367/250000)⟩⟩, .regular ⟨.polynomial 13,[37, 71, 3, 62, 55, 5, 20],⟨areaIndex (0,7,8),true,(24733/250000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 56, 40, 74, 65, 13, 23],⟨areaIndex (0,5,7),true,(65859/500000)⟩⟩, .regular ⟨.polynomial 15,[48, 9, 45, 14, 47, 57, 25],⟨areaIndex (5,7,8),true,(3111/31250)⟩⟩,
   .regular ⟨.polynomial 16,[6, 43, 36, 61, 5, 45, 21],⟨areaIndex (3,4,7),true,(100381/1000000)⟩⟩, .regular ⟨.polynomial 17,[78, 41, 69, 59, 76, 0, 25],⟨areaIndex (0,4,7),true,(68637/500000)⟩⟩,
   .regular ⟨.polynomial 18,[79, 41, 62, 67, 77, 46, 32],⟨areaIndex (1,4,8),true,(26589/200000)⟩⟩, .regular ⟨.polynomial 19,[56, 39, 46, 52, 54, 43, 20],⟨areaIndex (3,5,7),true,(11369/100000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 40, 2, 15, 71, 42, 31],⟨areaIndex (3,4,7),true,(61601/500000)⟩⟩, .regular ⟨.polynomial 21,[19, 7, 51],⟨areaIndex (0,2,8),true,(170593/500000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 4, 1],⟨areaIndex (0,3,4),true,(88369/250000)⟩⟩, .regular ⟨.polynomial 23,[74, 8, 3],⟨areaIndex (0,3,5),true,(42301/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(42301/125000)⟩, ⟨areaIndex (0,3,4),true,(88369/250000)⟩, ⟨areaIndex (0,2,8),true,(170593/500000)⟩,
   ⟨areaIndex (3,4,7),true,(61601/500000)⟩, ⟨areaIndex (3,5,7),true,(11369/100000)⟩, ⟨areaIndex (1,4,8),true,(26589/200000)⟩,
   ⟨areaIndex (0,4,7),true,(68637/500000)⟩, ⟨areaIndex (3,4,7),true,(100381/1000000)⟩, ⟨areaIndex (5,7,8),true,(3111/31250)⟩,
   ⟨areaIndex (0,5,7),true,(65859/500000)⟩, ⟨areaIndex (0,7,8),true,(24733/250000)⟩, ⟨areaIndex (2,7,9),true,(29367/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 16, 47],⟨areaIndex (0,4,5),true,(303097/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 67, 4],⟨areaIndex (1,3,4),true,(335827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 16, 6],⟨areaIndex (1,3,5),true,(251997/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 67, 50],⟨areaIndex (1,4,5),true,(232899/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 17, 48],⟨areaIndex (1,5,9),true,(259089/500000)⟩⟩, .regular ⟨.polynomial 29,[62, 59, 13],⟨areaIndex (2,5,8),true,(17847/62500)⟩⟩,
   .regular ⟨.polynomial 30,[63, 17, 50],⟨areaIndex (2,5,9),true,(75867/250000)⟩⟩, .regular ⟨.polynomial 31,[54, 52, 15],⟨areaIndex (4,5,7),true,(17847/62500)⟩⟩,
   .regular ⟨.polynomial 32,[66],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (4,5,9),false,(174133/250000)⟩⟩,
   .support 34 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [3, 45] ⟨areaIndex (0,2,9),true,(55423/500000)⟩, .support 35 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [93, 54] ⟨areaIndex (0,7,8),true,(101819/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(101819/1000000)⟩, ⟨areaIndex (0,2,9),true,(55423/500000)⟩, ⟨areaIndex (4,5,9),false,(174133/250000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(17847/62500)⟩, ⟨areaIndex (2,5,9),true,(75867/250000)⟩,
   ⟨areaIndex (2,5,8),true,(17847/62500)⟩, ⟨areaIndex (1,5,9),true,(259089/500000)⟩, ⟨areaIndex (1,4,5),true,(232899/500000)⟩,
   ⟨areaIndex (1,3,5),true,(251997/500000)⟩, ⟨areaIndex (1,3,4),true,(335827/1000000)⟩, ⟨areaIndex (0,4,5),true,(303097/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [4, 36] ⟨areaIndex (3,5,7),true,(126961/1000000)⟩, .regular ⟨.polynomial 37,[66],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 38,[72],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[55, 69, 3, 37, 16, 76, 67],⟨areaIndex (3,4,7),true,(131449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, false⟩,[55, 0, 22, 91, 101, 100],⟨areaIndex (0,1,7),true,(122379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[56, 1, 23, 92, 97, 96],⟨areaIndex (0,2,7),true,(2773/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[57, 2, 24, 93, 38, 90],⟨areaIndex (0,7,9),true,(97059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, true⟩,[58, 3, 25, 94, 55, 43],⟨areaIndex (4,5,7),false,(60151/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[58, 7, 29, 95, 105, 17],⟨areaIndex (1,3,7),true,(71049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[59, 8, 30, 96, 102, 88, 16],⟨areaIndex (1,7,9),true,(82587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[60, 9, 31, 97, 11, 81, 15],⟨areaIndex (2,7,9),true,(126633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[59, 70, 39, 96, 65, 64],⟨areaIndex (0,2,8),false,(678441/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(678441/1000000)⟩, ⟨areaIndex (2,7,9),true,(126633/1000000)⟩, ⟨areaIndex (1,7,9),true,(82587/500000)⟩,
   ⟨areaIndex (1,3,7),true,(71049/500000)⟩, ⟨areaIndex (4,5,7),false,(60151/125000)⟩, ⟨areaIndex (0,7,9),true,(97059/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2773/15625)⟩, ⟨areaIndex (0,1,7),true,(122379/1000000)⟩, ⟨areaIndex (3,4,7),true,(131449/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(126961/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[60, 71, 40, 97, 109, 22, 21],⟨areaIndex (1,3,8),true,(367023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[61, 72, 41, 98, 8, 91, 39],⟨areaIndex (1,7,8),true,(127013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[62, 73, 42, 99, 27, 79],⟨areaIndex (3,4,8),true,(20779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[63, 74, 43, 100, 47, 78, 46],⟨areaIndex (3,8,9),true,(56973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[63, 72, 9, 37, 29, 81, 79],⟨areaIndex (3,4,7),true,(39527/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[63, 41, 95, 44, 111, 31, 102],⟨areaIndex (0,7,8),true,(140671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[63, 1, 96, 9, 113, 30, 29],⟨areaIndex (0,5,7),true,(84537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[60, 75, 9, 45, 6, 80, 3],⟨areaIndex (3,7,8),true,(126189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[59, 79, 26, 49, 112, 71, 70],⟨areaIndex (0,3,8),false,(65739/125000)⟩⟩, .regular ⟨.polynomial 39,[15, 3, 87],⟨areaIndex (0,2,8),true,(411143/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[109, 40, 5],⟨areaIndex (0,3,4),true,(194191/500000)⟩⟩, .regular ⟨.polynomial 41,[110, 4, 22],⟨areaIndex (0,3,5),true,(77807/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(77807/200000)⟩, ⟨areaIndex (0,3,4),true,(194191/500000)⟩, ⟨areaIndex (0,2,8),true,(411143/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(65739/125000)⟩, ⟨areaIndex (3,7,8),true,(126189/1000000)⟩, ⟨areaIndex (0,5,7),true,(84537/500000)⟩,
   ⟨areaIndex (0,7,8),true,(140671/1000000)⟩, ⟨areaIndex (3,4,7),true,(39527/250000)⟩, ⟨areaIndex (3,8,9),true,(56973/500000)⟩,
   ⟨areaIndex (3,4,8),true,(20779/200000)⟩, ⟨areaIndex (1,7,8),true,(127013/1000000)⟩, ⟨areaIndex (1,3,8),true,(367023/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[111, 6, 4],⟨areaIndex (0,3,8),true,(17993/50000)⟩⟩, .regular ⟨.polynomial 43,[6, 18, 81],⟨areaIndex (0,5,9),true,(359133/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[53, 12, 92],⟨areaIndex (1,2,8),true,(400451/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 53, 26],⟨areaIndex (1,3,5),true,(269869/500000)⟩⟩,
   .regular ⟨.polynomial 46,[54, 18, 84],⟨areaIndex (1,5,9),true,(528853/1000000)⟩⟩, .regular ⟨.polynomial 47,[98, 18, 85],⟨areaIndex (2,5,9),true,(312633/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 91, 89],⟨areaIndex (3,4,5),true,(57979/200000)⟩⟩, .regular ⟨.polynomial 49,[128, 13, 125, 118, 10],⟨areaIndex (0,1,7),true,(63729/500000)⟩⟩,
   .regular ⟨.polynomial 50,[105, 2, 103, 102, 30],⟨areaIndex (2,4,9),true,(145067/1000000)⟩⟩, .regular ⟨.polynomial 3,[125, 96, 10, 104, 30],⟨areaIndex (0,3,9),true,(118171/500000)⟩⟩,
   .regular ⟨.polynomial 4,[106, 97, 105, 3, 31],⟨areaIndex (3,5,9),true,(27419/125000)⟩⟩, .regular ⟨.polynomial 51,[12, 94, 120, 4, 83],⟨areaIndex (3,4,8),true,(111419/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(111419/1000000)⟩, ⟨areaIndex (3,5,9),true,(27419/125000)⟩, ⟨areaIndex (0,3,9),true,(118171/500000)⟩,
   ⟨areaIndex (2,4,9),true,(145067/1000000)⟩, ⟨areaIndex (0,1,7),true,(63729/500000)⟩, ⟨areaIndex (3,4,5),true,(57979/200000)⟩,
   ⟨areaIndex (2,5,9),true,(312633/1000000)⟩, ⟨areaIndex (1,5,9),true,(528853/1000000)⟩, ⟨areaIndex (1,3,5),true,(269869/500000)⟩,
   ⟨areaIndex (1,2,8),true,(400451/1000000)⟩, ⟨areaIndex (0,5,9),true,(359133/1000000)⟩, ⟨areaIndex (0,3,8),true,(17993/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[106, 99, 3, 5, 38],⟨areaIndex (2,3,4),true,(76519/500000)⟩⟩, .regular ⟨.polynomial 52,[107, 100, 4, 6, 34],⟨areaIndex (4,5,9),true,(348353/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 97, 123, 44, 76],⟨areaIndex (0,5,8),true,(18029/125000)⟩⟩, .regular ⟨.polynomial 8,[105, 136, 25, 131, 12, 126, 18],⟨areaIndex (1,2,7),true,(28507/125000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 127, 44, 137, 118, 16, 91],⟨areaIndex (1,5,7),true,(297353/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 7, 97, 138, 12, 128, 91],⟨areaIndex (1,7,9),true,(235187/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[111, 8, 98, 134, 12, 129, 92],⟨areaIndex (2,7,9),true,(134377/1000000)⟩⟩, .regular ⟨.polynomial 53,[47, 9, 99, 20, 5, 130, 93],⟨areaIndex (4,7,9),true,(52363/250000)⟩⟩,
   .regular ⟨.polynomial 54,[107, 38, 11, 131, 115, 62, 41],⟨areaIndex (0,7,9),true,(139747/1000000)⟩⟩, .regular ⟨.polynomial 15,[114, 62, 111, 53, 51, 123, 91],⟨areaIndex (5,7,8),true,(107341/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[143, 50, 22, 124, 141, 29, 90],⟨areaIndex (0,4,7),true,(31103/200000)⟩⟩, .regular ⟨.polynomial 18,[144, 106, 19, 132, 142, 11, 97],⟨areaIndex (1,4,8),true,(72237/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(72237/500000)⟩, ⟨areaIndex (0,4,7),true,(31103/200000)⟩, ⟨areaIndex (5,7,8),true,(107341/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(139747/1000000)⟩, ⟨areaIndex (4,7,9),true,(52363/250000)⟩, ⟨areaIndex (2,7,9),true,(134377/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(235187/1000000)⟩, ⟨areaIndex (1,5,7),true,(297353/1000000)⟩, ⟨areaIndex (1,2,7),true,(28507/125000)⟩,
   ⟨areaIndex (0,5,8),true,(18029/125000)⟩, ⟨areaIndex (4,5,9),true,(348353/1000000)⟩, ⟨areaIndex (2,3,4),true,(76519/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[13, 133, 22, 12, 14, 107, 98],⟨areaIndex (4,8,9),true,(126889/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 105, 112, 118, 120, 53, 52],⟨areaIndex (3,5,7),true,(161561/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[113, 56, 17, 111, 121, 109, 47],⟨areaIndex (5,8,9),true,(159139/1000000)⟩⟩, .regular ⟨.polynomial 57,[148, 107, 138, 22, 19, 16, 98],⟨areaIndex (1,3,7),true,(85007/500000)⟩⟩,
   .regular ⟨.polynomial 22,[139, 5, 35],⟨areaIndex (0,3,4),true,(406623/1000000)⟩⟩, .regular ⟨.polynomial 23,[140, 34, 3],⟨areaIndex (0,3,5),true,(84727/200000)⟩⟩,
   .regular ⟨.polynomial 24,[139, 15, 113],⟨areaIndex (0,4,5),true,(41279/125000)⟩⟩, .regular ⟨.polynomial 58,[8, 10, 11],⟨areaIndex (0,4,9),true,(252357/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 15, 6],⟨areaIndex (1,3,5),true,(9827/15625)⟩⟩, .regular ⟨.polynomial 27,[9, 133, 116],⟨areaIndex (1,4,5),true,(477327/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[136, 16, 14],⟨areaIndex (1,4,9),true,(537639/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 17, 115],⟨areaIndex (1,5,9),true,(31277/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(31277/50000)⟩, ⟨areaIndex (1,4,9),true,(537639/1000000)⟩, ⟨areaIndex (1,4,5),true,(477327/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(9827/15625)⟩, ⟨areaIndex (0,4,9),true,(252357/500000)⟩, ⟨areaIndex (0,4,5),true,(41279/125000)⟩,
   ⟨areaIndex (0,3,5),true,(84727/200000)⟩, ⟨areaIndex (0,3,4),true,(406623/1000000)⟩, ⟨areaIndex (1,3,7),true,(85007/500000)⟩,
   ⟨areaIndex (5,8,9),true,(159139/1000000)⟩, ⟨areaIndex (3,5,7),true,(161561/1000000)⟩, ⟨areaIndex (4,8,9),true,(126889/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[129, 126, 14],⟨areaIndex (2,5,8),true,(293341/1000000)⟩⟩, .regular ⟨.polynomial 30,[130, 18, 117],⟨areaIndex (2,5,9),true,(320377/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[26, 123, 121],⟨areaIndex (3,4,5),true,(297419/1000000)⟩⟩, .regular ⟨.polynomial 31,[122, 120, 17],⟨areaIndex (4,5,7),true,(293341/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[123, 15, 13],⟨areaIndex (4,5,9),true,(94757/250000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (4,5,9),false,(679623/1000000)⟩⟩,
   .support 62 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [11, 58] ⟨areaIndex (0,5,7),true,(87447/500000)⟩, .regular ⟨.polynomial 63,[12],⟨areaIndex (0,2,5),true,(41279/125000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,5),false,(702581/1000000)⟩⟩, .regular ⟨.polynomial 38,[32],⟨areaIndex (2,4,5),false,(423481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[58, 136, 52, 64, 17, 33, 34],⟨areaIndex (3,4,7),true,(80257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, false⟩,[122, 0, 24, 158, 168, 167],⟨areaIndex (0,1,7),true,(66529/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(66529/500000)⟩, ⟨areaIndex (3,4,7),true,(80257/500000)⟩, ⟨areaIndex (2,4,5),false,(423481/500000)⟩,
   ⟨areaIndex (2,3,5),false,(702581/1000000)⟩, ⟨areaIndex (0,2,5),true,(41279/125000)⟩, ⟨areaIndex (0,5,7),true,(87447/500000)⟩,
   ⟨areaIndex (4,5,9),false,(679623/1000000)⟩, ⟨areaIndex (4,5,9),true,(94757/250000)⟩, ⟨areaIndex (4,5,7),true,(293341/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(297419/1000000)⟩, ⟨areaIndex (2,5,9),true,(320377/1000000)⟩, ⟨areaIndex (2,5,8),true,(293341/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[123, 1, 25, 159, 164, 163],⟨areaIndex (0,2,7),true,(94549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[123, 23, 6, 160, 170, 16],⟨areaIndex (1,3,7),true,(35809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[122, 133, 35, 159, 2, 152, 33],⟨areaIndex (1,7,8),true,(133149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[123, 134, 36, 160, 7, 5],⟨areaIndex (2,5,8),false,(514457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[124, 135, 37, 161, 23, 13],⟨areaIndex (3,4,8),true,(28913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[125, 136, 38, 162, 43, 140, 42],⟨areaIndex (3,8,9),true,(68651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[126, 137, 39, 163, 22, 13],⟨areaIndex (4,8,9),true,(145171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[126, 135, 34, 12, 26, 16, 142],⟨areaIndex (3,4,7),true,(22739/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[127, 136, 35, 13, 55, 141, 2],⟨areaIndex (3,7,8),true,(143153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[126, 1, 159, 7, 176, 27, 26],⟨areaIndex (0,5,7),true,(49687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[127, 2, 160, 8, 176, 57, 167],⟨areaIndex (0,7,8),true,(151673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[127, 33, 42, 9, 165, 154, 21],⟨areaIndex (2,7,9),true,(67191/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(67191/500000)⟩, ⟨areaIndex (0,7,8),true,(151673/1000000)⟩, ⟨areaIndex (0,5,7),true,(49687/250000)⟩,
   ⟨areaIndex (3,7,8),true,(143153/1000000)⟩, ⟨areaIndex (3,4,7),true,(22739/125000)⟩, ⟨areaIndex (4,8,9),true,(145171/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(68651/500000)⟩, ⟨areaIndex (3,4,8),true,(28913/250000)⟩, ⟨areaIndex (2,5,8),false,(514457/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(133149/1000000)⟩, ⟨areaIndex (1,3,7),true,(35809/200000)⟩, ⟨areaIndex (0,2,7),true,(94549/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 143, 23, 113, 16, 29],⟨areaIndex (0,5,8),true,(30127/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 39, 151, 154, 156, 50, 7],⟨areaIndex (3,7,9),true,(123849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[20, 35, 7, 145, 137, 136, 52],⟨areaIndex (0,3,8),false,(5191/10000)⟩⟩, .regular ⟨.polynomial 39,[14, 4, 153],⟨areaIndex (0,2,8),true,(433771/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[175, 41, 8],⟨areaIndex (0,3,4),true,(430427/1000000)⟩⟩, .regular ⟨.polynomial 41,[176, 7, 39],⟨areaIndex (0,3,5),true,(453309/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[177, 7, 9],⟨areaIndex (0,3,8),true,(193913/500000)⟩⟩, .regular ⟨.polynomial 64,[176, 6, 150],⟨areaIndex (0,4,5),true,(67327/200000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 17, 158],⟨areaIndex (1,2,8),true,(90841/200000)⟩⟩, .regular ⟨.polynomial 45,[19, 52, 43],⟨areaIndex (1,3,5),true,(637959/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[163, 10, 150],⟨areaIndex (2,5,9),true,(160191/500000)⟩⟩, .regular ⟨.polynomial 48,[18, 156, 154],⟨areaIndex (3,4,5),true,(75413/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(75413/250000)⟩, ⟨areaIndex (2,5,9),true,(160191/500000)⟩, ⟨areaIndex (1,3,5),true,(637959/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(90841/200000)⟩, ⟨areaIndex (0,4,5),true,(67327/200000)⟩, ⟨areaIndex (0,3,8),true,(193913/500000)⟩,
   ⟨areaIndex (0,3,5),true,(453309/1000000)⟩, ⟨areaIndex (0,3,4),true,(430427/1000000)⟩, ⟨areaIndex (0,2,8),true,(433771/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(5191/10000)⟩, ⟨areaIndex (3,7,9),true,(123849/1000000)⟩, ⟨areaIndex (0,5,8),true,(30127/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 65,[155, 17, 45],⟨areaIndex (4,5,9),true,(39731/100000)⟩⟩, .regular ⟨.polynomial 49,[194, 14, 191, 184, 10],⟨areaIndex (0,1,7),true,(136709/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[190, 15, 10, 185, 11],⟨areaIndex (0,2,7),true,(23931/125000)⟩⟩, .regular ⟨.polynomial 50,[62, 4, 170, 169, 30],⟨areaIndex (2,4,9),true,(3233/20000)⟩⟩,
   .regular ⟨.polynomial 3,[192, 163, 11, 171, 97],⟨areaIndex (0,3,9),true,(1557/6250)⟩⟩, .regular ⟨.polynomial 4,[173, 164, 172, 5, 98],⟨areaIndex (3,5,9),true,(8917/40000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 161, 187, 6, 150],⟨areaIndex (3,4,8),true,(120257/1000000)⟩⟩, .regular ⟨.polynomial 67,[188, 6, 47, 162, 151],⟨areaIndex (4,8,9),true,(74087/500000)⟩⟩,
   .regular ⟨.polynomial 52,[174, 167, 4, 8, 38],⟨areaIndex (2,3,4),true,(41679/250000)⟩⟩, .regular ⟨.polynomial 68,[37, 164, 13, 44, 35],⟨areaIndex (0,5,8),true,(38213/250000)⟩⟩,
   .regular ⟨.polynomial 8,[172, 203, 31, 198, 13, 193, 19],⟨areaIndex (1,2,7),true,(1533/6250)⟩⟩, .regular ⟨.polynomial 9,[49, 194, 43, 204, 185, 17, 158],⟨areaIndex (1,5,7),true,(19591/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(19591/62500)⟩, ⟨areaIndex (1,2,7),true,(1533/6250)⟩, ⟨areaIndex (0,5,8),true,(38213/250000)⟩,
   ⟨areaIndex (2,3,4),true,(41679/250000)⟩, ⟨areaIndex (4,8,9),true,(74087/500000)⟩, ⟨areaIndex (3,4,8),true,(120257/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(8917/40000)⟩, ⟨areaIndex (0,3,9),true,(1557/6250)⟩, ⟨areaIndex (2,4,9),true,(3233/20000)⟩,
   ⟨areaIndex (0,2,7),true,(23931/125000)⟩, ⟨areaIndex (0,1,7),true,(136709/1000000)⟩, ⟨areaIndex (4,5,9),true,(39731/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[0, 7, 164, 205, 48, 195, 158],⟨areaIndex (1,7,9),true,(32633/125000)⟩⟩, .regular ⟨.polynomial 12,[178, 8, 165, 201, 14, 196, 159],⟨areaIndex (2,7,9),true,(137317/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[46, 9, 166, 21, 13, 197, 160],⟨areaIndex (4,7,9),true,(231093/1000000)⟩⟩, .regular ⟨.polynomial 69,[198, 52, 25, 207, 10, 189, 156],⟨areaIndex (0,7,9),true,(155009/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[181, 64, 178, 54, 51, 190, 158],⟨areaIndex (5,7,8),true,(55543/500000)⟩⟩, .regular ⟨.polynomial 17,[210, 49, 23, 191, 208, 33, 157],⟨areaIndex (0,4,7),true,(10417/62500)⟩⟩,
   .regular ⟨.polynomial 18,[211, 173, 20, 199, 209, 11, 164],⟨areaIndex (1,4,8),true,(159807/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 171, 178, 184, 186, 51, 118],⟨areaIndex (3,5,7),true,(33617/200000)⟩⟩,
   .regular ⟨.polynomial 56,[179, 55, 16, 177, 187, 175, 113],⟨areaIndex (5,8,9),true,(83273/500000)⟩⟩, .regular ⟨.polynomial 57,[214, 173, 204, 57, 19, 15, 164],⟨areaIndex (1,3,7),true,(187739/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[205, 4, 38],⟨areaIndex (0,3,4),true,(27599/62500)⟩⟩, .regular ⟨.polynomial 23,[206, 37, 3],⟨areaIndex (0,3,5),true,(459833/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(459833/1000000)⟩, ⟨areaIndex (0,3,4),true,(27599/62500)⟩, ⟨areaIndex (1,3,7),true,(187739/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(83273/500000)⟩, ⟨areaIndex (3,5,7),true,(33617/200000)⟩, ⟨areaIndex (1,4,8),true,(159807/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(10417/62500)⟩, ⟨areaIndex (5,7,8),true,(55543/500000)⟩, ⟨areaIndex (0,7,9),true,(155009/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(231093/1000000)⟩, ⟨areaIndex (2,7,9),true,(137317/1000000)⟩, ⟨areaIndex (1,7,9),true,(32633/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[205, 14, 179],⟨areaIndex (0,4,5),true,(84713/250000)⟩⟩, .regular ⟨.polynomial 58,[7, 9, 10],⟨areaIndex (0,4,9),true,(276387/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 14, 6],⟨areaIndex (1,3,5),true,(4183/6250)⟩⟩, .regular ⟨.polynomial 27,[8, 199, 182],⟨areaIndex (1,4,5),true,(24633/50000)⟩⟩,
   .regular ⟨.polynomial 59,[202, 15, 13],⟨areaIndex (1,4,9),true,(585157/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 16, 181],⟨areaIndex (1,5,9),true,(2086/3125)⟩⟩,
   .regular ⟨.polynomial 29,[195, 192, 13],⟨areaIndex (2,5,8),true,(148543/500000)⟩⟩, .regular ⟨.polynomial 30,[196, 17, 183],⟨areaIndex (2,5,9),true,(323317/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 189, 187],⟨areaIndex (3,4,5),true,(306257/1000000)⟩⟩, .regular ⟨.polynomial 31,[188, 186, 16],⟨areaIndex (4,5,7),true,(148543/500000)⟩⟩,
   .regular ⟨.polynomial 61,[189, 26, 13],⟨areaIndex (4,5,9),true,(10193/25000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (4,5,9),false,(676683/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(676683/1000000)⟩, ⟨areaIndex (4,5,9),true,(10193/25000)⟩, ⟨areaIndex (4,5,7),true,(148543/500000)⟩,
   ⟨areaIndex (3,4,5),true,(306257/1000000)⟩, ⟨areaIndex (2,5,9),true,(323317/1000000)⟩, ⟨areaIndex (2,5,8),true,(148543/500000)⟩,
   ⟨areaIndex (1,5,9),true,(2086/3125)⟩, ⟨areaIndex (1,4,9),true,(585157/1000000)⟩, ⟨areaIndex (1,4,5),true,(24633/50000)⟩,
   ⟨areaIndex (1,3,5),true,(4183/6250)⟩, ⟨areaIndex (0,4,9),true,(276387/500000)⟩, ⟨areaIndex (0,4,5),true,(84713/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 63,[11],⟨areaIndex (0,2,5),true,(84713/250000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,5),false,(693743/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[29],⟨areaIndex (2,4,5),false,(208321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[123, 201, 52, 36, 34, 206, 57],⟨areaIndex (3,7,9),true,(63451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, false⟩,[187, 56, 22, 223, 233, 232],⟨areaIndex (0,1,7),true,(139591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[188, 57, 23, 224, 229, 228],⟨areaIndex (0,2,7),true,(196209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[188, 22, 56, 225, 235, 15],⟨areaIndex (1,3,7),true,(188417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[187, 198, 33, 224, 2, 217, 31],⟨areaIndex (1,7,8),true,(136867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[188, 199, 34, 225, 21, 11],⟨areaIndex (3,4,8),true,(61423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[189, 200, 35, 226, 40, 204, 39],⟨areaIndex (3,8,9),true,(34997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[190, 201, 36, 227, 20, 11],⟨areaIndex (4,8,9),true,(157779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[190, 199, 31, 61, 24, 14, 206],⟨areaIndex (3,4,7),true,(96917/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(96917/500000)⟩, ⟨areaIndex (4,8,9),true,(157779/1000000)⟩, ⟨areaIndex (3,8,9),true,(34997/250000)⟩,
   ⟨areaIndex (3,4,8),true,(61423/500000)⟩, ⟨areaIndex (1,7,8),true,(136867/1000000)⟩, ⟨areaIndex (1,3,7),true,(188417/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(196209/1000000)⟩, ⟨areaIndex (0,1,7),true,(139591/1000000)⟩, ⟨areaIndex (3,7,9),true,(63451/500000)⟩,
   ⟨areaIndex (2,4,5),false,(208321/250000)⟩, ⟨areaIndex (2,3,5),false,(693743/1000000)⟩, ⟨areaIndex (0,2,5),true,(84713/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[191, 200, 32, 62, 53, 205, 2],⟨areaIndex (3,7,8),true,(18701/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[190, 1, 223, 6, 240, 25, 24],⟨areaIndex (0,5,7),true,(104583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[191, 2, 224, 7, 240, 55, 231],⟨areaIndex (0,7,8),true,(78463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 206, 20, 176, 14, 26],⟨areaIndex (0,5,8),true,(158627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[16, 31, 5, 207, 199, 198, 47],⟨areaIndex (0,3,8),false,(103271/200000)⟩⟩, .regular ⟨.polynomial 39,[11, 2, 215],⟨areaIndex (0,2,8),true,(89227/200000)⟩⟩,
   .regular ⟨.polynomial 40,[237, 36, 6],⟨areaIndex (0,3,4),true,(226753/500000)⟩⟩, .regular ⟨.polynomial 41,[238, 5, 35],⟨areaIndex (0,3,5),true,(470251/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[239, 5, 7],⟨areaIndex (0,3,8),true,(199767/500000)⟩⟩, .regular ⟨.polynomial 64,[238, 5, 212],⟨areaIndex (0,4,5),true,(344627/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 14, 220],⟨areaIndex (1,2,8),true,(475147/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 47, 39],⟨areaIndex (1,3,5),true,(334979/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(334979/500000)⟩, ⟨areaIndex (1,2,8),true,(475147/1000000)⟩, ⟨areaIndex (0,4,5),true,(344627/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(199767/500000)⟩, ⟨areaIndex (0,3,5),true,(470251/1000000)⟩, ⟨areaIndex (0,3,4),true,(226753/500000)⟩,
   ⟨areaIndex (0,2,8),true,(89227/200000)⟩, ⟨areaIndex (0,3,8),false,(103271/200000)⟩, ⟨areaIndex (0,5,8),true,(158627/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(78463/500000)⟩, ⟨areaIndex (0,5,7),true,(104583/500000)⟩, ⟨areaIndex (3,7,8),true,(18701/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[15, 217, 215],⟨areaIndex (3,4,5),true,(154423/500000)⟩⟩, .regular ⟨.polynomial 65,[216, 14, 40],⟨areaIndex (4,5,9),true,(16693/40000)⟩⟩,
   .regular ⟨.polynomial 49,[255, 11, 252, 245, 9],⟨areaIndex (0,1,7),true,(70537/500000)⟩⟩, .regular ⟨.polynomial 66,[251, 12, 9, 246, 10],⟨areaIndex (0,2,7),true,(198653/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[55, 32, 231, 230, 26],⟨areaIndex (2,4,9),true,(170731/1000000)⟩⟩, .regular ⟨.polynomial 3,[253, 224, 10, 232, 158],⟨areaIndex (0,3,9),true,(51227/200000)⟩⟩,
   .regular ⟨.polynomial 4,[234, 225, 233, 5, 159],⟨areaIndex (3,5,9),true,(225111/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 222, 248, 6, 211],⟨areaIndex (3,4,8),true,(12523/100000)⟩⟩,
   .regular ⟨.polynomial 67,[249, 6, 42, 223, 212],⟨areaIndex (4,8,9),true,(39839/250000)⟩⟩, .regular ⟨.polynomial 52,[235, 228, 4, 8, 33],⟨areaIndex (2,3,4),true,(173303/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[33, 225, 12, 39, 31],⟨areaIndex (0,5,8),true,(80343/500000)⟩⟩, .regular ⟨.polynomial 8,[233, 264, 27, 259, 12, 254, 18],⟨areaIndex (1,2,7),true,(253159/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(253159/1000000)⟩, ⟨areaIndex (0,5,8),true,(80343/500000)⟩, ⟨areaIndex (2,3,4),true,(173303/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(39839/250000)⟩, ⟨areaIndex (3,4,8),true,(12523/100000)⟩, ⟨areaIndex (3,5,9),true,(225111/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(51227/200000)⟩, ⟨areaIndex (2,4,9),true,(170731/1000000)⟩, ⟨areaIndex (0,2,7),true,(198653/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(70537/500000)⟩, ⟨areaIndex (4,5,9),true,(16693/40000)⟩, ⟨areaIndex (3,4,5),true,(154423/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[44, 255, 38, 265, 246, 16, 219],⟨areaIndex (1,5,7),true,(80141/250000)⟩⟩, .regular ⟨.polynomial 70,[247, 16, 226, 266, 54, 256, 220],⟨areaIndex (1,7,8),true,(69811/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 8, 226, 267, 44, 257, 220],⟨areaIndex (1,7,9),true,(273267/1000000)⟩⟩, .regular ⟨.polynomial 12,[240, 9, 227, 263, 43, 258, 221],⟨areaIndex (2,7,9),true,(138743/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[42, 10, 228, 21, 14, 259, 222],⟨areaIndex (4,7,9),true,(30239/125000)⟩⟩, .regular ⟨.polynomial 69,[260, 48, 37, 269, 11, 251, 218],⟨areaIndex (0,7,9),true,(3271/20000)⟩⟩,
   .regular ⟨.polynomial 15,[243, 59, 240, 50, 47, 252, 220],⟨areaIndex (5,7,8),true,(115263/1000000)⟩⟩, .regular ⟨.polynomial 17,[272, 45, 23, 253, 270, 31, 219],⟨areaIndex (0,4,7),true,(85381/500000)⟩⟩,
   .regular ⟨.polynomial 18,[273, 235, 20, 261, 271, 12, 226],⟨areaIndex (1,4,8),true,(165103/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 233, 240, 246, 248, 47, 180],⟨areaIndex (3,5,7),true,(85613/500000)⟩⟩,
   .regular ⟨.polynomial 56,[241, 51, 17, 239, 249, 237, 175],⟨areaIndex (5,8,9),true,(42611/250000)⟩⟩, .regular ⟨.polynomial 57,[276, 235, 266, 53, 20, 16, 226],⟨areaIndex (1,3,7),true,(7829/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(7829/40000)⟩, ⟨areaIndex (5,8,9),true,(42611/250000)⟩, ⟨areaIndex (3,5,7),true,(85613/500000)⟩,
   ⟨areaIndex (1,4,8),true,(165103/1000000)⟩, ⟨areaIndex (0,4,7),true,(85381/500000)⟩, ⟨areaIndex (5,7,8),true,(115263/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(3271/20000)⟩, ⟨areaIndex (4,7,9),true,(30239/125000)⟩, ⟨areaIndex (2,7,9),true,(138743/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(273267/1000000)⟩, ⟨areaIndex (1,7,8),true,(69811/500000)⟩, ⟨areaIndex (1,5,7),true,(80141/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[20, 33, 246],⟨areaIndex (0,2,8),true,(448579/1000000)⟩⟩, .regular ⟨.polynomial 22,[268, 5, 37],⟨areaIndex (0,3,4),true,(114399/250000)⟩⟩,
   .regular ⟨.polynomial 24,[267, 15, 241],⟨areaIndex (0,4,5),true,(173343/500000)⟩⟩, .regular ⟨.polynomial 58,[7, 9, 10],⟨areaIndex (0,4,9),true,(18007/31250)⟩⟩,
   .regular ⟨.polynomial 71,[38, 10, 240],⟨areaIndex (0,5,9),true,(116429/250000)⟩⟩, .regular ⟨.polynomial 72,[17, 15, 251],⟨areaIndex (1,2,8),true,(485781/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 17, 8],⟨areaIndex (1,3,5),true,(137503/200000)⟩⟩, .regular ⟨.polynomial 27,[10, 263, 246],⟨areaIndex (1,4,5),true,(124489/250000)⟩⟩,
   .regular ⟨.polynomial 59,[266, 17, 15],⟨areaIndex (1,4,9),true,(608179/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 18, 245],⟨areaIndex (1,5,9),true,(686831/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[259, 256, 15],⟨areaIndex (2,5,8),true,(301263/1000000)⟩⟩, .regular ⟨.polynomial 30,[260, 19, 247],⟨areaIndex (2,5,9),true,(324743/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(324743/1000000)⟩, ⟨areaIndex (2,5,8),true,(301263/1000000)⟩, ⟨areaIndex (1,5,9),true,(686831/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(608179/1000000)⟩, ⟨areaIndex (1,4,5),true,(124489/250000)⟩, ⟨areaIndex (1,3,5),true,(137503/200000)⟩,
   ⟨areaIndex (1,2,8),true,(485781/1000000)⟩, ⟨areaIndex (0,5,9),true,(116429/250000)⟩, ⟨areaIndex (0,4,9),true,(18007/31250)⟩,
   ⟨areaIndex (0,4,5),true,(173343/500000)⟩, ⟨areaIndex (0,3,4),true,(114399/250000)⟩, ⟨areaIndex (0,2,8),true,(448579/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 60,[28, 253, 251],⟨areaIndex (3,4,5),true,(31123/100000)⟩⟩, .regular ⟨.polynomial 31,[252, 250, 18],⟨areaIndex (4,5,7),true,(301263/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[253, 29, 15],⟨areaIndex (4,5,9),true,(1057/2500)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (4,5,9),false,(675257/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[13],⟨areaIndex (0,2,5),true,(173343/500000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,5),false,(68877/100000)⟩⟩,
   .regular ⟨.polynomial 38,[32],⟨areaIndex (2,4,5),false,(826697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[187, 265, 52, 39, 37, 270, 57],⟨areaIndex (3,7,9),true,(807/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[51, 55, 53, 287, 292, 19],⟨areaIndex (0,2,7),true,(199093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[249, 260, 34, 286, 19, 8],⟨areaIndex (3,4,8),true,(126293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[250, 261, 35, 287, 40, 265, 39],⟨areaIndex (3,8,9),true,(141499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[251, 262, 36, 288, 19, 8],⟨areaIndex (4,8,9),true,(41027/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(41027/250000)⟩, ⟨areaIndex (3,8,9),true,(141499/1000000)⟩, ⟨areaIndex (3,4,8),true,(126293/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(199093/1000000)⟩, ⟨areaIndex (3,7,9),true,(807/6250)⟩, ⟨areaIndex (2,4,5),false,(826697/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(68877/100000)⟩, ⟨areaIndex (0,2,5),true,(173343/500000)⟩, ⟨areaIndex (4,5,9),false,(675257/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(1057/2500)⟩, ⟨areaIndex (4,5,7),true,(301263/1000000)⟩, ⟨areaIndex (3,4,5),true,(31123/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[251, 260, 30, 58, 22, 11, 267],⟨areaIndex (3,4,7),true,(40037/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[252, 261, 31, 59, 52, 266, 2],⟨areaIndex (3,7,8),true,(6101/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[251, 1, 284, 26, 300, 53, 291],⟨areaIndex (0,7,8),true,(31859/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[251, 29, 38, 27, 289, 278, 15],⟨areaIndex (2,7,9),true,(69553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[250, 35, 37, 286, 303, 25, 23],⟨areaIndex (0,5,7),true,(217421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 268, 18, 238, 12, 26],⟨areaIndex (0,5,8),true,(165339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[14, 31, 6, 269, 261, 260, 48],⟨areaIndex (0,3,8),false,(257443/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 4, 277],⟨areaIndex (0,2,8),true,(112847/250000)⟩⟩,
   .regular ⟨.polynomial 40,[299, 36, 7],⟨areaIndex (0,3,4),true,(463947/1000000)⟩⟩, .regular ⟨.polynomial 41,[300, 4, 35],⟨areaIndex (0,3,5),true,(481647/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[301, 7, 8],⟨areaIndex (0,3,8),true,(20241/50000)⟩⟩, .regular ⟨.polynomial 64,[300, 5, 274],⟨areaIndex (0,4,5),true,(351339/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(351339/1000000)⟩, ⟨areaIndex (0,3,8),true,(20241/50000)⟩, ⟨areaIndex (0,3,5),true,(481647/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(463947/1000000)⟩, ⟨areaIndex (0,2,8),true,(112847/250000)⟩, ⟨areaIndex (0,3,8),false,(257443/500000)⟩,
   ⟨areaIndex (0,5,8),true,(165339/1000000)⟩, ⟨areaIndex (0,5,7),true,(217421/1000000)⟩, ⟨areaIndex (2,7,9),true,(69553/500000)⟩,
   ⟨areaIndex (0,7,8),true,(31859/200000)⟩, ⟨areaIndex (3,7,8),true,(6101/40000)⟩, ⟨areaIndex (3,4,7),true,(40037/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[285, 8, 272],⟨areaIndex (2,5,9),true,(162553/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 278, 276],⟨areaIndex (3,4,5),true,(312293/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[277, 14, 39],⟨areaIndex (4,5,9),true,(13361/31250)⟩⟩, .regular ⟨.polynomial 49,[316, 12, 313, 306, 8],⟨areaIndex (0,1,7),true,(143121/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[312, 13, 8, 307, 9],⟨areaIndex (0,2,7),true,(5049/25000)⟩⟩, .regular ⟨.polynomial 50,[55, 4, 292, 291, 23],⟨areaIndex (2,4,9),true,(87753/500000)⟩⟩,
   .regular ⟨.polynomial 3,[314, 285, 9, 293, 219],⟨areaIndex (0,3,9),true,(64827/250000)⟩⟩, .regular ⟨.polynomial 51,[10, 282, 308, 5, 271],⟨areaIndex (3,4,8),true,(127511/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[309, 5, 40, 283, 272],⟨areaIndex (4,8,9),true,(20611/125000)⟩⟩, .regular ⟨.polynomial 52,[295, 288, 3, 7, 29],⟨areaIndex (2,3,4),true,(176749/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[29, 285, 10, 35, 27],⟨areaIndex (0,5,8),true,(83517/500000)⟩⟩, .regular ⟨.polynomial 73,[298, 8, 10, 290, 230],⟨areaIndex (3,5,9),true,(228749/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(228749/1000000)⟩, ⟨areaIndex (0,5,8),true,(83517/500000)⟩, ⟨areaIndex (2,3,4),true,(176749/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(20611/125000)⟩, ⟨areaIndex (3,4,8),true,(127511/1000000)⟩, ⟨areaIndex (0,3,9),true,(64827/250000)⟩,
   ⟨areaIndex (2,4,9),true,(87753/500000)⟩, ⟨areaIndex (0,2,7),true,(5049/25000)⟩, ⟨areaIndex (0,1,7),true,(143121/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(13361/31250)⟩, ⟨areaIndex (3,4,5),true,(312293/1000000)⟩, ⟨areaIndex (2,5,9),true,(162553/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 8,[294, 325, 58, 320, 42, 315, 17],⟨areaIndex (1,2,7),true,(51577/200000)⟩⟩, .regular ⟨.polynomial 9,[41, 316, 35, 326, 307, 15, 280],⟨areaIndex (1,5,7),true,(325551/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[308, 15, 287, 327, 53, 317, 281],⟨areaIndex (1,7,8),true,(70617/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 8, 287, 328, 41, 318, 281],⟨areaIndex (1,7,9),true,(279591/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[301, 9, 288, 324, 15, 319, 282],⟨areaIndex (2,7,9),true,(139453/1000000)⟩⟩, .regular ⟨.polynomial 53,[39, 10, 289, 20, 14, 320, 283],⟨areaIndex (4,7,9),true,(30999/125000)⟩⟩,
   .regular ⟨.polynomial 69,[321, 45, 34, 330, 11, 312, 279],⟨areaIndex (0,7,9),true,(10497/62500)⟩⟩, .regular ⟨.polynomial 15,[304, 58, 301, 47, 44, 313, 281],⟨areaIndex (5,7,8),true,(23411/200000)⟩⟩,
   .regular ⟨.polynomial 17,[333, 42, 22, 314, 331, 31, 280],⟨areaIndex (0,4,7),true,(86979/500000)⟩⟩, .regular ⟨.polynomial 18,[334, 296, 50, 322, 332, 13, 287],⟨areaIndex (1,4,8),true,(20993/125000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 294, 301, 307, 309, 44, 241],⟨areaIndex (3,5,7),true,(86771/500000)⟩⟩, .regular ⟨.polynomial 56,[302, 48, 17, 300, 310, 298, 236],⟨areaIndex (5,8,9),true,(34633/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(34633/200000)⟩, ⟨areaIndex (3,5,7),true,(86771/500000)⟩, ⟨areaIndex (1,4,8),true,(20993/125000)⟩,
   ⟨areaIndex (0,4,7),true,(86979/500000)⟩, ⟨areaIndex (5,7,8),true,(23411/200000)⟩, ⟨areaIndex (0,7,9),true,(10497/62500)⟩,
   ⟨areaIndex (4,7,9),true,(30999/125000)⟩, ⟨areaIndex (2,7,9),true,(139453/1000000)⟩, ⟨areaIndex (1,7,9),true,(279591/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(70617/500000)⟩, ⟨areaIndex (1,5,7),true,(325551/1000000)⟩, ⟨areaIndex (1,2,7),true,(51577/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[337, 296, 327, 50, 20, 12, 287],⟨areaIndex (1,3,7),true,(100001/500000)⟩⟩, .regular ⟨.polynomial 21,[20, 34, 307],⟨areaIndex (0,2,8),true,(90851/200000)⟩⟩,
   .regular ⟨.polynomial 22,[329, 5, 37],⟨areaIndex (0,3,4),true,(467143/1000000)⟩⟩, .regular ⟨.polynomial 24,[328, 16, 302],⟨areaIndex (0,4,5),true,(176517/500000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 9, 10],⟨areaIndex (0,4,9),true,(294951/500000)⟩⟩, .regular ⟨.polynomial 71,[36, 10, 301],⟨areaIndex (0,5,9),true,(478373/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 15, 312],⟨areaIndex (1,2,8),true,(492119/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 17, 8],⟨areaIndex (1,3,5),true,(139819/200000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 324, 307],⟨areaIndex (1,4,5),true,(500797/1000000)⟩⟩, .regular ⟨.polynomial 59,[327, 17, 15],⟨areaIndex (1,4,9),true,(620583/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 18, 306],⟨areaIndex (1,5,9),true,(349071/500000)⟩⟩, .regular ⟨.polynomial 29,[320, 317, 15],⟨areaIndex (2,5,8),true,(60611/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(60611/200000)⟩, ⟨areaIndex (1,5,9),true,(349071/500000)⟩, ⟨areaIndex (1,4,9),true,(620583/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(500797/1000000)⟩, ⟨areaIndex (1,3,5),true,(139819/200000)⟩, ⟨areaIndex (1,2,8),true,(492119/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(478373/1000000)⟩, ⟨areaIndex (0,4,9),true,(294951/500000)⟩, ⟨areaIndex (0,4,5),true,(176517/500000)⟩,
   ⟨areaIndex (0,3,4),true,(467143/1000000)⟩, ⟨areaIndex (0,2,8),true,(90851/200000)⟩, ⟨areaIndex (1,3,7),true,(100001/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[321, 19, 308],⟨areaIndex (2,5,9),true,(325453/1000000)⟩⟩, .regular ⟨.polynomial 60,[29, 314, 312],⟨areaIndex (3,4,5),true,(313511/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[313, 311, 18],⟨areaIndex (4,5,7),true,(60611/200000)⟩⟩, .regular ⟨.polynomial 61,[314, 30, 15],⟨areaIndex (4,5,9),true,(431053/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (4,5,9),false,(674547/1000000)⟩⟩, .regular ⟨.polynomial 63,[13],⟨areaIndex (0,2,5),true,(176517/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,5),false,(686489/1000000)⟩⟩, .regular ⟨.polynomial 38,[33],⟨areaIndex (2,4,5),false,(823251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[248, 326, 53, 39, 37, 331, 57],⟨areaIndex (3,7,9),true,(65117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[50, 55, 54, 348, 353, 19],⟨areaIndex (0,2,7),true,(101239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[310, 321, 35, 347, 19, 8],⟨areaIndex (3,4,8),true,(32059/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[311, 322, 36, 348, 40, 326, 35],⟨areaIndex (3,8,9),true,(71309/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(71309/500000)⟩, ⟨areaIndex (3,4,8),true,(32059/250000)⟩, ⟨areaIndex (0,2,7),true,(101239/500000)⟩,
   ⟨areaIndex (3,7,9),true,(65117/500000)⟩, ⟨areaIndex (2,4,5),false,(823251/1000000)⟩, ⟨areaIndex (2,3,5),false,(686489/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(176517/500000)⟩, ⟨areaIndex (4,5,9),false,(674547/1000000)⟩, ⟨areaIndex (4,5,9),true,(431053/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60611/200000)⟩, ⟨areaIndex (3,4,5),true,(313511/1000000)⟩, ⟨areaIndex (2,5,9),true,(325453/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[312, 323, 37, 349, 19, 8],⟨areaIndex (4,8,9),true,(16771/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[312, 321, 30, 56, 22, 11, 328],⟨areaIndex (3,4,7),true,(101811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[313, 322, 31, 57, 51, 327, 2],⟨areaIndex (3,7,8),true,(77137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[312, 1, 345, 26, 361, 52, 352],⟨areaIndex (0,7,8),true,(40109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[312, 29, 38, 27, 350, 339, 15],⟨areaIndex (2,7,9),true,(70129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[311, 35, 37, 347, 364, 25, 23],⟨areaIndex (0,5,7),true,(222873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 329, 18, 299, 12, 26],⟨areaIndex (0,5,8),true,(169839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[14, 31, 6, 330, 322, 321, 48],⟨areaIndex (0,3,8),false,(514151/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 4, 338],⟨areaIndex (0,2,8),true,(227957/500000)⟩⟩, .regular ⟨.polynomial 40,[360, 36, 7],⟨areaIndex (0,3,4),true,(23529/50000)⟩⟩,
   .regular ⟨.polynomial 41,[361, 4, 35],⟨areaIndex (0,3,5),true,(97883/200000)⟩⟩, .regular ⟨.polynomial 42,[362, 7, 8],⟨areaIndex (0,3,8),true,(40771/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(40771/100000)⟩, ⟨areaIndex (0,3,5),true,(97883/200000)⟩, ⟨areaIndex (0,3,4),true,(23529/50000)⟩,
   ⟨areaIndex (0,2,8),true,(227957/500000)⟩, ⟨areaIndex (0,3,8),false,(514151/1000000)⟩, ⟨areaIndex (0,5,8),true,(169839/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(222873/1000000)⟩, ⟨areaIndex (2,7,9),true,(70129/500000)⟩, ⟨areaIndex (0,7,8),true,(40109/250000)⟩,
   ⟨areaIndex (3,7,8),true,(77137/500000)⟩, ⟨areaIndex (3,4,7),true,(101811/500000)⟩, ⟨areaIndex (4,8,9),true,(16771/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[361, 5, 335],⟨areaIndex (0,4,5),true,(355839/1000000)⟩⟩, .regular ⟨.polynomial 47,[346, 8, 333],⟨areaIndex (2,5,9),true,(163129/500000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 339, 337],⟨areaIndex (3,4,5),true,(78559/250000)⟩⟩, .regular ⟨.polynomial 65,[338, 14, 39],⟨areaIndex (4,5,9),true,(3471/8000)⟩⟩,
   .regular ⟨.polynomial 49,[377, 12, 374, 367, 8],⟨areaIndex (0,1,7),true,(144119/1000000)⟩⟩, .regular ⟨.polynomial 66,[373, 13, 8, 368, 9],⟨areaIndex (0,2,7),true,(203931/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[56, 4, 353, 352, 23],⟨areaIndex (2,4,9),true,(89009/500000)⟩⟩, .regular ⟨.polynomial 3,[375, 346, 9, 354, 280],⟨areaIndex (0,3,9),true,(65331/250000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 343, 369, 5, 332],⟨areaIndex (3,4,8),true,(3223/25000)⟩⟩, .regular ⟨.polynomial 67,[370, 5, 40, 344, 333],⟨areaIndex (4,8,9),true,(84087/500000)⟩⟩,
   .regular ⟨.polynomial 52,[356, 349, 3, 7, 29],⟨areaIndex (2,3,4),true,(178611/1000000)⟩⟩, .regular ⟨.polynomial 68,[29, 346, 10, 35, 27],⟨areaIndex (0,5,8),true,(21359/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21359/125000)⟩, ⟨areaIndex (2,3,4),true,(178611/1000000)⟩, ⟨areaIndex (4,8,9),true,(84087/500000)⟩,
   ⟨areaIndex (3,4,8),true,(3223/25000)⟩, ⟨areaIndex (0,3,9),true,(65331/250000)⟩, ⟨areaIndex (2,4,9),true,(89009/500000)⟩,
   ⟨areaIndex (0,2,7),true,(203931/1000000)⟩, ⟨areaIndex (0,1,7),true,(144119/1000000)⟩, ⟨areaIndex (4,5,9),true,(3471/8000)⟩,
   ⟨areaIndex (3,4,5),true,(78559/250000)⟩, ⟨areaIndex (2,5,9),true,(163129/500000)⟩, ⟨areaIndex (0,4,5),true,(355839/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 73,[359, 8, 10, 351, 291],⟨areaIndex (3,5,9),true,(11551/50000)⟩⟩, .regular ⟨.polynomial 8,[355, 386, 58, 381, 42, 376, 17],⟨areaIndex (1,2,7),true,(13031/50000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 377, 35, 387, 368, 15, 341],⟨areaIndex (1,5,7),true,(41027/125000)⟩⟩, .regular ⟨.polynomial 70,[369, 15, 348, 388, 53, 378, 342],⟨areaIndex (1,7,8),true,(71053/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 8, 348, 389, 41, 379, 342],⟨areaIndex (1,7,9),true,(141647/500000)⟩⟩, .regular ⟨.polynomial 53,[38, 9, 349, 19, 13, 380, 343],⟨areaIndex (4,7,9),true,(15719/62500)⟩⟩,
   .regular ⟨.polynomial 69,[381, 44, 33, 390, 10, 372, 339],⟨areaIndex (0,7,9),true,(42583/250000)⟩⟩, .regular ⟨.polynomial 15,[364, 57, 361, 46, 43, 373, 341],⟨areaIndex (5,7,8),true,(117963/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[393, 41, 21, 374, 391, 30, 340],⟨areaIndex (0,4,7),true,(175669/1000000)⟩⟩, .regular ⟨.polynomial 18,[394, 356, 49, 382, 392, 12, 347],⟨areaIndex (1,4,8),true,(42451/250000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 354, 361, 367, 369, 43, 301],⟨areaIndex (3,5,7),true,(174653/1000000)⟩⟩, .regular ⟨.polynomial 56,[362, 47, 16, 360, 370, 358, 296],⟨areaIndex (5,8,9),true,(174473/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(174473/1000000)⟩, ⟨areaIndex (3,5,7),true,(174653/1000000)⟩, ⟨areaIndex (1,4,8),true,(42451/250000)⟩,
   ⟨areaIndex (0,4,7),true,(175669/1000000)⟩, ⟨areaIndex (5,7,8),true,(117963/1000000)⟩, ⟨areaIndex (0,7,9),true,(42583/250000)⟩,
   ⟨areaIndex (4,7,9),true,(15719/62500)⟩, ⟨areaIndex (1,7,9),true,(141647/500000)⟩, ⟨areaIndex (1,7,8),true,(71053/500000)⟩,
   ⟨areaIndex (1,5,7),true,(41027/125000)⟩, ⟨areaIndex (1,2,7),true,(13031/50000)⟩, ⟨areaIndex (3,5,9),true,(11551/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 57,[397, 356, 387, 49, 19, 11, 347],⟨areaIndex (1,3,7),true,(101239/500000)⟩⟩, .regular ⟨.polynomial 21,[19, 33, 367],⟨areaIndex (0,2,8),true,(457367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[389, 5, 36],⟨areaIndex (0,3,4),true,(472291/1000000)⟩⟩, .regular ⟨.polynomial 24,[388, 15, 362],⟨areaIndex (0,4,5),true,(44609/125000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 9, 10],⟨areaIndex (0,4,9),true,(119501/200000)⟩⟩, .regular ⟨.polynomial 71,[35, 10, 361],⟨areaIndex (0,5,9),true,(97241/200000)⟩⟩,
   .regular ⟨.polynomial 72,[16, 14, 372],⟨areaIndex (1,2,8),true,(247863/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 16, 8],⟨areaIndex (1,3,5),true,(705347/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 384, 367],⟨areaIndex (1,4,5),true,(502657/1000000)⟩⟩, .regular ⟨.polynomial 59,[387, 16, 15],⟨areaIndex (1,4,9),true,(313899/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 17, 366],⟨areaIndex (1,5,9),true,(70451/100000)⟩⟩, .regular ⟨.polynomial 29,[380, 377, 15],⟨areaIndex (2,5,8),true,(303963/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(303963/1000000)⟩, ⟨areaIndex (1,5,9),true,(70451/100000)⟩, ⟨areaIndex (1,4,9),true,(313899/500000)⟩,
   ⟨areaIndex (1,4,5),true,(502657/1000000)⟩, ⟨areaIndex (1,3,5),true,(705347/1000000)⟩, ⟨areaIndex (1,2,8),true,(247863/500000)⟩,
   ⟨areaIndex (0,5,9),true,(97241/200000)⟩, ⟨areaIndex (0,4,9),true,(119501/200000)⟩, ⟨areaIndex (0,4,5),true,(44609/125000)⟩,
   ⟨areaIndex (0,3,4),true,(472291/1000000)⟩, ⟨areaIndex (0,2,8),true,(457367/1000000)⟩, ⟨areaIndex (1,3,7),true,(101239/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 60,[27, 373, 371],⟨areaIndex (3,4,5),true,(7873/25000)⟩⟩, .regular ⟨.polynomial 31,[372, 370, 17],⟨areaIndex (4,5,7),true,(303963/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[373, 28, 14],⟨areaIndex (4,5,9),true,(435647/1000000)⟩⟩, .regular ⟨.polynomial 33,[37],⟨areaIndex (4,5,9),false,(336871/500000)⟩⟩,
   .regular ⟨.polynomial 63,[12],⟨areaIndex (0,2,5),true,(44609/125000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,5),false,(17127/25000)⟩⟩,
   .regular ⟨.polynomial 38,[31],⟨areaIndex (2,4,5),false,(821389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[307, 385, 51, 37, 35, 390, 55],⟨areaIndex (3,7,9),true,(32747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, false⟩,[371, 54, 23, 407, 417, 416],⟨areaIndex (0,1,7),true,(72429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[49, 54, 53, 408, 413, 19],⟨areaIndex (0,2,7),true,(102097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[370, 381, 34, 407, 19, 9],⟨areaIndex (3,4,8),true,(64657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[371, 382, 35, 408, 39, 386, 34],⟨areaIndex (3,8,9),true,(71661/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(71661/500000)⟩, ⟨areaIndex (3,4,8),true,(64657/500000)⟩, ⟨areaIndex (0,2,7),true,(102097/500000)⟩,
   ⟨areaIndex (0,1,7),true,(72429/500000)⟩, ⟨areaIndex (3,7,9),true,(32747/250000)⟩, ⟨areaIndex (2,4,5),false,(821389/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(17127/25000)⟩, ⟨areaIndex (0,2,5),true,(44609/125000)⟩, ⟨areaIndex (4,5,9),false,(336871/500000)⟩,
   ⟨areaIndex (4,5,9),true,(435647/1000000)⟩, ⟨areaIndex (4,5,7),true,(303963/1000000)⟩, ⟨areaIndex (3,4,5),true,(7873/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[372, 383, 36, 409, 19, 9],⟨areaIndex (4,8,9),true,(84857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[372, 381, 30, 55, 22, 12, 388],⟨areaIndex (3,4,7),true,(205537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[373, 382, 31, 56, 50, 387, 2],⟨areaIndex (3,7,8),true,(77673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[372, 1, 405, 26, 421, 51, 412],⟨areaIndex (0,7,8),true,(32213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[372, 29, 37, 27, 410, 399, 50],⟨areaIndex (2,7,9),true,(141009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[371, 35, 36, 407, 424, 25, 23],⟨areaIndex (0,5,7),true,(226197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 389, 18, 359, 13, 26],⟨areaIndex (0,5,8),true,(17247/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[15, 31, 6, 390, 382, 381, 47],⟨areaIndex (0,3,8),false,(128409/250000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 4, 398],⟨areaIndex (0,2,8),true,(458259/1000000)⟩⟩, .regular ⟨.polynomial 40,[420, 36, 7],⟨areaIndex (0,3,4),true,(237103/500000)⟩⟩,
   .regular ⟨.polynomial 41,[421, 4, 35],⟨areaIndex (0,3,5),true,(9877/20000)⟩⟩, .regular ⟨.polynomial 42,[422, 7, 8],⟨areaIndex (0,3,8),true,(409411/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(409411/1000000)⟩, ⟨areaIndex (0,3,5),true,(9877/20000)⟩, ⟨areaIndex (0,3,4),true,(237103/500000)⟩,
   ⟨areaIndex (0,2,8),true,(458259/1000000)⟩, ⟨areaIndex (0,3,8),false,(128409/250000)⟩, ⟨areaIndex (0,5,8),true,(17247/100000)⟩,
   ⟨areaIndex (0,5,7),true,(226197/1000000)⟩, ⟨areaIndex (2,7,9),true,(141009/1000000)⟩, ⟨areaIndex (0,7,8),true,(32213/200000)⟩,
   ⟨areaIndex (3,7,8),true,(77673/500000)⟩, ⟨areaIndex (3,4,7),true,(205537/1000000)⟩, ⟨areaIndex (4,8,9),true,(84857/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 64,[421, 5, 395],⟨areaIndex (0,4,5),true,(35847/100000)⟩⟩, .regular ⟨.polynomial 47,[406, 8, 393],⟨areaIndex (2,5,9),true,(327009/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 399, 397],⟨areaIndex (3,4,5),true,(157657/500000)⟩⟩, .regular ⟨.polynomial 65,[398, 14, 39],⟨areaIndex (4,5,9),true,(437187/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[432, 12, 7, 427, 8],⟨areaIndex (0,2,7),true,(205037/1000000)⟩⟩, .regular ⟨.polynomial 50,[54, 3, 412, 411, 23],⟨areaIndex (2,4,9),true,(179467/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[434, 405, 8, 413, 339],⟨areaIndex (0,3,9),true,(131213/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 402, 428, 4, 391],⟨areaIndex (3,4,8),true,(129693/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[429, 4, 39, 403, 392],⟨areaIndex (4,8,9),true,(169967/1000000)⟩⟩, .regular ⟨.polynomial 52,[415, 408, 3, 6, 29],⟨areaIndex (2,3,4),true,(179787/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[29, 405, 9, 34, 27],⟨areaIndex (0,5,8),true,(173061/1000000)⟩⟩, .regular ⟨.polynomial 73,[418, 7, 9, 410, 350],⟨areaIndex (3,5,9),true,(46451/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(46451/200000)⟩, ⟨areaIndex (0,5,8),true,(173061/1000000)⟩, ⟨areaIndex (2,3,4),true,(179787/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(169967/1000000)⟩, ⟨areaIndex (3,4,8),true,(129693/1000000)⟩, ⟨areaIndex (0,3,9),true,(131213/500000)⟩,
   ⟨areaIndex (2,4,9),true,(179467/1000000)⟩, ⟨areaIndex (0,2,7),true,(205037/1000000)⟩, ⟨areaIndex (4,5,9),true,(437187/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(157657/500000)⟩, ⟨areaIndex (2,5,9),true,(327009/1000000)⟩, ⟨areaIndex (0,4,5),true,(35847/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[414, 445, 56, 440, 41, 435, 16],⟨areaIndex (1,2,7),true,(52439/200000)⟩⟩, .regular ⟨.polynomial 9,[40, 436, 35, 446, 427, 14, 400],⟨areaIndex (1,5,7),true,(164853/500000)⟩⟩,
   .regular ⟨.polynomial 70,[428, 14, 407, 447, 52, 437, 401],⟨areaIndex (1,7,8),true,(142649/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 8, 407, 448, 40, 438, 401],⟨areaIndex (1,7,9),true,(57073/200000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 9, 408, 18, 12, 439, 402],⟨areaIndex (4,7,9),true,(253379/1000000)⟩⟩, .regular ⟨.polynomial 69,[440, 43, 33, 449, 10, 431, 398],⟨areaIndex (0,7,9),true,(687/4000)⟩⟩,
   .regular ⟨.polynomial 15,[423, 56, 420, 45, 42, 432, 400],⟨areaIndex (5,7,8),true,(29631/250000)⟩⟩, .regular ⟨.polynomial 17,[452, 41, 20, 433, 450, 29, 399],⟨areaIndex (0,4,7),true,(176599/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[453, 415, 48, 441, 451, 12, 406],⟨areaIndex (1,4,8),true,(17081/100000)⟩⟩, .regular ⟨.polynomial 19,[11, 413, 420, 426, 428, 43, 360],⟨areaIndex (3,5,7),true,(87643/500000)⟩⟩,
   .regular ⟨.polynomial 56,[421, 46, 16, 419, 429, 417, 355],⟨areaIndex (5,8,9),true,(175189/1000000)⟩⟩, .regular ⟨.polynomial 57,[456, 415, 446, 48, 38, 11, 406],⟨areaIndex (1,3,7),true,(203929/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(203929/1000000)⟩, ⟨areaIndex (5,8,9),true,(175189/1000000)⟩, ⟨areaIndex (3,5,7),true,(87643/500000)⟩,
   ⟨areaIndex (1,4,8),true,(17081/100000)⟩, ⟨areaIndex (0,4,7),true,(176599/1000000)⟩, ⟨areaIndex (5,7,8),true,(29631/250000)⟩,
   ⟨areaIndex (0,7,9),true,(687/4000)⟩, ⟨areaIndex (4,7,9),true,(253379/1000000)⟩, ⟨areaIndex (1,7,9),true,(57073/200000)⟩,
   ⟨areaIndex (1,7,8),true,(142649/1000000)⟩, ⟨areaIndex (1,5,7),true,(164853/500000)⟩, ⟨areaIndex (1,2,7),true,(52439/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 21,[19, 32, 426],⟨areaIndex (0,2,8),true,(229551/500000)⟩⟩, .regular ⟨.polynomial 22,[448, 5, 35],⟨areaIndex (0,3,4),true,(7424/15625)⟩⟩,
   .regular ⟨.polynomial 24,[447, 15, 421],⟨areaIndex (0,4,5),true,(359061/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 9, 10],⟨areaIndex (0,4,9),true,(9402/15625)⟩⟩,
   .regular ⟨.polynomial 71,[34, 10, 420],⟨areaIndex (0,5,9),true,(490947/1000000)⟩⟩, .regular ⟨.polynomial 72,[16, 14, 431],⟨areaIndex (1,2,8),true,(124461/250000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 16, 8],⟨areaIndex (1,3,5),true,(708921/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 443, 426],⟨areaIndex (1,4,5),true,(503663/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[446, 16, 15],⟨areaIndex (1,4,9),true,(9871/15625)⟩⟩, .regular ⟨.polynomial 28,[19, 17, 425],⟨areaIndex (1,5,9),true,(708071/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[439, 436, 15],⟨areaIndex (2,5,8),true,(76131/250000)⟩⟩, .regular ⟨.polynomial 60,[27, 432, 430],⟨areaIndex (3,4,5),true,(315693/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(315693/1000000)⟩, ⟨areaIndex (2,5,8),true,(76131/250000)⟩, ⟨areaIndex (1,5,9),true,(708071/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(9871/15625)⟩, ⟨areaIndex (1,4,5),true,(503663/1000000)⟩, ⟨areaIndex (1,3,5),true,(708921/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(124461/250000)⟩, ⟨areaIndex (0,5,9),true,(490947/1000000)⟩, ⟨areaIndex (0,4,9),true,(9402/15625)⟩,
   ⟨areaIndex (0,4,5),true,(359061/1000000)⟩, ⟨areaIndex (0,3,4),true,(7424/15625)⟩, ⟨areaIndex (0,2,8),true,(229551/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 31,[431, 429, 17],⟨areaIndex (4,5,7),true,(76131/250000)⟩⟩, .regular ⟨.polynomial 61,[432, 28, 14],⟨areaIndex (4,5,9),true,(109539/250000)⟩⟩,
   .regular ⟨.polynomial 33,[36],⟨areaIndex (4,5,9),false,(672991/1000000)⟩⟩, .regular ⟨.polynomial 63,[12],⟨areaIndex (0,2,5),true,(359061/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,5),false,(684307/1000000)⟩⟩, .regular ⟨.polynomial 38,[31],⟨areaIndex (2,4,5),false,(820213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[366, 444, 50, 37, 35, 449, 54],⟨areaIndex (3,7,9),true,(16429/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, false⟩,[430, 53, 23, 466, 476, 475],⟨areaIndex (0,1,7),true,(145403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[48, 53, 52, 467, 472, 19],⟨areaIndex (0,2,7),true,(205189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[429, 440, 34, 466, 19, 9],⟨areaIndex (3,4,8),true,(32477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[430, 441, 35, 467, 39, 445, 34],⟨areaIndex (3,8,9),true,(71853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[431, 442, 36, 468, 19, 9],⟨areaIndex (4,8,9),true,(8541/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(8541/50000)⟩, ⟨areaIndex (3,8,9),true,(71853/500000)⟩, ⟨areaIndex (3,4,8),true,(32477/250000)⟩,
   ⟨areaIndex (0,2,7),true,(205189/1000000)⟩, ⟨areaIndex (0,1,7),true,(145403/1000000)⟩, ⟨areaIndex (3,7,9),true,(16429/125000)⟩,
   ⟨areaIndex (2,4,5),false,(820213/1000000)⟩, ⟨areaIndex (2,3,5),false,(684307/1000000)⟩, ⟨areaIndex (0,2,5),true,(359061/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(672991/1000000)⟩, ⟨areaIndex (4,5,9),true,(109539/250000)⟩, ⟨areaIndex (4,5,7),true,(76131/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[431, 440, 30, 54, 22, 12, 447],⟨areaIndex (3,4,7),true,(206633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[432, 441, 31, 55, 49, 446, 2],⟨areaIndex (3,7,8),true,(155981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[431, 1, 464, 26, 480, 50, 471],⟨areaIndex (0,7,8),true,(161431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[431, 29, 37, 27, 469, 458, 49],⟨areaIndex (2,7,9),true,(35377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[430, 35, 36, 466, 483, 25, 23],⟨areaIndex (0,5,7),true,(114063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 448, 18, 418, 13, 26],⟨areaIndex (0,5,8),true,(87011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[15, 31, 6, 449, 441, 440, 47],⟨areaIndex (0,3,8),false,(513291/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 4, 457],⟨areaIndex (0,2,8),true,(22981/50000)⟩⟩,
   .regular ⟨.polynomial 40,[479, 36, 7],⟨areaIndex (0,3,4),true,(59529/125000)⟩⟩, .regular ⟨.polynomial 41,[480, 4, 35],⟨areaIndex (0,3,5),true,(124103/250000)⟩⟩,
   .regular ⟨.polynomial 42,[481, 7, 8],⟨areaIndex (0,3,8),true,(102603/250000)⟩⟩, .regular ⟨.polynomial 64,[480, 5, 454],⟨areaIndex (0,4,5),true,(180011/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(180011/500000)⟩, ⟨areaIndex (0,3,8),true,(102603/250000)⟩, ⟨areaIndex (0,3,5),true,(124103/250000)⟩,
   ⟨areaIndex (0,3,4),true,(59529/125000)⟩, ⟨areaIndex (0,2,8),true,(22981/50000)⟩, ⟨areaIndex (0,3,8),false,(513291/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(87011/500000)⟩, ⟨areaIndex (0,5,7),true,(114063/500000)⟩, ⟨areaIndex (2,7,9),true,(35377/250000)⟩,
   ⟨areaIndex (0,7,8),true,(161431/1000000)⟩, ⟨areaIndex (3,7,8),true,(155981/1000000)⟩, ⟨areaIndex (3,4,7),true,(206633/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 74,[36, 474, 11],⟨areaIndex (1,3,4),true,(251781/500000)⟩⟩, .regular ⟨.polynomial 47,[466, 9, 453],⟨areaIndex (2,5,9),true,(81877/250000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 459, 457],⟨areaIndex (3,4,5),true,(78977/250000)⟩⟩, .regular ⟨.polynomial 65,[458, 15, 40],⟨areaIndex (4,5,9),true,(439009/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[492, 13, 8, 487, 9],⟨areaIndex (0,2,7),true,(205699/1000000)⟩⟩, .regular ⟨.polynomial 50,[55, 3, 472, 471, 24],⟨areaIndex (2,4,9),true,(180363/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[494, 465, 9, 473, 399],⟨areaIndex (0,3,9),true,(131521/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 462, 488, 4, 451],⟨areaIndex (3,4,8),true,(130123/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[489, 4, 40, 463, 452],⟨areaIndex (4,8,9),true,(2137/12500)⟩⟩, .regular ⟨.polynomial 52,[475, 468, 3, 6, 30],⟨areaIndex (2,3,4),true,(180567/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[30, 465, 10, 35, 28],⟨areaIndex (0,5,8),true,(174379/1000000)⟩⟩, .regular ⟨.polynomial 73,[478, 7, 9, 470, 410],⟨areaIndex (3,5,9),true,(232961/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(232961/1000000)⟩, ⟨areaIndex (0,5,8),true,(174379/1000000)⟩, ⟨areaIndex (2,3,4),true,(180567/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2137/12500)⟩, ⟨areaIndex (3,4,8),true,(130123/1000000)⟩, ⟨areaIndex (0,3,9),true,(131521/500000)⟩,
   ⟨areaIndex (2,4,9),true,(180363/1000000)⟩, ⟨areaIndex (0,2,7),true,(205699/1000000)⟩, ⟨areaIndex (4,5,9),true,(439009/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(78977/250000)⟩, ⟨areaIndex (2,5,9),true,(81877/250000)⟩, ⟨areaIndex (1,3,4),true,(251781/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 8,[474, 505, 57, 500, 42, 495, 17],⟨areaIndex (1,2,7),true,(263167/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 496, 36, 506, 487, 15, 460],⟨areaIndex (1,5,7),true,(165289/500000)⟩⟩,
   .regular ⟨.polynomial 70,[488, 15, 467, 507, 53, 497, 461],⟨areaIndex (1,7,8),true,(71477/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 8, 467, 508, 41, 498, 461],⟨areaIndex (1,7,9),true,(286541/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[39, 9, 468, 19, 12, 499, 462],⟨areaIndex (4,7,9),true,(50889/200000)⟩⟩, .regular ⟨.polynomial 69,[500, 44, 34, 509, 10, 491, 458],⟨areaIndex (0,7,9),true,(172539/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[483, 57, 480, 46, 43, 492, 460],⟨areaIndex (5,7,8),true,(118837/1000000)⟩⟩, .regular ⟨.polynomial 17,[512, 42, 21, 493, 510, 30, 459],⟨areaIndex (0,4,7),true,(177149/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[513, 475, 49, 501, 511, 12, 466],⟨areaIndex (1,4,8),true,(21423/125000)⟩⟩, .regular ⟨.polynomial 19,[11, 473, 480, 486, 488, 44, 420],⟨areaIndex (3,5,7),true,(87847/500000)⟩⟩,
   .regular ⟨.polynomial 75,[515, 477, 21, 11, 514, 479, 469],⟨areaIndex (1,5,8),true,(48047/200000)⟩⟩, .regular ⟨.polynomial 56,[482, 48, 17, 480, 490, 478, 416],⟨areaIndex (5,8,9),true,(10977/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(10977/62500)⟩, ⟨areaIndex (1,5,8),true,(48047/200000)⟩, ⟨areaIndex (3,5,7),true,(87847/500000)⟩,
   ⟨areaIndex (1,4,8),true,(21423/125000)⟩, ⟨areaIndex (0,4,7),true,(177149/1000000)⟩, ⟨areaIndex (5,7,8),true,(118837/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(172539/1000000)⟩, ⟨areaIndex (4,7,9),true,(50889/200000)⟩, ⟨areaIndex (1,7,9),true,(286541/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(71477/500000)⟩, ⟨areaIndex (1,5,7),true,(165289/500000)⟩, ⟨areaIndex (1,2,7),true,(263167/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 57,[517, 476, 507, 50, 40, 12, 467],⟨areaIndex (1,3,7),true,(25599/125000)⟩⟩, .regular ⟨.polynomial 21,[20, 34, 487],⟨areaIndex (0,2,8),true,(46013/100000)⟩⟩,
   .regular ⟨.polynomial 22,[509, 6, 37],⟨areaIndex (0,3,4),true,(238391/500000)⟩⟩, .regular ⟨.polynomial 24,[508, 16, 482],⟨areaIndex (0,4,5),true,(360379/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 10, 11],⟨areaIndex (0,4,9),true,(604133/1000000)⟩⟩, .regular ⟨.polynomial 71,[36, 11, 481],⟨areaIndex (0,5,9),true,(98733/200000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 15, 492],⟨areaIndex (1,2,8),true,(499121/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 17, 9],⟨areaIndex (1,3,5),true,(88883/125000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 9, 487],⟨areaIndex (1,4,5),true,(504619/1000000)⟩⟩, .regular ⟨.polynomial 59,[507, 17, 16],⟨areaIndex (1,4,9),true,(316993/500000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 18, 486],⟨areaIndex (1,5,9),true,(710119/1000000)⟩⟩, .regular ⟨.polynomial 29,[500, 497, 16],⟨areaIndex (2,5,8),true,(304837/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(304837/1000000)⟩, ⟨areaIndex (1,5,9),true,(710119/1000000)⟩, ⟨areaIndex (1,4,9),true,(316993/500000)⟩,
   ⟨areaIndex (1,4,5),true,(504619/1000000)⟩, ⟨areaIndex (1,3,5),true,(88883/125000)⟩, ⟨areaIndex (1,2,8),true,(499121/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(98733/200000)⟩, ⟨areaIndex (0,4,9),true,(604133/1000000)⟩, ⟨areaIndex (0,4,5),true,(360379/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(238391/500000)⟩, ⟨areaIndex (0,2,8),true,(46013/100000)⟩, ⟨areaIndex (1,3,7),true,(25599/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 60,[28, 493, 491],⟨areaIndex (3,4,5),true,(316123/1000000)⟩⟩, .regular ⟨.polynomial 31,[492, 490, 18],⟨areaIndex (4,5,7),true,(304837/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[493, 29, 14],⟨areaIndex (4,5,9),true,(54949/125000)⟩⟩, .regular ⟨.polynomial 33,[37],⟨areaIndex (4,5,9),false,(168123/250000)⟩⟩,
   .regular ⟨.polynomial 63,[12],⟨areaIndex (0,2,5),true,(360379/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,5),false,(683877/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[32],⟨areaIndex (2,4,5),false,(819433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[427, 505, 52, 38, 36, 510, 56],⟨areaIndex (3,7,9),true,(65841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, false⟩,[491, 55, 24, 527, 537, 536],⟨areaIndex (0,1,7),true,(5829/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[50, 55, 54, 528, 533, 19],⟨areaIndex (0,2,7),true,(205791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[490, 501, 35, 527, 19, 9],⟨areaIndex (3,4,8),true,(130249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[491, 502, 36, 528, 40, 506, 35],⟨areaIndex (3,8,9),true,(143923/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(143923/1000000)⟩, ⟨areaIndex (3,4,8),true,(130249/1000000)⟩, ⟨areaIndex (0,2,7),true,(205791/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(5829/40000)⟩, ⟨areaIndex (3,7,9),true,(65841/500000)⟩, ⟨areaIndex (2,4,5),false,(819433/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(683877/1000000)⟩, ⟨areaIndex (0,2,5),true,(360379/1000000)⟩, ⟨areaIndex (4,5,9),false,(168123/250000)⟩,
   ⟨areaIndex (4,5,9),true,(54949/125000)⟩, ⟨areaIndex (4,5,7),true,(304837/1000000)⟩, ⟨areaIndex (3,4,5),true,(316123/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[492, 503, 37, 529, 19, 9],⟨areaIndex (4,8,9),true,(171451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[492, 501, 31, 56, 22, 12, 508],⟨areaIndex (3,4,7),true,(103627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[493, 502, 32, 57, 51, 507, 2],⟨areaIndex (3,7,8),true,(156351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[492, 1, 525, 26, 541, 52, 532],⟨areaIndex (0,7,8),true,(161643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[492, 30, 38, 27, 530, 519, 50],⟨areaIndex (2,7,9),true,(141817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[491, 36, 37, 527, 544, 25, 23],⟨areaIndex (0,5,7),true,(45851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 509, 18, 479, 13, 26],⟨areaIndex (0,5,8),true,(34993/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[15, 31, 6, 510, 502, 501, 48],⟨areaIndex (0,3,8),false,(12827/25000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 4, 518],⟨areaIndex (0,2,8),true,(230217/500000)⟩⟩, .regular ⟨.polynomial 40,[540, 37, 7],⟨areaIndex (0,3,4),true,(477403/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[541, 4, 36],⟨areaIndex (0,3,5),true,(497949/1000000)⟩⟩, .regular ⟨.polynomial 42,[542, 7, 8],⟨areaIndex (0,3,8),true,(205497/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(205497/500000)⟩, ⟨areaIndex (0,3,5),true,(497949/1000000)⟩, ⟨areaIndex (0,3,4),true,(477403/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(230217/500000)⟩, ⟨areaIndex (0,3,8),false,(12827/25000)⟩, ⟨areaIndex (0,5,8),true,(34993/200000)⟩,
   ⟨areaIndex (0,5,7),true,(45851/200000)⟩, ⟨areaIndex (2,7,9),true,(141817/1000000)⟩, ⟨areaIndex (0,7,8),true,(161643/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(156351/1000000)⟩, ⟨areaIndex (3,4,7),true,(103627/500000)⟩, ⟨areaIndex (4,8,9),true,(171451/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 64,[541, 5, 515],⟨areaIndex (0,4,5),true,(72193/200000)⟩⟩, .regular ⟨.polynomial 74,[36, 535, 11],⟨areaIndex (1,3,4),true,(252523/500000)⟩⟩,
   .regular ⟨.polynomial 47,[527, 9, 514],⟨areaIndex (2,5,9),true,(327817/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 520, 518],⟨areaIndex (3,4,5),true,(316249/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[519, 15, 40],⟨areaIndex (4,5,9),true,(440083/1000000)⟩⟩, .regular ⟨.polynomial 66,[553, 13, 8, 548, 9],⟨areaIndex (0,2,7),true,(51523/250000)⟩⟩,
   .regular ⟨.polynomial 50,[56, 3, 533, 532, 24],⟨areaIndex (2,4,9),true,(180931/1000000)⟩⟩, .regular ⟨.polynomial 3,[555, 526, 9, 534, 460],⟨areaIndex (0,3,9),true,(131699/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 523, 549, 4, 512],⟨areaIndex (3,4,8),true,(32593/250000)⟩⟩, .regular ⟨.polynomial 67,[550, 4, 40, 524, 513],⟨areaIndex (4,8,9),true,(171531/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[536, 529, 3, 6, 30],⟨areaIndex (2,3,4),true,(181059/1000000)⟩⟩, .regular ⟨.polynomial 68,[30, 526, 10, 35, 28],⟨areaIndex (0,5,8),true,(175183/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(175183/1000000)⟩, ⟨areaIndex (2,3,4),true,(181059/1000000)⟩, ⟨areaIndex (4,8,9),true,(171531/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(32593/250000)⟩, ⟨areaIndex (0,3,9),true,(131699/500000)⟩, ⟨areaIndex (2,4,9),true,(180931/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(51523/250000)⟩, ⟨areaIndex (4,5,9),true,(440083/1000000)⟩, ⟨areaIndex (3,4,5),true,(316249/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(327817/1000000)⟩, ⟨areaIndex (1,3,4),true,(252523/500000)⟩, ⟨areaIndex (0,4,5),true,(72193/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 73,[539, 7, 9, 531, 471],⟨areaIndex (3,5,9),true,(233381/1000000)⟩⟩, .regular ⟨.polynomial 8,[535, 566, 58, 561, 42, 556, 17],⟨areaIndex (1,2,7),true,(131869/500000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 557, 36, 567, 548, 15, 521],⟨areaIndex (1,5,7),true,(16557/50000)⟩⟩, .regular ⟨.polynomial 70,[549, 15, 528, 568, 54, 558, 522],⟨areaIndex (1,7,8),true,(14313/100000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 8, 528, 569, 41, 559, 522],⟨areaIndex (1,7,9),true,(71811/250000)⟩⟩, .regular ⟨.polynomial 11,[530, 565, 539, 19, 502, 560, 21],⟨areaIndex (2,4,7),true,(48837/250000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 10, 530, 20, 13, 561, 524],⟨areaIndex (4,7,9),true,(255061/1000000)⟩⟩, .regular ⟨.polynomial 69,[562, 45, 35, 571, 11, 553, 520],⟨areaIndex (0,7,9),true,(43247/250000)⟩⟩,
   .regular ⟨.polynomial 15,[545, 59, 542, 47, 44, 554, 522],⟨areaIndex (5,7,8),true,(5953/50000)⟩⟩, .regular ⟨.polynomial 17,[574, 43, 22, 555, 572, 31, 521],⟨areaIndex (0,4,7),true,(177467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[575, 537, 50, 563, 573, 13, 528],⟨areaIndex (1,4,8),true,(85863/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 535, 542, 548, 550, 45, 482],⟨areaIndex (3,5,7),true,(87969/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(87969/500000)⟩, ⟨areaIndex (1,4,8),true,(85863/500000)⟩, ⟨areaIndex (0,4,7),true,(177467/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(5953/50000)⟩, ⟨areaIndex (0,7,9),true,(43247/250000)⟩, ⟨areaIndex (4,7,9),true,(255061/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(48837/250000)⟩, ⟨areaIndex (1,7,9),true,(71811/250000)⟩, ⟨areaIndex (1,7,8),true,(14313/100000)⟩,
   ⟨areaIndex (1,5,7),true,(16557/50000)⟩, ⟨areaIndex (1,2,7),true,(131869/500000)⟩, ⟨areaIndex (3,5,9),true,(233381/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 75,[577, 539, 22, 12, 576, 541, 531],⟨areaIndex (1,5,8),true,(60331/250000)⟩⟩, .regular ⟨.polynomial 56,[544, 49, 18, 542, 552, 540, 478],⟨areaIndex (5,8,9),true,(1759/10000)⟩⟩,
   .regular ⟨.polynomial 57,[579, 538, 569, 51, 41, 13, 529],⟨areaIndex (1,3,7),true,(41059/200000)⟩⟩, .regular ⟨.polynomial 22,[570, 5, 37],⟨areaIndex (0,3,4),true,(477721/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[569, 16, 543],⟨areaIndex (0,4,5),true,(361183/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 9, 10],⟨areaIndex (0,4,9),true,(151379/250000)⟩⟩,
   .regular ⟨.polynomial 71,[36, 10, 542],⟨areaIndex (0,5,9),true,(495243/1000000)⟩⟩, .regular ⟨.polynomial 76,[17, 565, 13],⟨areaIndex (1,2,4),true,(276043/500000)⟩⟩,
   .regular ⟨.polynomial 72,[18, 16, 554],⟨areaIndex (1,2,8),true,(124967/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 8, 548],⟨areaIndex (1,4,5),true,(10121/20000)⟩⟩,
   .regular ⟨.polynomial 59,[568, 17, 15],⟨areaIndex (1,4,9),true,(127061/200000)⟩⟩, .regular ⟨.polynomial 28,[20, 18, 547],⟨areaIndex (1,5,9),true,(88923/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(88923/125000)⟩, ⟨areaIndex (1,4,9),true,(127061/200000)⟩, ⟨areaIndex (1,4,5),true,(10121/20000)⟩,
   ⟨areaIndex (1,2,8),true,(124967/250000)⟩, ⟨areaIndex (1,2,4),true,(276043/500000)⟩, ⟨areaIndex (0,5,9),true,(495243/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(151379/250000)⟩, ⟨areaIndex (0,4,5),true,(361183/1000000)⟩, ⟨areaIndex (0,3,4),true,(477721/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(41059/200000)⟩, ⟨areaIndex (5,8,9),true,(1759/10000)⟩, ⟨areaIndex (1,5,8),true,(60331/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 29,[561, 558, 15],⟨areaIndex (2,5,8),true,(15253/50000)⟩⟩, .regular ⟨.polynomial 60,[28, 554, 552],⟨areaIndex (3,4,5),true,(79093/250000)⟩⟩,
   .regular ⟨.polynomial 31,[553, 551, 17],⟨areaIndex (4,5,7),true,(15253/50000)⟩⟩, .regular ⟨.polynomial 61,[554, 29, 13],⟨areaIndex (4,5,9),true,(440431/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[37],⟨areaIndex (4,5,9),false,(672183/1000000)⟩⟩, .regular ⟨.polynomial 63,[12],⟨areaIndex (0,2,5),true,(361183/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,5),false,(170907/250000)⟩⟩, .regular ⟨.polynomial 38,[32],⟨areaIndex (2,4,5),false,(818941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[488, 566, 52, 38, 36, 571, 56],⟨areaIndex (3,7,9),true,(131827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, false⟩,[552, 55, 23, 588, 598, 597],⟨areaIndex (0,1,7),true,(145911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[550, 561, 34, 587, 18, 8],⟨areaIndex (3,4,8),true,(32611/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[551, 562, 35, 588, 39, 566, 34],⟨areaIndex (3,8,9),true,(144051/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(144051/1000000)⟩, ⟨areaIndex (3,4,8),true,(32611/250000)⟩, ⟨areaIndex (0,1,7),true,(145911/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(131827/1000000)⟩, ⟨areaIndex (2,4,5),false,(818941/1000000)⟩, ⟨areaIndex (2,3,5),false,(170907/250000)⟩,
   ⟨areaIndex (0,2,5),true,(361183/1000000)⟩, ⟨areaIndex (4,5,9),false,(672183/1000000)⟩, ⟨areaIndex (4,5,9),true,(440431/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(15253/50000)⟩, ⟨areaIndex (3,4,5),true,(79093/250000)⟩, ⟨areaIndex (2,5,8),true,(15253/50000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[552, 563, 36, 589, 18, 8],⟨areaIndex (4,8,9),true,(21477/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[552, 561, 29, 55, 21, 11, 568],⟨areaIndex (3,4,7),true,(207609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[553, 562, 30, 56, 50, 567, 2],⟨areaIndex (3,7,8),true,(19571/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[552, 1, 585, 24, 601, 51, 592],⟨areaIndex (0,7,8),true,(80883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[552, 28, 37, 25, 590, 579, 49],⟨areaIndex (2,7,9),true,(71001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[551, 34, 36, 587, 604, 24, 22],⟨areaIndex (0,5,7),true,(57483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 569, 17, 539, 12, 25],⟨areaIndex (0,5,8),true,(175559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[14, 29, 6, 570, 562, 561, 47],⟨areaIndex (0,3,8),false,(512953/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[599, 34, 6],⟨areaIndex (0,3,4),true,(119519/250000)⟩⟩, .regular ⟨.polynomial 41,[600, 3, 33],⟨areaIndex (0,3,5),true,(49887/100000)⟩⟩,
   .regular ⟨.polynomial 42,[601, 6, 7],⟨areaIndex (0,3,8),true,(205667/500000)⟩⟩, .regular ⟨.polynomial 64,[600, 4, 574],⟨areaIndex (0,4,5),true,(361559/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(361559/1000000)⟩, ⟨areaIndex (0,3,8),true,(205667/500000)⟩, ⟨areaIndex (0,3,5),true,(49887/100000)⟩,
   ⟨areaIndex (0,3,4),true,(119519/250000)⟩, ⟨areaIndex (0,3,8),false,(512953/1000000)⟩, ⟨areaIndex (0,5,8),true,(175559/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(57483/250000)⟩, ⟨areaIndex (2,7,9),true,(71001/500000)⟩, ⟨areaIndex (0,7,8),true,(80883/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19571/125000)⟩, ⟨areaIndex (3,4,7),true,(207609/1000000)⟩, ⟨areaIndex (4,8,9),true,(21477/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 74,[33, 594, 10],⟨areaIndex (1,3,4),true,(31619/62500)⟩⟩, .regular ⟨.polynomial 47,[586, 8, 573],⟨areaIndex (2,5,9),true,(164001/500000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 579, 577],⟨areaIndex (3,4,5),true,(79111/250000)⟩⟩, .regular ⟨.polynomial 65,[578, 14, 37],⟨areaIndex (4,5,9),true,(110179/250000)⟩⟩,
   .regular ⟨.polynomial 77,[32, 591, 602, 53, 523],⟨areaIndex (1,2,3),true,(111409/500000)⟩⟩, .regular ⟨.polynomial 50,[54, 3, 592, 591, 22],⟨areaIndex (2,4,9),true,(90641/500000)⟩⟩,
   .regular ⟨.polynomial 3,[614, 585, 9, 593, 519],⟨areaIndex (0,3,9),true,(131801/500000)⟩⟩, .regular ⟨.polynomial 78,[2, 586, 6, 594, 520],⟨areaIndex (1,3,9),true,(110737/500000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 583, 609, 5, 572],⟨areaIndex (3,4,8),true,(65257/500000)⟩⟩, .regular ⟨.polynomial 52,[595, 588, 3, 6, 28],⟨areaIndex (2,3,4),true,(2267/12500)⟩⟩,
   .regular ⟨.polynomial 68,[28, 585, 10, 33, 26],⟨areaIndex (0,5,8),true,(175699/1000000)⟩⟩, .regular ⟨.polynomial 73,[598, 7, 9, 590, 530],⟨areaIndex (3,5,9),true,(233629/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(233629/1000000)⟩, ⟨areaIndex (0,5,8),true,(175699/1000000)⟩, ⟨areaIndex (2,3,4),true,(2267/12500)⟩,
   ⟨areaIndex (3,4,8),true,(65257/500000)⟩, ⟨areaIndex (1,3,9),true,(110737/500000)⟩, ⟨areaIndex (0,3,9),true,(131801/500000)⟩,
   ⟨areaIndex (2,4,9),true,(90641/500000)⟩, ⟨areaIndex (1,2,3),true,(111409/500000)⟩, ⟨areaIndex (4,5,9),true,(110179/250000)⟩,
   ⟨areaIndex (3,4,5),true,(79111/250000)⟩, ⟨areaIndex (2,5,9),true,(164001/500000)⟩, ⟨areaIndex (1,3,4),true,(31619/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 8,[594, 625, 56, 620, 39, 615, 16],⟨areaIndex (1,2,7),true,(264073/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 616, 34, 626, 607, 15, 580],⟨areaIndex (1,5,7),true,(331629/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[608, 15, 587, 627, 51, 617, 581],⟨areaIndex (1,7,8),true,(71617/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 8, 587, 628, 39, 618, 581],⟨areaIndex (1,7,9),true,(17983/62500)⟩⟩,
   .regular ⟨.polynomial 11,[589, 624, 598, 19, 561, 619, 20],⟨areaIndex (2,4,7),true,(97759/500000)⟩⟩, .regular ⟨.polynomial 53,[38, 10, 589, 20, 13, 620, 583],⟨areaIndex (4,7,9),true,(127717/500000)⟩⟩,
   .regular ⟨.polynomial 69,[621, 43, 33, 630, 11, 612, 579],⟨areaIndex (0,7,9),true,(693/4000)⟩⟩, .regular ⟨.polynomial 15,[604, 56, 601, 45, 42, 613, 581],⟨areaIndex (5,7,8),true,(119303/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[633, 41, 22, 614, 631, 30, 580],⟨areaIndex (0,4,7),true,(44417/250000)⟩⟩, .regular ⟨.polynomial 19,[11, 593, 600, 606, 608, 42, 540],⟨areaIndex (3,5,7),true,(88049/500000)⟩⟩,
   .regular ⟨.polynomial 57,[635, 594, 625, 46, 36, 10, 585],⟨areaIndex (1,3,7),true,(205599/1000000)⟩⟩, .regular ⟨.polynomial 22,[626, 2, 33],⟨areaIndex (0,3,4),true,(478277/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(478277/1000000)⟩, ⟨areaIndex (1,3,7),true,(205599/1000000)⟩, ⟨areaIndex (3,5,7),true,(88049/500000)⟩,
   ⟨areaIndex (0,4,7),true,(44417/250000)⟩, ⟨areaIndex (5,7,8),true,(119303/1000000)⟩, ⟨areaIndex (0,7,9),true,(693/4000)⟩,
   ⟨areaIndex (4,7,9),true,(127717/500000)⟩, ⟨areaIndex (2,4,7),true,(97759/500000)⟩, ⟨areaIndex (1,7,9),true,(17983/62500)⟩,
   ⟨areaIndex (1,7,8),true,(71617/500000)⟩, ⟨areaIndex (1,5,7),true,(331629/1000000)⟩, ⟨areaIndex (1,2,7),true,(264073/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 23,[627, 30, 2],⟨areaIndex (0,3,5),true,(49903/100000)⟩⟩, .regular ⟨.polynomial 24,[626, 14, 600],⟨areaIndex (0,4,5),true,(361699/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 7, 598],⟨areaIndex (0,5,9),true,(248091/500000)⟩⟩, .regular ⟨.polynomial 76,[14, 621, 10],⟨areaIndex (1,2,4),true,(552591/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 13, 610],⟨areaIndex (1,2,8),true,(500307/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 623, 39],⟨areaIndex (1,3,4),true,(15819/31250)⟩⟩,
   .regular ⟨.polynomial 59,[624, 14, 12],⟨areaIndex (1,4,9),true,(318081/500000)⟩⟩, .regular ⟨.polynomial 60,[22, 608, 606],⟨areaIndex (3,4,5),true,(158257/500000)⟩⟩,
   .regular ⟨.polynomial 31,[607, 605, 12],⟨areaIndex (4,5,7),true,(305303/1000000)⟩⟩, .regular ⟨.polynomial 79,[3],⟨areaIndex (0,1,4),false,(15431/31250)⟩⟩,
   .regular ⟨.polynomial 63,[8],⟨areaIndex (0,2,5),true,(361699/1000000)⟩⟩, .regular ⟨.polynomial 38,[25],⟨areaIndex (2,4,5),false,(10233/12500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(10233/12500)⟩, ⟨areaIndex (0,2,5),true,(361699/1000000)⟩, ⟨areaIndex (0,1,4),false,(15431/31250)⟩,
   ⟨areaIndex (4,5,7),true,(305303/1000000)⟩, ⟨areaIndex (3,4,5),true,(158257/500000)⟩, ⟨areaIndex (1,4,9),true,(318081/500000)⟩,
   ⟨areaIndex (1,3,4),true,(15819/31250)⟩, ⟨areaIndex (1,2,8),true,(500307/1000000)⟩, ⟨areaIndex (1,2,4),true,(552591/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(248091/500000)⟩, ⟨areaIndex (0,4,5),true,(361699/1000000)⟩, ⟨areaIndex (0,3,5),true,(49903/100000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[599, 608, 17, 42, 12, 4, 615],⟨areaIndex (3,4,7),true,(207817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[595, 19, 21, 631, 648, 11, 10],⟨areaIndex (0,5,7),true,(230369/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(230369/1000000)⟩, ⟨areaIndex (3,4,7),true,(207817/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(15431/31250)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(361699/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(478277/1000000)⟩, ⟨areaIndex (0,3,5),true,(49903/100000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(205667/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(230369/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(248091/500000)⟩, ⟨areaIndex (1,2,4),true,(552591/1000000)⟩, ⟨areaIndex (1,2,7),true,(264073/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(500307/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(110737/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(318081/500000)⟩, ⟨areaIndex (1,7,8),true,(71617/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(10233/12500)⟩,
   ⟨areaIndex (2,4,7),true,(97759/500000)⟩, ⟨areaIndex (2,4,8),true,(211069/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(207817/1000000)⟩, ⟨areaIndex (4,5,7),true,(305303/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhhStage0
