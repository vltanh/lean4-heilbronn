module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2917/15625),(721/1000)), ((114347/1000000),(201211/500000)), ((210977/500000),(881577/1000000)), ((305987/500000),(907/1000)), ((292477/1000000),(812067/1000000)), ((305987/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((27563/62500),(853609/1000000)), ((149707/1000000),(571109/1000000)), ((114347/1000000),(135323/200000)), ((41873/125000),(896367/1000000)), ((71/100),(1)), ((121213/1000000),(591983/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(413917797391/500000000000)⟩, ⟨areaIndex (2,4,9),false,(654694182891/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(480379139/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(953344480101/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(86406132831/100000000000)⟩, ⟨areaIndex (1,4,5),false,(812067/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(695934613911/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(989365729/1000000000)⟩, ⟨areaIndex (1,3,4),false,(38832103569/50000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(12708/15625)⟩, ⟨areaIndex (0,3,5),false,(12708/15625)⟩,
   ⟨areaIndex (0,2,9),false,(333280380391/500000000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(706247293101/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(139555209/200000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(119335588109/1000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(292477/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(305987/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(328601083/1000000000)⟩, ⟨areaIndex (0,2,3),true,(91534782211/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(117659089121/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (413917797391/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (654694182891/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480379139/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (953344480101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (86406132831/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (812067/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (695934613911/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989365729/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (38832103569/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (12708/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (12708/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (333280380391/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (706247293101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (139555209/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (119335588109/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (292477/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (305987/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (328601083/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (91534782211/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (117659089121/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 8 1 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 9 0 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 4 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 4 2 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 1 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,5,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(0,3,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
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
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,1,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (5,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 3 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 7 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 7 0 1 4 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 8 1 2 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 9 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,5,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,5,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (3,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation59 : Relation := .fan (1,3,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (3,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 4 5 7 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,4,5,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (5,7,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,4,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 8 1 3 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,5,9) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 8 2 3 4 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (1,3,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (1,4,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 31, 28],⟨areaIndex (5,7,9),false,(160459/250000)⟩⟩, .regular ⟨.polynomial 1,[44, 39, 43, 40, 7],⟨areaIndex (1,5,7),true,(174521/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 39, 57, 48, 15],⟨areaIndex (1,2,4),true,(26583/200000)⟩⟩, .regular ⟨.polynomial 3,[65, 33, 57, 47, 15],⟨areaIndex (1,2,5),true,(109803/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 32, 36, 34, 5],⟨areaIndex (2,5,7),true,(14013/100000)⟩⟩, .regular ⟨.polynomial 5,[66, 30, 58, 46, 13],⟨areaIndex (0,3,9),true,(64203/500000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 23, 45, 25, 5],⟨areaIndex (1,5,8),true,(25169/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 24, 37, 26, 6],⟨areaIndex (2,5,8),true,(60431/500000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 26, 46, 38, 11],⟨areaIndex (2,7,9),true,(94917/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 29, 39, 34, 10],⟨areaIndex (3,5,9),true,(23107/200000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 68, 49, 61, 51, 58, 17],⟨areaIndex (0,8,9),true,(102321/1000000)⟩⟩, .regular ⟨.polynomial 11,[66, 49, 43, 68, 61, 55, 15],⟨areaIndex (0,2,7),true,(3817/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3817/40000)⟩, ⟨areaIndex (0,8,9),true,(102321/1000000)⟩, ⟨areaIndex (3,5,9),true,(23107/200000)⟩,
   ⟨areaIndex (2,7,9),true,(94917/1000000)⟩, ⟨areaIndex (2,5,8),true,(60431/500000)⟩, ⟨areaIndex (1,5,8),true,(25169/200000)⟩,
   ⟨areaIndex (0,3,9),true,(64203/500000)⟩, ⟨areaIndex (2,5,7),true,(14013/100000)⟩, ⟨areaIndex (1,2,5),true,(109803/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(26583/200000)⟩, ⟨areaIndex (1,5,7),true,(174521/1000000)⟩, ⟨areaIndex (5,7,9),false,(160459/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 46, 30, 49, 32, 47, 14],⟨areaIndex (4,7,9),true,(59789/500000)⟩⟩, .regular ⟨.polynomial 13,[51, 68, 60, 10, 70, 45, 14],⟨areaIndex (0,1,7),true,(105191/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 39, 32, 51, 5, 41, 14],⟨areaIndex (3,4,7),true,(60217/500000)⟩⟩, .regular ⟨.polynomial 15,[61, 36, 51, 55, 11, 41, 22],⟨areaIndex (2,4,8),true,(101783/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 56, 55, 42, 57, 37, 23],⟨areaIndex (4,8,9),true,(102321/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 64, 55],⟨areaIndex (0,1,9),true,(291191/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 7, 35],⟨areaIndex (0,5,9),true,(288321/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 12, 40],⟨areaIndex (1,4,5),true,(62369/200000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 52, 5],⟨areaIndex (2,3,4),true,(153217/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 13, 42],⟨areaIndex (2,4,5),true,(63129/200000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 13, 9],⟨areaIndex (2,4,9),true,(61499/200000)⟩⟩, .regular ⟨.polynomial 23,[52, 14, 39],⟨areaIndex (2,8,9),true,(280917/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(280917/1000000)⟩, ⟨areaIndex (2,4,9),true,(61499/200000)⟩, ⟨areaIndex (2,4,5),true,(63129/200000)⟩,
   ⟨areaIndex (2,3,4),true,(153217/500000)⟩, ⟨areaIndex (1,4,5),true,(62369/200000)⟩, ⟨areaIndex (0,5,9),true,(288321/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(291191/1000000)⟩, ⟨areaIndex (4,8,9),true,(102321/1000000)⟩, ⟨areaIndex (2,4,8),true,(101783/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(60217/500000)⟩, ⟨areaIndex (0,1,7),true,(105191/1000000)⟩, ⟨areaIndex (4,7,9),true,(59789/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(138501/200000)⟩⟩, .regular ⟨.polynomial 25,[55],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[72],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 27,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(136871/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[44, 69, 78, 87, 85, 75, 8],⟨areaIndex (2,3,8),true,(29427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[45, 70, 79, 88, 24, 71, 55],⟨areaIndex (3,8,9),true,(122509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[43, 22, 78, 19, 84, 10, 56],⟨areaIndex (3,4,7),true,(9329/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[44, 23, 79, 20, 83, 2, 1],⟨areaIndex (3,7,8),true,(62653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[44, 57, 81, 84, 15, 74, 72],⟨areaIndex (1,8,9),true,(40981/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[45, 58, 82, 85, 81, 57, 52],⟨areaIndex (7,8,9),true,(28567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[45, 52, 24, 83, 88, 62, 60],⟨areaIndex (3,4,8),true,(28567/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(28567/250000)⟩, ⟨areaIndex (7,8,9),true,(28567/250000)⟩, ⟨areaIndex (1,8,9),true,(40981/125000)⟩,
   ⟨areaIndex (3,7,8),true,(62653/500000)⟩, ⟨areaIndex (3,4,7),true,(9329/62500)⟩, ⟨areaIndex (3,8,9),true,(122509/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29427/100000)⟩, ⟨areaIndex (2,3,4),false,(136871/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(138501/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[42, 59, 74, 78, 95, 88, 17],⟨areaIndex (0,5,7),true,(143957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[43, 60, 75, 79, 77, 1, 20],⟨areaIndex (4,7,8),true,(97087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[43, 59, 31, 78, 84, 17, 74],⟨areaIndex (2,3,8),true,(165389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 60, 32, 79, 84, 71, 34],⟨areaIndex (2,7,8),true,(98397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 8, 72, 75, 12, 67],⟨areaIndex (3,5,7),false,(12957/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 9, 73, 76, 41, 31, 61],⟨areaIndex (5,7,9),false,(285461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[14, 66, 34, 3, 88, 15],⟨areaIndex (1,2,8),true,(138927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[44, 30, 34, 75, 105, 103, 25],⟨areaIndex (0,1,7),true,(148119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[45, 31, 35, 76, 17, 24, 83],⟨areaIndex (1,5,7),true,(342713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[46, 32, 36, 77, 2, 85, 11],⟨areaIndex (1,7,8),true,(33687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[47, 33, 37, 78, 24, 76],⟨areaIndex (2,5,7),true,(28869/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[48, 34, 38, 79, 22, 21],⟨areaIndex (4,5,7),false,(537203/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(537203/1000000)⟩, ⟨areaIndex (2,5,7),true,(28869/200000)⟩, ⟨areaIndex (1,7,8),true,(33687/250000)⟩,
   ⟨areaIndex (1,5,7),true,(342713/1000000)⟩, ⟨areaIndex (0,1,7),true,(148119/1000000)⟩, ⟨areaIndex (1,2,8),true,(138927/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(285461/500000)⟩, ⟨areaIndex (3,5,7),false,(12957/20000)⟩, ⟨areaIndex (2,7,8),true,(98397/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(165389/500000)⟩, ⟨areaIndex (4,7,8),true,(97087/1000000)⟩, ⟨areaIndex (0,5,7),true,(143957/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[48, 66, 39, 1, 27, 75, 73],⟨areaIndex (3,4,7),true,(41233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[49, 66, 25, 41, 28, 76, 74],⟨areaIndex (3,4,8),true,(116977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[50, 67, 26, 42, 86, 40],⟨areaIndex (3,5,8),true,(5927/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[10, 70, 18, 0, 97, 24, 96],⟨areaIndex (1,2,8),true,(38919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 71, 14, 73, 112, 111, 8],⟨areaIndex (0,1,8),true,(67371/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[11, 18, 70, 72, 6, 83],⟨areaIndex (2,5,8),true,(136561/1000000)⟩⟩,
   .support 29 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [95, 68] ⟨areaIndex (0,3,9),true,(172467/1000000)⟩, .regular ⟨.polynomial 30,[9, 74],⟨areaIndex (1,5,9),true,(367299/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 75],⟨areaIndex (2,3,5),true,(698247/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 76],⟨areaIndex (2,5,9),true,(698247/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 107, 98],⟨areaIndex (0,1,4),true,(160371/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 106, 97],⟨areaIndex (0,1,9),true,(334119/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(334119/1000000)⟩, ⟨areaIndex (0,1,4),true,(160371/500000)⟩, ⟨areaIndex (2,5,9),true,(698247/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(698247/1000000)⟩, ⟨areaIndex (1,5,9),true,(367299/500000)⟩, ⟨areaIndex (0,3,9),true,(172467/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(136561/1000000)⟩, ⟨areaIndex (0,1,8),true,(67371/500000)⟩, ⟨areaIndex (1,2,8),true,(38919/250000)⟩,
   ⟨areaIndex (3,5,8),true,(5927/62500)⟩, ⟨areaIndex (3,4,8),true,(116977/1000000)⟩, ⟨areaIndex (3,4,7),true,(41233/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[111, 109, 10],⟨areaIndex (0,3,4),true,(302977/1000000)⟩⟩, .regular ⟨.polynomial 36,[64, 16, 99],⟨areaIndex (5,7,9),false,(8088/15625)⟩⟩,
   .regular ⟨.polynomial 37,[97, 94, 13],⟨areaIndex (2,3,4),true,(87733/250000)⟩⟩, .regular ⟨.polynomial 38,[47, 9, 84],⟨areaIndex (2,4,5),true,(20709/62500)⟩⟩,
   .regular ⟨.polynomial 39,[85, 26, 83],⟨areaIndex (4,5,7),true,(283087/1000000)⟩⟩, .regular ⟨.polynomial 40,[84, 82, 30],⟨areaIndex (5,7,9),true,(75067/250000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 57, 98, 8, 67],⟨areaIndex (2,5,7),true,(18403/125000)⟩⟩, .regular ⟨.polynomial 41,[126, 9, 48, 40, 70],⟨areaIndex (0,2,5),true,(152493/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 85, 12, 87, 6],⟨areaIndex (1,5,8),true,(96777/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 86, 15, 59, 69],⟨areaIndex (3,5,8),true,(39/400)⟩⟩,
   .regular ⟨.polynomial 7,[3, 87, 12, 89, 8],⟨areaIndex (2,5,8),true,(1519/10000)⟩⟩, .regular ⟨.polynomial 8,[115, 5, 109, 13, 74],⟨areaIndex (2,7,9),true,(48703/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(48703/500000)⟩, ⟨areaIndex (2,5,8),true,(1519/10000)⟩, ⟨areaIndex (3,5,8),true,(39/400)⟩,
   ⟨areaIndex (1,5,8),true,(96777/500000)⟩, ⟨areaIndex (0,2,5),true,(152493/1000000)⟩, ⟨areaIndex (2,5,7),true,(18403/125000)⟩,
   ⟨areaIndex (5,7,9),true,(75067/250000)⟩, ⟨areaIndex (4,5,7),true,(283087/1000000)⟩, ⟨areaIndex (2,4,5),true,(20709/62500)⟩,
   ⟨areaIndex (2,3,4),true,(87733/250000)⟩, ⟨areaIndex (5,7,9),false,(8088/15625)⟩, ⟨areaIndex (0,3,4),true,(302977/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[113, 92, 16, 97, 76],⟨areaIndex (3,5,9),true,(58799/500000)⟩⟩, .regular ⟨.polynomial 44,[114, 7, 111, 0, 76],⟨areaIndex (3,7,9),true,(49673/500000)⟩⟩,
   .regular ⟨.polynomial 45,[125, 16, 43, 6, 19, 3, 46],⟨areaIndex (0,8,9),true,(30269/250000)⟩⟩, .regular ⟨.polynomial 46,[121, 10, 118, 107, 48, 26, 47],⟨areaIndex (1,4,7),true,(200563/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[122, 97, 19, 116, 49, 26, 83],⟨areaIndex (2,4,8),true,(7803/62500)⟩⟩, .regular ⟨.polynomial 47,[18, 96, 117, 40, 126, 32, 29],⟨areaIndex (0,1,8),true,(69889/500000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 43, 22, 38, 122, 97, 78],⟨areaIndex (1,7,8),true,(136273/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 13, 106, 7, 15, 5, 51],⟨areaIndex (4,7,9),true,(81229/500000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 129, 120],⟨areaIndex (0,1,4),true,(162889/500000)⟩⟩, .regular ⟨.polynomial 51,[132, 129, 11],⟨areaIndex (0,3,5),true,(567/2000)⟩⟩,
   .regular ⟨.polynomial 18,[130, 7, 99],⟨areaIndex (0,5,9),true,(76769/250000)⟩⟩, .regular ⟨.polynomial 52,[125, 121, 9],⟨areaIndex (1,3,9),true,(142673/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(142673/500000)⟩, ⟨areaIndex (0,5,9),true,(76769/250000)⟩, ⟨areaIndex (0,3,5),true,(567/2000)⟩,
   ⟨areaIndex (0,1,4),true,(162889/500000)⟩, ⟨areaIndex (4,7,9),true,(81229/500000)⟩, ⟨areaIndex (1,7,8),true,(136273/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(69889/500000)⟩, ⟨areaIndex (2,4,8),true,(7803/62500)⟩, ⟨areaIndex (1,4,7),true,(200563/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(30269/250000)⟩, ⟨areaIndex (3,7,9),true,(49673/500000)⟩, ⟨areaIndex (3,5,9),true,(58799/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[124, 15, 105],⟨areaIndex (1,4,5),true,(189777/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 123, 5],⟨areaIndex (1,4,9),true,(456021/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[89, 124, 20],⟨areaIndex (1,5,7),false,(560077/1000000)⟩⟩, .regular ⟨.polynomial 54,[42, 125, 21],⟨areaIndex (1,5,9),true,(735981/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 126, 53],⟨areaIndex (1,8,9),true,(343541/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 18, 110],⟨areaIndex (2,4,5),true,(92437/250000)⟩⟩,
   .regular ⟨.polynomial 22,[122, 18, 10],⟨areaIndex (2,4,9),true,(11027/31250)⟩⟩, .regular ⟨.polynomial 23,[51, 19, 56],⟨areaIndex (2,8,9),true,(310071/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 59, 111],⟨areaIndex (3,5,7),true,(157903/500000)⟩⟩, .regular ⟨.polynomial 57,[12],⟨areaIndex (1,3,4),false,(337111/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(157563/250000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(20223/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(20223/31250)⟩, ⟨areaIndex (2,4,9),false,(157563/250000)⟩, ⟨areaIndex (1,3,4),false,(337111/500000)⟩,
   ⟨areaIndex (3,5,7),true,(157903/500000)⟩, ⟨areaIndex (2,8,9),true,(310071/1000000)⟩, ⟨areaIndex (2,4,9),true,(11027/31250)⟩,
   ⟨areaIndex (2,4,5),true,(92437/250000)⟩, ⟨areaIndex (1,8,9),true,(343541/1000000)⟩, ⟨areaIndex (1,5,9),true,(735981/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(560077/1000000)⟩, ⟨areaIndex (1,4,9),true,(456021/1000000)⟩, ⟨areaIndex (1,4,5),true,(189777/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[38],⟨areaIndex (4,5,9),false,(301753/1000000)⟩⟩, .support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [32, 35] ⟨areaIndex (4,5,9),true,(69923/500000)⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(157563/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[114, 139, 148, 21, 44, 15, 124],⟨areaIndex (3,8,9),true,(129227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[111, 30, 148, 151, 147, 26, 34],⟨areaIndex (7,8,9),true,(58713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[111, 118, 26, 149, 40, 128, 126],⟨areaIndex (3,4,8),true,(11701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[111, 137, 144, 147, 142, 25, 0],⟨areaIndex (4,7,8),true,(20097/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[109, 29, 141, 145, 162, 21, 20],⟨areaIndex (0,5,7),true,(18383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[109, 125, 35, 144, 149, 136, 37],⟨areaIndex (2,7,8),true,(99209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[110, 126, 36, 145, 147, 56, 12],⟨areaIndex (3,7,8),true,(135661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[109, 40, 144, 61, 22, 33],⟨areaIndex (3,7,9),true,(20269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 58, 139, 142, 79, 134],⟨areaIndex (3,5,7),false,(156401/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(156401/250000)⟩, ⟨areaIndex (3,7,9),true,(20269/200000)⟩, ⟨areaIndex (3,7,8),true,(135661/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(99209/1000000)⟩, ⟨areaIndex (0,5,7),true,(18383/125000)⟩, ⟨areaIndex (4,7,8),true,(20097/200000)⟩,
   ⟨areaIndex (3,4,8),true,(11701/100000)⟩, ⟨areaIndex (7,8,9),true,(58713/500000)⟩, ⟨areaIndex (3,8,9),true,(129227/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(157563/250000)⟩, ⟨areaIndex (4,5,9),true,(69923/500000)⟩, ⟨areaIndex (4,5,9),false,(301753/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 28, 36, 140, 170, 27, 48],⟨areaIndex (0,1,7),true,(32911/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 29, 37, 141, 82, 24, 21],⟨areaIndex (1,5,7),true,(90493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 30, 38, 142, 58, 150, 21],⟨areaIndex (1,7,8),true,(1169/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[16, 31, 39, 143, 21, 53],⟨areaIndex (2,5,7),true,(80089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[17, 32, 40, 144, 16, 15],⟨areaIndex (4,5,7),false,(124039/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[113, 47, 41, 1, 50, 140, 138],⟨areaIndex (3,4,7),true,(37311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[114, 131, 22, 43, 51, 141, 139],⟨areaIndex (3,4,8),true,(15247/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[115, 132, 23, 44, 58, 42],⟨areaIndex (3,5,8),true,(100019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 135, 10, 0, 162, 89, 161],⟨areaIndex (1,2,8),true,(160983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 136, 14, 138, 36, 176, 8],⟨areaIndex (0,1,8),true,(37511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[56, 17, 135, 137, 6, 60],⟨areaIndex (2,5,8),true,(38557/250000)⟩⟩, .support 29 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [35, 133] ⟨areaIndex (0,3,9),true,(17639/100000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(17639/100000)⟩, ⟨areaIndex (2,5,8),true,(38557/250000)⟩, ⟨areaIndex (0,1,8),true,(37511/250000)⟩,
   ⟨areaIndex (1,2,8),true,(160983/1000000)⟩, ⟨areaIndex (3,5,8),true,(100019/1000000)⟩, ⟨areaIndex (3,4,8),true,(15247/125000)⟩,
   ⟨areaIndex (3,4,7),true,(37311/200000)⟩, ⟨areaIndex (4,5,7),false,(124039/250000)⟩, ⟨areaIndex (2,5,7),true,(80089/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1169/8000)⟩, ⟨areaIndex (1,5,7),true,(90493/250000)⟩, ⟨areaIndex (0,1,7),true,(32911/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[15, 139],⟨areaIndex (2,3,5),true,(699059/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 140],⟨areaIndex (2,5,9),true,(699059/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 171, 162],⟨areaIndex (0,1,4),true,(84011/250000)⟩⟩, .regular ⟨.polynomial 34,[14, 170, 161],⟨areaIndex (0,1,9),true,(70111/200000)⟩⟩,
   .regular ⟨.polynomial 59,[166, 162, 17],⟨areaIndex (1,3,9),true,(57469/200000)⟩⟩, .regular ⟨.polynomial 36,[15, 163, 59],⟨areaIndex (1,5,9),true,(18881/25000)⟩⟩,
   .regular ⟨.polynomial 36,[129, 16, 164],⟨areaIndex (5,7,9),false,(498373/1000000)⟩⟩, .regular ⟨.polynomial 37,[162, 159, 13],⟨areaIndex (2,3,4),true,(74511/200000)⟩⟩,
   .regular ⟨.polynomial 38,[51, 9, 149],⟨areaIndex (2,4,5),true,(93019/250000)⟩⟩, .regular ⟨.polynomial 60,[13, 23, 148],⟨areaIndex (3,5,7),true,(8217/25000)⟩⟩,
   .regular ⟨.polynomial 39,[151, 27, 149],⟨areaIndex (4,5,7),true,(57297/200000)⟩⟩, .regular ⟨.polynomial 40,[150, 148, 30],⟨areaIndex (5,7,9),true,(151713/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(151713/500000)⟩, ⟨areaIndex (4,5,7),true,(57297/200000)⟩, ⟨areaIndex (3,5,7),true,(8217/25000)⟩,
   ⟨areaIndex (2,4,5),true,(93019/250000)⟩, ⟨areaIndex (2,3,4),true,(74511/200000)⟩, ⟨areaIndex (5,7,9),false,(498373/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(18881/25000)⟩, ⟨areaIndex (1,3,9),true,(57469/200000)⟩, ⟨areaIndex (0,1,9),true,(70111/200000)⟩,
   ⟨areaIndex (0,1,4),true,(84011/250000)⟩, ⟨areaIndex (2,5,9),true,(699059/1000000)⟩, ⟨areaIndex (2,3,5),true,(699059/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[3, 60, 164, 10, 37],⟨areaIndex (2,5,7),true,(160657/1000000)⟩⟩, .regular ⟨.polynomial 61,[176, 158, 8, 160, 39],⟨areaIndex (3,5,9),true,(124049/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[193, 12, 51, 107, 137],⟨areaIndex (0,2,5),true,(158061/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 152, 9, 154, 8],⟨areaIndex (1,5,8),true,(208479/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 153, 17, 2, 136],⟨areaIndex (3,5,8),true,(101643/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 154, 15, 156, 10],⟨areaIndex (2,5,8),true,(160429/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[180, 6, 176, 8, 51],⟨areaIndex (3,7,9),true,(328/3125)⟩⟩, .regular ⟨.polynomial 8,[183, 7, 177, 17, 142],⟨areaIndex (2,7,9),true,(97793/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 42, 14, 165, 144],⟨areaIndex (3,5,9),true,(127793/1000000)⟩⟩, .regular ⟨.polynomial 63,[160, 50, 158, 173, 9, 64, 45],⟨areaIndex (7,8,9),true,(122613/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[193, 20, 42, 7, 22, 4, 114],⟨areaIndex (0,8,9),true,(62699/500000)⟩⟩, .regular ⟨.polynomial 46,[189, 12, 186, 175, 116, 29, 115],⟨areaIndex (1,4,7),true,(208259/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(208259/1000000)⟩, ⟨areaIndex (0,8,9),true,(62699/500000)⟩, ⟨areaIndex (7,8,9),true,(122613/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(127793/1000000)⟩, ⟨areaIndex (2,7,9),true,(97793/1000000)⟩, ⟨areaIndex (3,7,9),true,(328/3125)⟩,
   ⟨areaIndex (2,5,8),true,(160429/1000000)⟩, ⟨areaIndex (3,5,8),true,(101643/1000000)⟩, ⟨areaIndex (1,5,8),true,(208479/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(158061/1000000)⟩, ⟨areaIndex (3,5,9),true,(124049/1000000)⟩, ⟨areaIndex (2,5,7),true,(160657/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[190, 165, 23, 184, 117, 29, 151],⟨areaIndex (2,4,8),true,(63167/500000)⟩⟩, .regular ⟨.polynomial 16,[4, 185, 19, 30, 20, 166, 152],⟨areaIndex (4,8,9),true,(66067/500000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 165, 186, 42, 195, 36, 33],⟨areaIndex (0,1,8),true,(79201/500000)⟩⟩, .regular ⟨.polynomial 49,[19, 15, 174, 7, 18, 8, 119],⟨areaIndex (4,7,9),true,(88859/500000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 197, 188],⟨areaIndex (0,1,4),true,(172201/500000)⟩⟩, .regular ⟨.polynomial 18,[197, 6, 166],⟨areaIndex (0,5,9),true,(155699/500000)⟩⟩,
   .regular ⟨.polynomial 52,[192, 188, 11],⟨areaIndex (1,3,9),true,(3637/12500)⟩⟩, .regular ⟨.polynomial 19,[191, 15, 172],⟨areaIndex (1,4,5),true,(394479/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[66, 155, 55],⟨areaIndex (1,4,5),false,(799077/1000000)⟩⟩, .regular ⟨.polynomial 64,[1, 156, 56],⟨areaIndex (1,4,9),false,(860619/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 192, 6],⟨areaIndex (1,4,9),true,(478977/1000000)⟩⟩, .regular ⟨.polynomial 54,[45, 193, 23],⟨areaIndex (1,5,9),true,(379199/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(379199/500000)⟩, ⟨areaIndex (1,4,9),true,(478977/1000000)⟩, ⟨areaIndex (1,4,9),false,(860619/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(799077/1000000)⟩, ⟨areaIndex (1,4,5),true,(394479/1000000)⟩, ⟨areaIndex (1,3,9),true,(3637/12500)⟩,
   ⟨areaIndex (0,5,9),true,(155699/500000)⟩, ⟨areaIndex (0,1,4),true,(172201/500000)⟩, ⟨areaIndex (4,7,9),true,(88859/500000)⟩,
   ⟨areaIndex (0,1,8),true,(79201/500000)⟩, ⟨areaIndex (4,8,9),true,(66067/500000)⟩, ⟨areaIndex (2,4,8),true,(63167/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[45, 194, 14],⟨areaIndex (1,8,9),true,(180869/500000)⟩⟩, .regular ⟨.polynomial 21,[12, 19, 178],⟨areaIndex (2,4,5),true,(379763/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[53, 18, 16],⟨areaIndex (2,8,9),true,(63923/200000)⟩⟩, .regular ⟨.polynomial 56,[22, 53, 178],⟨areaIndex (3,5,7),true,(5161/15625)⟩⟩,
   .regular ⟨.polynomial 65,[179, 177, 18],⟨areaIndex (5,7,9),true,(308613/1000000)⟩⟩, .regular ⟨.polynomial 57,[12],⟨areaIndex (1,3,4),false,(327799/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(620237/1000000)⟩⟩, .regular ⟨.polynomial 25,[41],⟨areaIndex (4,5,9),false,(300941/1000000)⟩⟩,
   .support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [33, 37] ⟨areaIndex (4,5,9),true,(73459/500000)⟩, .regular ⟨.polynomial 28,[37],⟨areaIndex (2,4,5),false,(125489/200000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(620237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[173, 28, 205, 209, 207, 52, 21],⟨areaIndex (4,7,8),true,(102101/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(102101/1000000)⟩, ⟨areaIndex (2,3,4),false,(620237/1000000)⟩, ⟨areaIndex (2,4,5),false,(125489/200000)⟩,
   ⟨areaIndex (4,5,9),true,(73459/500000)⟩, ⟨areaIndex (4,5,9),false,(300941/1000000)⟩, ⟨areaIndex (2,4,9),false,(620237/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(327799/500000)⟩, ⟨areaIndex (5,7,9),true,(308613/1000000)⟩, ⟨areaIndex (3,5,7),true,(5161/15625)⟩,
   ⟨areaIndex (2,8,9),true,(63923/200000)⟩, ⟨areaIndex (2,4,5),true,(379763/1000000)⟩, ⟨areaIndex (1,8,9),true,(180869/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[15, 189, 32, 208, 213, 200, 35],⟨areaIndex (2,7,8),true,(50437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[16, 190, 33, 209, 211, 55, 9],⟨areaIndex (3,7,8),true,(72513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[173, 9, 208, 60, 173],⟨areaIndex (1,5,7),false,(137933/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[174, 10, 209, 61, 215, 49],⟨areaIndex (2,7,9),true,(98299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[175, 11, 210, 62, 21, 31],⟨areaIndex (3,7,9),true,(53327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 59, 205, 208, 145, 200],⟨areaIndex (3,5,7),false,(31053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[11, 26, 2, 206, 236, 25, 50],⟨areaIndex (0,1,7),true,(85731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[12, 27, 3, 207, 148, 23, 19],⟨areaIndex (1,5,7),true,(11537/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[13, 28, 4, 208, 59, 216, 19],⟨areaIndex (1,7,8),true,(76387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[14, 29, 5, 209, 19, 55],⟨areaIndex (2,5,7),true,(33001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[15, 30, 6, 210, 12, 14],⟨areaIndex (4,5,7),false,(479047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[179, 18, 7, 1, 51, 206, 204],⟨areaIndex (3,4,7),true,(6163/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6163/31250)⟩, ⟨areaIndex (4,5,7),false,(479047/1000000)⟩, ⟨areaIndex (2,5,7),true,(33001/200000)⟩,
   ⟨areaIndex (1,7,8),true,(76387/500000)⟩, ⟨areaIndex (1,5,7),true,(11537/31250)⟩, ⟨areaIndex (0,1,7),true,(85731/500000)⟩,
   ⟨areaIndex (3,5,7),false,(31053/50000)⟩, ⟨areaIndex (3,7,9),true,(53327/500000)⟩, ⟨areaIndex (2,7,9),true,(98299/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(137933/250000)⟩, ⟨areaIndex (3,7,8),true,(72513/500000)⟩, ⟨areaIndex (2,7,8),true,(50437/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[180, 197, 21, 42, 52, 207, 205],⟨areaIndex (3,4,8),true,(24881/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[181, 198, 22, 43, 60, 40],⟨areaIndex (3,5,8),true,(51649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 201, 12, 0, 228, 155, 227],⟨areaIndex (1,2,8),true,(32857/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[56, 41, 200, 202, 5, 61],⟨areaIndex (2,5,8),true,(4031/25000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 203],⟨areaIndex (2,3,5),true,(175181/250000)⟩⟩, .regular ⟨.polynomial 32,[16, 204],⟨areaIndex (2,5,9),true,(175181/250000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 233, 224],⟨areaIndex (0,1,9),true,(178731/500000)⟩⟩, .regular ⟨.polynomial 59,[229, 225, 14],⟨areaIndex (1,3,9),true,(146327/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 226, 27],⟨areaIndex (1,5,9),true,(770797/1000000)⟩⟩, .regular ⟨.polynomial 36,[192, 13, 227],⟨areaIndex (5,7,9),false,(491161/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[225, 222, 10],⟨areaIndex (2,3,4),true,(23951/62500)⟩⟩, .regular ⟨.polynomial 38,[46, 7, 212],⟨areaIndex (2,4,5),true,(190287/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(190287/500000)⟩, ⟨areaIndex (2,3,4),true,(23951/62500)⟩, ⟨areaIndex (5,7,9),false,(491161/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(770797/1000000)⟩, ⟨areaIndex (1,3,9),true,(146327/500000)⟩, ⟨areaIndex (0,1,9),true,(178731/500000)⟩,
   ⟨areaIndex (2,5,9),true,(175181/250000)⟩, ⟨areaIndex (2,3,5),true,(175181/250000)⟩, ⟨areaIndex (2,5,8),true,(4031/25000)⟩,
   ⟨areaIndex (1,2,8),true,(32857/200000)⟩, ⟨areaIndex (3,5,8),true,(51649/500000)⟩, ⟨areaIndex (3,4,8),true,(24881/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 66,[224, 20, 44],⟨areaIndex (2,4,9),true,(369017/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 23, 212],⟨areaIndex (3,5,7),true,(85331/250000)⟩⟩,
   .regular ⟨.polynomial 39,[215, 26, 213],⟨areaIndex (4,5,7),true,(288101/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 23, 227, 9, 32],⟨areaIndex (2,5,7),true,(20673/125000)⟩⟩,
   .regular ⟨.polynomial 61,[239, 221, 8, 223, 34],⟨areaIndex (3,5,9),true,(64163/500000)⟩⟩, .regular ⟨.polynomial 67,[256, 36, 47, 21, 200],⟨areaIndex (0,5,7),true,(75347/500000)⟩⟩,
   .regular ⟨.polynomial 6,[22, 215, 9, 217, 8],⟨areaIndex (1,5,8),true,(53963/250000)⟩⟩, .regular ⟨.polynomial 42,[14, 216, 15, 2, 199],⟨areaIndex (3,5,8),true,(51857/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 217, 14, 219, 10],⟨areaIndex (2,5,8),true,(32799/200000)⟩⟩, .regular ⟨.polynomial 62,[243, 40, 239, 7, 30],⟨areaIndex (3,7,9),true,(109553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[246, 41, 240, 16, 205],⟨areaIndex (2,7,9),true,(49231/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 38, 14, 228, 49],⟨areaIndex (3,5,9),true,(133253/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(133253/1000000)⟩, ⟨areaIndex (2,7,9),true,(49231/500000)⟩, ⟨areaIndex (3,7,9),true,(109553/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(32799/200000)⟩, ⟨areaIndex (3,5,8),true,(51857/500000)⟩, ⟨areaIndex (1,5,8),true,(53963/250000)⟩,
   ⟨areaIndex (0,5,7),true,(75347/500000)⟩, ⟨areaIndex (3,5,9),true,(64163/500000)⟩, ⟨areaIndex (2,5,7),true,(20673/125000)⟩,
   ⟨areaIndex (4,5,7),true,(288101/1000000)⟩, ⟨areaIndex (3,5,7),true,(85331/250000)⟩, ⟨areaIndex (2,4,9),true,(369017/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 68,[229, 57, 49, 255, 16, 253, 42],⟨areaIndex (0,8,9),true,(13193/100000)⟩⟩, .regular ⟨.polynomial 63,[224, 12, 222, 237, 44, 60, 39],⟨areaIndex (7,8,9),true,(65309/500000)⟩⟩,
   .regular ⟨.polynomial 46,[252, 11, 249, 238, 179, 26, 178],⟨areaIndex (1,4,7),true,(53009/250000)⟩⟩, .regular ⟨.polynomial 15,[253, 228, 22, 247, 180, 26, 214],⟨areaIndex (2,4,8),true,(5087/40000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 248, 19, 27, 20, 229, 215],⟨areaIndex (4,8,9),true,(34239/250000)⟩⟩, .regular ⟨.polynomial 47,[60, 228, 249, 11, 258, 33, 30],⟨areaIndex (0,1,8),true,(167787/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 49, 237, 7, 18, 8, 182],⟨areaIndex (4,7,9),true,(37291/200000)⟩⟩, .regular ⟨.polynomial 50,[1, 260, 251],⟨areaIndex (0,1,4),true,(353787/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[260, 7, 229],⟨areaIndex (0,5,9),true,(31793/100000)⟩⟩, .regular ⟨.polynomial 52,[255, 251, 11],⟨areaIndex (1,3,9),true,(295553/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[254, 15, 235],⟨areaIndex (1,4,5),true,(100463/250000)⟩⟩, .regular ⟨.polynomial 64,[60, 218, 51],⟨areaIndex (1,4,5),false,(775309/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(775309/1000000)⟩, ⟨areaIndex (1,4,5),true,(100463/250000)⟩, ⟨areaIndex (1,3,9),true,(295553/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(31793/100000)⟩, ⟨areaIndex (0,1,4),true,(353787/1000000)⟩, ⟨areaIndex (4,7,9),true,(37291/200000)⟩,
   ⟨areaIndex (0,1,8),true,(167787/1000000)⟩, ⟨areaIndex (4,8,9),true,(34239/250000)⟩, ⟨areaIndex (2,4,8),true,(5087/40000)⟩,
   ⟨areaIndex (1,4,7),true,(53009/250000)⟩, ⟨areaIndex (7,8,9),true,(65309/500000)⟩, ⟨areaIndex (0,8,9),true,(13193/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 64,[1, 219, 52],⟨areaIndex (1,4,9),false,(426217/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 255, 6],⟨areaIndex (1,4,9),true,(491491/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[41, 256, 12],⟨areaIndex (1,8,9),true,(47049/125000)⟩⟩, .regular ⟨.polynomial 21,[11, 18, 240],⟨areaIndex (2,4,5),true,(38417/100000)⟩⟩,
   .regular ⟨.polynomial 23,[51, 17, 14],⟨areaIndex (2,8,9),true,(164977/500000)⟩⟩, .regular ⟨.polynomial 56,[21, 51, 240],⟨areaIndex (3,5,7),true,(17087/50000)⟩⟩,
   .regular ⟨.polynomial 65,[241, 239, 16],⟨areaIndex (5,7,9),true,(158309/500000)⟩⟩, .regular ⟨.polynomial 57,[11],⟨areaIndex (1,3,4),false,(646213/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(61583/100000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (4,5,9),false,(74819/250000)⟩⟩,
   .support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [31, 36] ⟨areaIndex (4,5,9),true,(74889/500000)⟩, .regular ⟨.polynomial 28,[36],⟨areaIndex (2,4,5),false,(38549/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(38549/62500)⟩, ⟨areaIndex (4,5,9),true,(74889/500000)⟩, ⟨areaIndex (4,5,9),false,(74819/250000)⟩,
   ⟨areaIndex (2,4,9),false,(61583/100000)⟩, ⟨areaIndex (1,3,4),false,(646213/1000000)⟩, ⟨areaIndex (5,7,9),true,(158309/500000)⟩,
   ⟨areaIndex (3,5,7),true,(17087/50000)⟩, ⟨areaIndex (2,8,9),true,(164977/500000)⟩, ⟨areaIndex (2,4,5),true,(38417/100000)⟩,
   ⟨areaIndex (1,8,9),true,(47049/125000)⟩, ⟨areaIndex (1,4,9),true,(491491/1000000)⟩, ⟨areaIndex (1,4,9),false,(426217/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(61583/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[235, 27, 267, 271, 269, 48, 20],⟨areaIndex (4,7,8),true,(10307/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[14, 251, 31, 270, 275, 262, 34],⟨areaIndex (2,7,8),true,(50841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[15, 252, 32, 271, 273, 51, 9],⟨areaIndex (3,7,8),true,(151851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[235, 9, 270, 56, 235],⟨areaIndex (1,5,7),false,(543727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[236, 10, 271, 57, 277, 47],⟨areaIndex (2,7,9),true,(99243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[237, 11, 272, 58, 20, 30],⟨areaIndex (3,7,9),true,(22231/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 55, 267, 270, 207, 262],⟨areaIndex (3,5,7),false,(309507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[11, 25, 2, 268, 298, 24, 49],⟨areaIndex (0,1,7),true,(43741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[12, 26, 3, 269, 210, 22, 48],⟨areaIndex (1,5,7),true,(373067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[13, 27, 4, 270, 55, 278, 19],⟨areaIndex (1,7,8),true,(157379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[14, 28, 5, 271, 19, 53],⟨areaIndex (2,5,7),true,(16773/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(16773/100000)⟩, ⟨areaIndex (1,7,8),true,(157379/1000000)⟩, ⟨areaIndex (1,5,7),true,(373067/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(43741/250000)⟩, ⟨areaIndex (3,5,7),false,(309507/500000)⟩, ⟨areaIndex (3,7,9),true,(22231/200000)⟩,
   ⟨areaIndex (2,7,9),true,(99243/1000000)⟩, ⟨areaIndex (1,5,7),false,(543727/1000000)⟩, ⟨areaIndex (3,7,8),true,(151851/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50841/500000)⟩, ⟨areaIndex (4,7,8),true,(10307/100000)⟩, ⟨areaIndex (2,3,4),false,(61583/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[15, 29, 6, 272, 12, 14],⟨areaIndex (4,5,7),false,(469439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[241, 18, 7, 1, 50, 268, 266],⟨areaIndex (3,4,7),true,(203997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[242, 259, 21, 41, 51, 269, 267],⟨areaIndex (3,4,8),true,(125603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[243, 260, 22, 42, 58, 39],⟨areaIndex (3,5,8),true,(105117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 263, 12, 0, 290, 217, 289],⟨areaIndex (1,2,8),true,(41643/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[55, 39, 262, 264, 5, 59],⟨areaIndex (2,5,8),true,(164439/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 265],⟨areaIndex (2,3,5),true,(175383/250000)⟩⟩, .regular ⟨.polynomial 32,[16, 266],⟨areaIndex (2,5,9),true,(175383/250000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 295, 286],⟨areaIndex (0,1,9),true,(90241/250000)⟩⟩, .regular ⟨.polynomial 59,[291, 287, 14],⟨areaIndex (1,3,9),true,(59431/200000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 288, 27],⟨areaIndex (1,5,9),true,(156537/200000)⟩⟩, .regular ⟨.polynomial 36,[254, 13, 289],⟨areaIndex (5,7,9),false,(243639/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(243639/500000)⟩, ⟨areaIndex (1,5,9),true,(156537/200000)⟩, ⟨areaIndex (1,3,9),true,(59431/200000)⟩,
   ⟨areaIndex (0,1,9),true,(90241/250000)⟩, ⟨areaIndex (2,5,9),true,(175383/250000)⟩, ⟨areaIndex (2,3,5),true,(175383/250000)⟩,
   ⟨areaIndex (2,5,8),true,(164439/1000000)⟩, ⟨areaIndex (1,2,8),true,(41643/250000)⟩, ⟨areaIndex (3,5,8),true,(105117/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(125603/1000000)⟩, ⟨areaIndex (3,4,7),true,(203997/1000000)⟩, ⟨areaIndex (4,5,7),false,(469439/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[287, 284, 10],⟨areaIndex (2,3,4),true,(389997/1000000)⟩⟩, .regular ⟨.polynomial 38,[45, 7, 274],⟨areaIndex (2,4,5),true,(192307/500000)⟩⟩,
   .regular ⟨.polynomial 66,[286, 20, 43],⟨areaIndex (2,4,9),true,(189349/500000)⟩⟩, .regular ⟨.polynomial 60,[11, 23, 274],⟨areaIndex (3,5,7),true,(21873/62500)⟩⟩,
   .regular ⟨.polynomial 39,[277, 26, 275],⟨areaIndex (4,5,7),true,(28907/100000)⟩⟩, .regular ⟨.polynomial 4,[3, 23, 289, 9, 32],⟨areaIndex (2,5,7),true,(41981/250000)⟩⟩,
   .regular ⟨.polynomial 67,[317, 35, 45, 20, 261],⟨areaIndex (0,5,7),true,(1553/10000)⟩⟩, .regular ⟨.polynomial 6,[21, 276, 8, 278, 7],⟨areaIndex (1,5,8),true,(110291/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 277, 14, 56, 260],⟨areaIndex (3,5,8),true,(105279/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 278, 13, 280, 9],⟨areaIndex (2,5,8),true,(165941/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[304, 39, 300, 6, 29],⟨areaIndex (3,7,9),true,(57007/500000)⟩⟩, .regular ⟨.polynomial 8,[307, 40, 301, 15, 266],⟨areaIndex (2,7,9),true,(99321/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(99321/1000000)⟩, ⟨areaIndex (3,7,9),true,(57007/500000)⟩, ⟨areaIndex (2,5,8),true,(165941/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(105279/1000000)⟩, ⟨areaIndex (1,5,8),true,(110291/500000)⟩, ⟨areaIndex (0,5,7),true,(1553/10000)⟩,
   ⟨areaIndex (2,5,7),true,(41981/250000)⟩, ⟨areaIndex (4,5,7),true,(28907/100000)⟩, ⟨areaIndex (3,5,7),true,(21873/62500)⟩,
   ⟨areaIndex (2,4,9),true,(189349/500000)⟩, ⟨areaIndex (2,4,5),true,(192307/500000)⟩, ⟨areaIndex (2,3,4),true,(389997/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 43,[14, 37, 13, 289, 47],⟨areaIndex (3,5,9),true,(68801/500000)⟩⟩, .regular ⟨.polynomial 68,[290, 55, 47, 316, 15, 314, 41],⟨areaIndex (0,8,9),true,(27529/200000)⟩⟩,
   .regular ⟨.polynomial 63,[285, 11, 283, 298, 43, 58, 38],⟨areaIndex (7,8,9),true,(136407/1000000)⟩⟩, .regular ⟨.polynomial 46,[313, 10, 310, 299, 240, 25, 239],⟨areaIndex (1,4,7),true,(10721/50000)⟩⟩,
   .regular ⟨.polynomial 15,[314, 289, 21, 308, 241, 25, 275],⟨areaIndex (2,4,8),true,(127589/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 309, 18, 26, 19, 290, 276],⟨areaIndex (4,8,9),true,(140231/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[58, 289, 310, 11, 319, 32, 29],⟨areaIndex (0,1,8),true,(87381/500000)⟩⟩, .regular ⟨.polynomial 49,[18, 48, 298, 7, 17, 8, 243],⟨areaIndex (4,7,9),true,(12167/62500)⟩⟩,
   .regular ⟨.polynomial 50,[1, 321, 312],⟨areaIndex (0,1,4),true,(180381/500000)⟩⟩, .regular ⟨.polynomial 18,[321, 7, 290],⟨areaIndex (0,5,9),true,(64729/200000)⟩⟩,
   .regular ⟨.polynomial 52,[316, 312, 11],⟨areaIndex (1,3,9),true,(150007/500000)⟩⟩, .regular ⟨.polynomial 19,[315, 15, 296],⟨areaIndex (1,4,5),true,(203291/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(203291/500000)⟩, ⟨areaIndex (1,3,9),true,(150007/500000)⟩, ⟨areaIndex (0,5,9),true,(64729/200000)⟩,
   ⟨areaIndex (0,1,4),true,(180381/500000)⟩, ⟨areaIndex (4,7,9),true,(12167/62500)⟩, ⟨areaIndex (0,1,8),true,(87381/500000)⟩,
   ⟨areaIndex (4,8,9),true,(140231/1000000)⟩, ⟨areaIndex (2,4,8),true,(127589/1000000)⟩, ⟨areaIndex (1,4,7),true,(10721/50000)⟩,
   ⟨areaIndex (7,8,9),true,(136407/1000000)⟩, ⟨areaIndex (0,8,9),true,(27529/200000)⟩, ⟨areaIndex (3,5,9),true,(68801/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 64,[58, 279, 50],⟨areaIndex (1,4,5),false,(76113/100000)⟩⟩, .regular ⟨.polynomial 64,[1, 280, 51],⟨areaIndex (1,4,9),false,(846039/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 316, 6],⟨areaIndex (1,4,9),true,(125523/250000)⟩⟩, .regular ⟨.polynomial 55,[40, 317, 12],⟨areaIndex (1,8,9),true,(193393/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 18, 301],⟨areaIndex (2,4,5),true,(38653/100000)⟩⟩, .regular ⟨.polynomial 23,[50, 17, 14],⟨areaIndex (2,8,9),true,(33741/100000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 50, 301],⟨areaIndex (3,5,7),true,(35013/100000)⟩⟩, .regular ⟨.polynomial 65,[302, 300, 16],⟨areaIndex (5,7,9),true,(322407/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11],⟨areaIndex (1,3,4),false,(319619/500000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(61347/100000)⟩⟩,
   .regular ⟨.polynomial 25,[38],⟨areaIndex (4,5,9),false,(74617/250000)⟩⟩, .support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [30, 35] ⟨areaIndex (4,5,9),true,(151379/1000000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(151379/1000000)⟩, ⟨areaIndex (4,5,9),false,(74617/250000)⟩, ⟨areaIndex (2,4,9),false,(61347/100000)⟩,
   ⟨areaIndex (1,3,4),false,(319619/500000)⟩, ⟨areaIndex (5,7,9),true,(322407/1000000)⟩, ⟨areaIndex (3,5,7),true,(35013/100000)⟩,
   ⟨areaIndex (2,8,9),true,(33741/100000)⟩, ⟨areaIndex (2,4,5),true,(38653/100000)⟩, ⟨areaIndex (1,8,9),true,(193393/500000)⟩,
   ⟨areaIndex (1,4,9),true,(125523/250000)⟩, ⟨areaIndex (1,4,9),false,(846039/1000000)⟩, ⟨areaIndex (1,4,5),false,(76113/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[35],⟨areaIndex (2,4,5),false,(610003/1000000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(61347/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[296, 27, 328, 332, 330, 47, 20],⟨areaIndex (4,7,8),true,(25917/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[14, 312, 31, 331, 336, 323, 33],⟨areaIndex (2,7,8),true,(51077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[15, 313, 32, 332, 334, 50, 9],⟨areaIndex (3,7,8),true,(31317/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[296, 9, 331, 55, 296],⟨areaIndex (1,5,7),false,(268969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[297, 10, 332, 56, 338, 46],⟨areaIndex (2,7,9),true,(49943/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[298, 11, 333, 57, 20, 30],⟨areaIndex (3,7,9),true,(114883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 54, 328, 331, 268, 323],⟨areaIndex (3,5,7),false,(308953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[11, 25, 2, 329, 359, 24, 48],⟨areaIndex (0,1,7),true,(177219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[12, 26, 3, 330, 271, 22, 47],⟨areaIndex (1,5,7),true,(37613/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[13, 27, 4, 331, 54, 339, 19],⟨areaIndex (1,7,8),true,(160883/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(160883/1000000)⟩, ⟨areaIndex (1,5,7),true,(37613/100000)⟩, ⟨areaIndex (0,1,7),true,(177219/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(308953/500000)⟩, ⟨areaIndex (3,7,9),true,(114883/1000000)⟩, ⟨areaIndex (2,7,9),true,(49943/500000)⟩,
   ⟨areaIndex (1,5,7),false,(268969/500000)⟩, ⟨areaIndex (3,7,8),true,(31317/200000)⟩, ⟨areaIndex (2,7,8),true,(51077/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25917/250000)⟩, ⟨areaIndex (2,3,4),false,(61347/100000)⟩, ⟨areaIndex (2,4,5),false,(610003/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[14, 28, 5, 332, 19, 52],⟨areaIndex (2,5,7),true,(33857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[15, 29, 6, 333, 12, 14],⟨areaIndex (4,5,7),false,(231727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[302, 18, 7, 1, 49, 329, 327],⟨areaIndex (3,4,7),true,(208667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[303, 320, 21, 41, 50, 330, 328],⟨areaIndex (3,4,8),true,(31591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[304, 321, 22, 42, 57, 39],⟨areaIndex (3,5,8),true,(106393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 324, 12, 0, 351, 278, 350],⟨areaIndex (1,2,8),true,(168129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[54, 39, 323, 325, 5, 58],⟨areaIndex (2,5,8),true,(831/5000)⟩⟩, .regular ⟨.polynomial 31,[15, 326],⟨areaIndex (2,3,5),true,(175501/250000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 327],⟨areaIndex (2,5,9),true,(175501/250000)⟩⟩, .regular ⟨.polynomial 34,[11, 356, 347],⟨areaIndex (0,1,9),true,(363219/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[352, 348, 14],⟨areaIndex (1,3,9),true,(300883/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 349, 27],⟨areaIndex (1,5,9),true,(791537/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(791537/1000000)⟩, ⟨areaIndex (1,3,9),true,(300883/1000000)⟩, ⟨areaIndex (0,1,9),true,(363219/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(175501/250000)⟩, ⟨areaIndex (2,3,5),true,(175501/250000)⟩, ⟨areaIndex (2,5,8),true,(831/5000)⟩,
   ⟨areaIndex (1,2,8),true,(168129/1000000)⟩, ⟨areaIndex (3,5,8),true,(106393/1000000)⟩, ⟨areaIndex (3,4,8),true,(31591/250000)⟩,
   ⟨areaIndex (3,4,7),true,(208667/1000000)⟩, ⟨areaIndex (4,5,7),false,(231727/500000)⟩, ⟨areaIndex (2,5,7),true,(33857/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[315, 13, 350],⟨areaIndex (5,7,9),false,(96843/200000)⟩⟩, .regular ⟨.polynomial 37,[348, 345, 10],⟨areaIndex (2,3,4),true,(394667/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 7, 335],⟨areaIndex (2,4,5),true,(386789/1000000)⟩⟩, .regular ⟨.polynomial 66,[347, 20, 43],⟨areaIndex (2,4,9),true,(193779/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 23, 335],⟨areaIndex (3,5,7),true,(177989/500000)⟩⟩, .regular ⟨.polynomial 39,[338, 26, 336],⟨areaIndex (4,5,7),true,(72417/250000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 23, 350, 9, 32],⟨areaIndex (2,5,7),true,(84699/500000)⟩⟩, .regular ⟨.polynomial 67,[378, 35, 45, 20, 322],⟨areaIndex (0,5,7),true,(159141/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 337, 8, 339, 7],⟨areaIndex (1,5,8),true,(112133/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 338, 14, 56, 321],⟨areaIndex (3,5,8),true,(106489/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 339, 13, 341, 9],⟨areaIndex (2,5,8),true,(41841/250000)⟩⟩, .regular ⟨.polynomial 62,[365, 39, 361, 6, 29],⟨areaIndex (3,7,9),true,(733/6250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(733/6250)⟩, ⟨areaIndex (2,5,8),true,(41841/250000)⟩, ⟨areaIndex (3,5,8),true,(106489/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(112133/500000)⟩, ⟨areaIndex (0,5,7),true,(159141/1000000)⟩, ⟨areaIndex (2,5,7),true,(84699/500000)⟩,
   ⟨areaIndex (4,5,7),true,(72417/250000)⟩, ⟨areaIndex (3,5,7),true,(177989/500000)⟩, ⟨areaIndex (2,4,9),true,(193779/500000)⟩,
   ⟨areaIndex (2,4,5),true,(386789/1000000)⟩, ⟨areaIndex (2,3,4),true,(394667/1000000)⟩, ⟨areaIndex (5,7,9),false,(96843/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 8,[368, 40, 362, 15, 327],⟨areaIndex (2,7,9),true,(24983/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 37, 13, 350, 47],⟨areaIndex (3,5,9),true,(35211/250000)⟩⟩,
   .regular ⟨.polynomial 68,[351, 55, 47, 377, 15, 375, 41],⟨areaIndex (0,8,9),true,(71123/500000)⟩⟩, .regular ⟨.polynomial 63,[346, 11, 344, 359, 43, 58, 38],⟨areaIndex (7,8,9),true,(1407/10000)⟩⟩,
   .regular ⟨.polynomial 46,[374, 10, 371, 360, 301, 25, 300],⟨areaIndex (1,4,7),true,(5401/25000)⟩⟩, .regular ⟨.polynomial 15,[375, 350, 21, 369, 302, 25, 336],⟨areaIndex (2,4,8),true,(15981/125000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 370, 18, 26, 19, 351, 337],⟨areaIndex (4,8,9),true,(142619/1000000)⟩⟩, .regular ⟨.polynomial 47,[58, 350, 371, 11, 380, 32, 29],⟨areaIndex (0,1,8),true,(44951/250000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 48, 359, 7, 17, 8, 304],⟨areaIndex (4,7,9),true,(4011/20000)⟩⟩, .regular ⟨.polynomial 50,[1, 382, 373],⟨areaIndex (0,1,4),true,(91451/250000)⟩⟩,
   .regular ⟨.polynomial 18,[382, 7, 351],⟨areaIndex (0,5,9),true,(164123/500000)⟩⟩, .regular ⟨.polynomial 52,[377, 373, 11],⟨areaIndex (1,3,9),true,(3791/12500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(3791/12500)⟩, ⟨areaIndex (0,5,9),true,(164123/500000)⟩, ⟨areaIndex (0,1,4),true,(91451/250000)⟩,
   ⟨areaIndex (4,7,9),true,(4011/20000)⟩, ⟨areaIndex (0,1,8),true,(44951/250000)⟩, ⟨areaIndex (4,8,9),true,(142619/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(15981/125000)⟩, ⟨areaIndex (1,4,7),true,(5401/25000)⟩, ⟨areaIndex (7,8,9),true,(1407/10000)⟩,
   ⟨areaIndex (0,8,9),true,(71123/500000)⟩, ⟨areaIndex (3,5,9),true,(35211/250000)⟩, ⟨areaIndex (2,7,9),true,(24983/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 19,[376, 15, 357],⟨areaIndex (1,4,5),true,(205133/500000)⟩⟩, .regular ⟨.polynomial 64,[58, 340, 50],⟨areaIndex (1,4,5),false,(749721/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 341, 51],⟨areaIndex (1,4,9),false,(841547/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 377, 6],⟨areaIndex (1,4,9),true,(50959/100000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 378, 12],⟨areaIndex (1,8,9),true,(394583/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 18, 362],⟨areaIndex (2,4,5),true,(97053/250000)⟩⟩,
   .regular ⟨.polynomial 23,[50, 17, 14],⟨areaIndex (2,8,9),true,(171393/500000)⟩⟩, .regular ⟨.polynomial 56,[21, 50, 362],⟨areaIndex (3,5,7),true,(178037/500000)⟩⟩,
   .regular ⟨.polynomial 65,[363, 361, 16],⟨areaIndex (5,7,9),true,(3267/10000)⟩⟩, .regular ⟨.polynomial 57,[11],⟨areaIndex (1,3,4),false,(158549/250000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(152947/250000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (4,5,9),false,(74499/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(74499/250000)⟩, ⟨areaIndex (2,4,9),false,(152947/250000)⟩, ⟨areaIndex (1,3,4),false,(158549/250000)⟩,
   ⟨areaIndex (5,7,9),true,(3267/10000)⟩, ⟨areaIndex (3,5,7),true,(178037/500000)⟩, ⟨areaIndex (2,8,9),true,(171393/500000)⟩,
   ⟨areaIndex (2,4,5),true,(97053/250000)⟩, ⟨areaIndex (1,8,9),true,(394583/1000000)⟩, ⟨areaIndex (1,4,9),true,(50959/100000)⟩,
   ⟨areaIndex (1,4,9),false,(841547/1000000)⟩, ⟨areaIndex (1,4,5),false,(749721/1000000)⟩, ⟨areaIndex (1,4,5),true,(205133/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [30, 35] ⟨areaIndex (4,5,9),true,(152559/1000000)⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (2,4,5),false,(605333/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (2,3,4),false,(152947/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[357, 27, 389, 393, 391, 47, 20],⟨areaIndex (4,7,8),true,(104089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[14, 373, 31, 392, 397, 384, 33],⟨areaIndex (2,7,8),true,(25619/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[15, 374, 32, 393, 395, 50, 9],⟨areaIndex (3,7,8),true,(160233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[357, 9, 392, 55, 413, 19],⟨areaIndex (0,5,7),true,(1291/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[358, 10, 393, 56, 358],⟨areaIndex (1,5,7),false,(106729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[359, 11, 394, 57, 400, 47],⟨areaIndex (2,7,9),true,(100351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[360, 12, 395, 58, 21, 31],⟨areaIndex (3,7,9),true,(11767/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 55, 390, 393, 330, 385],⟨areaIndex (3,5,7),false,(617111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 26, 2, 391, 421, 25, 49],⟨areaIndex (0,1,7),true,(22353/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(22353/125000)⟩, ⟨areaIndex (3,5,7),false,(617111/1000000)⟩, ⟨areaIndex (3,7,9),true,(11767/100000)⟩,
   ⟨areaIndex (2,7,9),true,(100351/1000000)⟩, ⟨areaIndex (1,5,7),false,(106729/200000)⟩, ⟨areaIndex (0,5,7),true,(1291/8000)⟩,
   ⟨areaIndex (3,7,8),true,(160233/1000000)⟩, ⟨areaIndex (2,7,8),true,(25619/250000)⟩, ⟨areaIndex (4,7,8),true,(104089/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(152947/250000)⟩, ⟨areaIndex (2,4,5),false,(605333/1000000)⟩, ⟨areaIndex (4,5,9),true,(152559/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[13, 27, 3, 392, 333, 23, 48],⟨areaIndex (1,5,7),true,(378443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[14, 28, 4, 393, 55, 401, 20],⟨areaIndex (1,7,8),true,(10217/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[15, 29, 5, 394, 20, 53],⟨areaIndex (2,5,7),true,(21299/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[16, 30, 6, 395, 13, 15],⟨areaIndex (4,5,7),false,(229661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[364, 19, 7, 1, 50, 391, 389],⟨areaIndex (3,4,7),true,(4241/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[365, 382, 22, 42, 51, 392, 390],⟨areaIndex (3,4,8),true,(126889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[366, 383, 23, 43, 58, 40],⟨areaIndex (3,5,8),true,(53669/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 386, 13, 0, 413, 340, 412],⟨areaIndex (1,2,8),true,(6773/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[55, 40, 385, 387, 13, 33],⟨areaIndex (0,5,8),true,(47019/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[56, 41, 386, 388, 6, 60],⟨areaIndex (2,5,8),true,(33511/200000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 389],⟨areaIndex (2,3,5),true,(351163/500000)⟩⟩, .regular ⟨.polynomial 32,[18, 390],⟨areaIndex (2,5,9),true,(351163/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(351163/500000)⟩, ⟨areaIndex (2,3,5),true,(351163/500000)⟩, ⟨areaIndex (2,5,8),true,(33511/200000)⟩,
   ⟨areaIndex (0,5,8),true,(47019/500000)⟩, ⟨areaIndex (1,2,8),true,(6773/40000)⟩, ⟨areaIndex (3,5,8),true,(53669/500000)⟩,
   ⟨areaIndex (3,4,8),true,(126889/1000000)⟩, ⟨areaIndex (3,4,7),true,(4241/20000)⟩, ⟨areaIndex (4,5,7),false,(229661/500000)⟩,
   ⟨areaIndex (2,5,7),true,(21299/125000)⟩, ⟨areaIndex (1,7,8),true,(10217/62500)⟩, ⟨areaIndex (1,5,7),true,(378443/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[12, 419, 410],⟨areaIndex (0,1,9),true,(45603/125000)⟩⟩, .regular ⟨.polynomial 69,[4, 46, 390],⟨areaIndex (0,5,9),true,(82321/250000)⟩⟩,
   .regular ⟨.polynomial 59,[416, 412, 16],⟨areaIndex (1,3,9),true,(30367/100000)⟩⟩, .regular ⟨.polynomial 36,[14, 413, 30],⟨areaIndex (1,5,9),true,(798143/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[379, 15, 414],⟨areaIndex (5,7,9),false,(240951/500000)⟩⟩, .regular ⟨.polynomial 37,[412, 409, 12],⟨areaIndex (2,3,4),true,(7961/20000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 8, 399],⟨areaIndex (2,4,5),true,(388403/1000000)⟩⟩, .regular ⟨.polynomial 66,[411, 22, 46],⟨areaIndex (2,4,9),true,(393901/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 26, 399],⟨areaIndex (3,5,7),true,(360571/1000000)⟩⟩, .regular ⟨.polynomial 39,[402, 29, 400],⟨areaIndex (4,5,7),true,(290089/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 25, 414, 10, 35],⟨areaIndex (2,5,7),true,(21309/125000)⟩⟩, .regular ⟨.polynomial 67,[442, 38, 9, 22, 386],⟨areaIndex (0,5,7),true,(162583/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(162583/1000000)⟩, ⟨areaIndex (2,5,7),true,(21309/125000)⟩, ⟨areaIndex (4,5,7),true,(290089/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(360571/1000000)⟩, ⟨areaIndex (2,4,9),true,(393901/1000000)⟩, ⟨areaIndex (2,4,5),true,(388403/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7961/20000)⟩, ⟨areaIndex (5,7,9),false,(240951/500000)⟩, ⟨areaIndex (1,5,9),true,(798143/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(30367/100000)⟩, ⟨areaIndex (0,5,9),true,(82321/250000)⟩, ⟨areaIndex (0,1,9),true,(45603/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 70,[0, 401, 10, 403, 7],⟨areaIndex (0,5,8),true,(94923/1000000)⟩⟩, .regular ⟨.polynomial 6,[24, 402, 9, 404, 8],⟨areaIndex (1,5,8),true,(227063/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 403, 16, 60, 386],⟨areaIndex (3,5,8),true,(107407/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 404, 15, 406, 10],⟨areaIndex (2,5,8),true,(168437/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[430, 43, 426, 7, 32],⟨areaIndex (3,7,9),true,(29943/250000)⟩⟩, .regular ⟨.polynomial 8,[433, 44, 427, 17, 392],⟨areaIndex (2,7,9),true,(50191/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 41, 14, 415, 51],⟨areaIndex (3,5,9),true,(143253/1000000)⟩⟩, .regular ⟨.polynomial 68,[416, 59, 51, 442, 16, 440, 45],⟨areaIndex (0,8,9),true,(233/1600)⟩⟩,
   .regular ⟨.polynomial 71,[14, 6, 419, 24, 21, 432, 42],⟨areaIndex (1,3,8),true,(11329/40000)⟩⟩, .regular ⟨.polynomial 63,[412, 13, 410, 425, 48, 63, 43],⟨areaIndex (7,8,9),true,(35951/250000)⟩⟩,
   .regular ⟨.polynomial 46,[440, 12, 437, 426, 367, 29, 366],⟨areaIndex (1,4,7),true,(21721/100000)⟩⟩, .regular ⟨.polynomial 15,[441, 416, 24, 435, 368, 29, 402],⟨areaIndex (2,4,8),true,(64013/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(64013/500000)⟩, ⟨areaIndex (1,4,7),true,(21721/100000)⟩, ⟨areaIndex (7,8,9),true,(35951/250000)⟩,
   ⟨areaIndex (1,3,8),true,(11329/40000)⟩, ⟨areaIndex (0,8,9),true,(233/1600)⟩, ⟨areaIndex (3,5,9),true,(143253/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(50191/500000)⟩, ⟨areaIndex (3,7,9),true,(29943/250000)⟩, ⟨areaIndex (2,5,8),true,(168437/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(107407/1000000)⟩, ⟨areaIndex (1,5,8),true,(227063/1000000)⟩, ⟨areaIndex (0,5,8),true,(94923/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 16,[5, 436, 20, 30, 21, 417, 403],⟨areaIndex (4,8,9),true,(72187/500000)⟩⟩, .regular ⟨.polynomial 47,[63, 416, 437, 13, 446, 36, 33],⟨areaIndex (0,1,8),true,(183607/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 53, 425, 8, 19, 9, 370],⟨areaIndex (4,7,9),true,(204959/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 448, 439],⟨areaIndex (0,1,4),true,(369607/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 8, 417],⟨areaIndex (0,5,9),true,(83387/250000)⟩⟩, .regular ⟨.polynomial 52,[443, 439, 12],⟨areaIndex (1,3,9),true,(76443/250000)⟩⟩,
   .regular ⟨.polynomial 19,[442, 16, 423],⟨areaIndex (1,4,5),true,(413063/1000000)⟩⟩, .regular ⟨.polynomial 64,[63, 406, 55],⟨areaIndex (1,4,5),false,(741751/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 407, 56],⟨areaIndex (1,4,9),false,(419139/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 443, 6],⟨areaIndex (1,4,9),true,(515169/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 444, 12],⟨areaIndex (1,8,9),true,(100069/250000)⟩⟩, .regular ⟨.polynomial 21,[11, 19, 428],⟨areaIndex (2,4,5),true,(389463/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(389463/1000000)⟩, ⟨areaIndex (1,8,9),true,(100069/250000)⟩, ⟨areaIndex (1,4,9),true,(515169/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(419139/500000)⟩, ⟨areaIndex (1,4,5),false,(741751/1000000)⟩, ⟨areaIndex (1,4,5),true,(413063/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(76443/250000)⟩, ⟨areaIndex (0,5,9),true,(83387/250000)⟩, ⟨areaIndex (0,1,4),true,(369607/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(204959/1000000)⟩, ⟨areaIndex (0,1,8),true,(183607/1000000)⟩, ⟨areaIndex (4,8,9),true,(72187/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[440, 18, 9],⟨areaIndex (2,4,9),true,(398341/1000000)⟩⟩, .regular ⟨.polynomial 23,[56, 19, 15],⟨areaIndex (2,8,9),true,(173331/500000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 56, 429],⟨areaIndex (3,5,7),true,(1127/3125)⟩⟩, .regular ⟨.polynomial 65,[430, 428, 17],⟨areaIndex (5,7,9),true,(82451/250000)⟩⟩,
   .regular ⟨.polynomial 57,[12],⟨areaIndex (1,3,4),false,(630393/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,9),false,(610537/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(601659/1000000)⟩⟩, .regular ⟨.polynomial 25,[43],⟨areaIndex (4,5,9),false,(148837/500000)⟩⟩,
   .support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [34, 39] ⟨areaIndex (4,5,9),true,(153437/1000000)⟩, .regular ⟨.polynomial 28,[9],⟨areaIndex (2,3,4),false,(610537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[424, 29, 456, 460, 458, 52, 21],⟨areaIndex (4,7,8),true,(104393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[15, 440, 33, 459, 464, 451, 36],⟨areaIndex (2,7,8),true,(102713/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102713/1000000)⟩, ⟨areaIndex (4,7,8),true,(104393/1000000)⟩, ⟨areaIndex (2,3,4),false,(610537/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(153437/1000000)⟩, ⟨areaIndex (4,5,9),false,(148837/500000)⟩, ⟨areaIndex (2,4,5),false,(601659/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(610537/1000000)⟩, ⟨areaIndex (1,3,4),false,(630393/1000000)⟩, ⟨areaIndex (5,7,9),true,(82451/250000)⟩,
   ⟨areaIndex (3,5,7),true,(1127/3125)⟩, ⟨areaIndex (2,8,9),true,(173331/500000)⟩, ⟨areaIndex (2,4,9),true,(398341/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[16, 441, 34, 460, 462, 55, 9],⟨areaIndex (3,7,8),true,(162999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[424, 9, 459, 60, 480, 20],⟨areaIndex (0,5,7),true,(164579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[425, 10, 460, 61, 425],⟨areaIndex (1,5,7),false,(530541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[426, 11, 461, 62, 467, 51],⟨areaIndex (2,7,9),true,(20137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 59, 456, 459, 396, 451],⟨areaIndex (3,5,7),false,(616517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[11, 26, 1, 457, 487, 25, 52],⟨areaIndex (0,1,7),true,(180021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[12, 27, 2, 458, 399, 23, 50],⟨areaIndex (1,5,7),true,(380187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[13, 28, 3, 459, 59, 467, 20],⟨areaIndex (1,7,8),true,(41357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[14, 29, 4, 460, 20, 56],⟨areaIndex (2,5,7),true,(21401/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[15, 30, 5, 461, 14, 13],⟨areaIndex (4,5,7),false,(228067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[430, 18, 6, 1, 52, 457, 455],⟨areaIndex (3,4,7),true,(214529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[431, 448, 21, 43, 53, 458, 456],⟨areaIndex (3,4,8),true,(127269/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(127269/1000000)⟩, ⟨areaIndex (3,4,7),true,(214529/1000000)⟩, ⟨areaIndex (4,5,7),false,(228067/500000)⟩,
   ⟨areaIndex (2,5,7),true,(21401/125000)⟩, ⟨areaIndex (1,7,8),true,(41357/250000)⟩, ⟨areaIndex (1,5,7),true,(380187/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(180021/1000000)⟩, ⟨areaIndex (3,5,7),false,(616517/1000000)⟩, ⟨areaIndex (2,7,9),true,(20137/200000)⟩,
   ⟨areaIndex (1,5,7),false,(530541/1000000)⟩, ⟨areaIndex (0,5,7),true,(164579/1000000)⟩, ⟨areaIndex (3,7,8),true,(162999/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[432, 449, 22, 44, 61, 41],⟨areaIndex (3,5,8),true,(108047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[8, 452, 12, 0, 479, 406, 478],⟨areaIndex (1,2,8),true,(170233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[57, 40, 451, 453, 12, 33],⟨areaIndex (0,5,8),true,(96131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[58, 41, 452, 454, 8, 59],⟨areaIndex (1,5,8),true,(1137/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[59, 42, 453, 455, 7, 64],⟨areaIndex (2,5,8),true,(168579/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 456],⟨areaIndex (2,3,5),true,(702563/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 457],⟨areaIndex (2,5,9),true,(702563/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 486, 477],⟨areaIndex (0,1,9),true,(366021/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[5, 48, 457],⟨areaIndex (0,5,9),true,(83689/250000)⟩⟩, .regular ⟨.polynomial 72,[48, 5, 8],⟨areaIndex (1,3,5),true,(38667/62500)⟩⟩,
   .regular ⟨.polynomial 36,[15, 480, 30],⟨areaIndex (1,5,9),true,(802991/1000000)⟩⟩, .regular ⟨.polynomial 36,[446, 16, 481],⟨areaIndex (5,7,9),false,(240079/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(240079/500000)⟩, ⟨areaIndex (1,5,9),true,(802991/1000000)⟩, ⟨areaIndex (1,3,5),true,(38667/62500)⟩,
   ⟨areaIndex (0,5,9),true,(83689/250000)⟩, ⟨areaIndex (0,1,9),true,(366021/1000000)⟩, ⟨areaIndex (2,5,9),true,(702563/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702563/1000000)⟩, ⟨areaIndex (2,5,8),true,(168579/1000000)⟩, ⟨areaIndex (1,5,8),true,(1137/5000)⟩,
   ⟨areaIndex (0,5,8),true,(96131/1000000)⟩, ⟨areaIndex (1,2,8),true,(170233/1000000)⟩, ⟨areaIndex (3,5,8),true,(108047/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 37,[479, 476, 13],⟨areaIndex (2,3,4),true,(400529/1000000)⟩⟩, .regular ⟨.polynomial 38,[49, 8, 466],⟨areaIndex (2,4,5),true,(77921/200000)⟩⟩,
   .regular ⟨.polynomial 66,[478, 22, 47],⟨areaIndex (2,4,9),true,(99661/250000)⟩⟩, .regular ⟨.polynomial 60,[14, 26, 466],⟨areaIndex (3,5,7),true,(182023/500000)⟩⟩,
   .regular ⟨.polynomial 39,[469, 29, 467],⟨areaIndex (4,5,7),true,(290393/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 25, 481, 10, 35],⟨areaIndex (2,5,7),true,(42817/250000)⟩⟩,
   .regular ⟨.polynomial 67,[509, 38, 9, 23, 453],⟨areaIndex (0,5,7),true,(165671/1000000)⟩⟩, .regular ⟨.polynomial 70,[0, 468, 10, 470, 7],⟨areaIndex (0,5,8),true,(3877/40000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 469, 9, 471, 8],⟨areaIndex (1,5,8),true,(45833/200000)⟩⟩, .regular ⟨.polynomial 42,[15, 470, 16, 62, 453],⟨areaIndex (3,5,8),true,(54049/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 471, 15, 473, 10],⟨areaIndex (2,5,8),true,(169249/1000000)⟩⟩, .regular ⟨.polynomial 62,[497, 43, 493, 7, 32],⟨areaIndex (3,7,9),true,(60813/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(60813/500000)⟩, ⟨areaIndex (2,5,8),true,(169249/1000000)⟩, ⟨areaIndex (3,5,8),true,(54049/500000)⟩,
   ⟨areaIndex (1,5,8),true,(45833/200000)⟩, ⟨areaIndex (0,5,8),true,(3877/40000)⟩, ⟨areaIndex (0,5,7),true,(165671/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(42817/250000)⟩, ⟨areaIndex (4,5,7),true,(290393/1000000)⟩, ⟨areaIndex (3,5,7),true,(182023/500000)⟩,
   ⟨areaIndex (2,4,9),true,(99661/250000)⟩, ⟨areaIndex (2,4,5),true,(77921/200000)⟩, ⟨areaIndex (2,3,4),true,(400529/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 8,[500, 44, 494, 17, 459],⟨areaIndex (2,7,9),true,(25177/250000)⟩⟩, .regular ⟨.polynomial 43,[55, 40, 14, 482, 52],⟨areaIndex (3,5,9),true,(145053/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[483, 60, 52, 509, 56, 507, 45],⟨areaIndex (0,8,9),true,(148197/1000000)⟩⟩, .regular ⟨.polynomial 71,[14, 6, 486, 25, 21, 499, 44],⟨areaIndex (1,3,8),true,(287467/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[479, 13, 477, 492, 48, 64, 45],⟨areaIndex (7,8,9),true,(146173/1000000)⟩⟩, .regular ⟨.polynomial 46,[507, 12, 19, 493, 434, 30, 433],⟨areaIndex (1,4,7),true,(218753/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[508, 483, 24, 502, 435, 30, 469],⟨areaIndex (2,4,8),true,(32039/250000)⟩⟩, .regular ⟨.polynomial 16,[5, 503, 20, 31, 61, 484, 470],⟨areaIndex (4,8,9),true,(145671/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[64, 483, 504, 13, 513, 37, 34],⟨areaIndex (0,1,8),true,(186651/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 53, 492, 8, 19, 9, 437],⟨areaIndex (4,7,9),true,(208211/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 515, 506],⟨areaIndex (0,1,4),true,(372651/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 8, 484],⟨areaIndex (0,5,9),true,(169061/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(169061/500000)⟩, ⟨areaIndex (0,1,4),true,(372651/1000000)⟩, ⟨areaIndex (4,7,9),true,(208211/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(186651/1000000)⟩, ⟨areaIndex (4,8,9),true,(145671/1000000)⟩, ⟨areaIndex (2,4,8),true,(32039/250000)⟩,
   ⟨areaIndex (1,4,7),true,(218753/1000000)⟩, ⟨areaIndex (7,8,9),true,(146173/1000000)⟩, ⟨areaIndex (1,3,8),true,(287467/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(148197/1000000)⟩, ⟨areaIndex (3,5,9),true,(145053/1000000)⟩, ⟨areaIndex (2,7,9),true,(25177/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 52,[510, 506, 12],⟨areaIndex (1,3,9),true,(153813/500000)⟩⟩, .regular ⟨.polynomial 19,[509, 16, 490],⟨areaIndex (1,4,5),true,(83033/200000)⟩⟩,
   .regular ⟨.polynomial 64,[64, 473, 54],⟨areaIndex (1,4,5),false,(14717/20000)⟩⟩, .regular ⟨.polynomial 64,[1, 474, 55],⟨areaIndex (1,4,9),false,(417927/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 510, 6],⟨areaIndex (1,4,9),true,(129991/250000)⟩⟩, .regular ⟨.polynomial 55,[45, 511, 12],⟨areaIndex (1,8,9),true,(404601/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 19, 495],⟨areaIndex (2,4,5),true,(78081/200000)⟩⟩, .regular ⟨.polynomial 22,[507, 18, 9],⟨areaIndex (2,4,9),true,(401919/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[56, 19, 15],⟨areaIndex (2,8,9),true,(174797/500000)⟩⟩, .regular ⟨.polynomial 56,[23, 56, 496],⟨areaIndex (3,5,7),true,(364097/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[497, 495, 17],⟨areaIndex (5,7,9),true,(332173/1000000)⟩⟩, .regular ⟨.polynomial 57,[12],⟨areaIndex (1,3,4),false,(627349/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(627349/1000000)⟩, ⟨areaIndex (5,7,9),true,(332173/1000000)⟩, ⟨areaIndex (3,5,7),true,(364097/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(174797/500000)⟩, ⟨areaIndex (2,4,9),true,(401919/1000000)⟩, ⟨areaIndex (2,4,5),true,(78081/200000)⟩,
   ⟨areaIndex (1,8,9),true,(404601/1000000)⟩, ⟨areaIndex (1,4,9),true,(129991/250000)⟩, ⟨areaIndex (1,4,9),false,(417927/500000)⟩,
   ⟨areaIndex (1,4,5),false,(14717/20000)⟩, ⟨areaIndex (1,4,5),true,(83033/200000)⟩, ⟨areaIndex (1,3,9),true,(153813/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,9),false,(121919/200000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(598081/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[43],⟨areaIndex (4,5,9),false,(297437/1000000)⟩⟩, .support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [34, 39] ⟨areaIndex (4,5,9),true,(154093/1000000)⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (2,3,4),false,(121919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[491, 29, 523, 527, 525, 53, 21],⟨areaIndex (4,7,8),true,(52309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[15, 507, 33, 526, 531, 518, 36],⟨areaIndex (2,7,8),true,(102891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[16, 508, 34, 527, 529, 56, 9],⟨areaIndex (3,7,8),true,(16511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[491, 9, 526, 61, 547, 20],⟨areaIndex (0,5,7),true,(41811/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[492, 10, 527, 62, 492],⟨areaIndex (1,5,7),false,(132043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,9, true⟩,[493, 11, 528, 63, 493],⟨areaIndex (1,7,9),false,(48197/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[494, 12, 529, 64, 535, 52],⟨areaIndex (2,7,9),true,(100939/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(100939/1000000)⟩, ⟨areaIndex (1,7,9),false,(48197/200000)⟩, ⟨areaIndex (1,5,7),false,(132043/250000)⟩,
   ⟨areaIndex (0,5,7),true,(41811/250000)⟩, ⟨areaIndex (3,7,8),true,(16511/100000)⟩, ⟨areaIndex (2,7,8),true,(102891/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52309/500000)⟩, ⟨areaIndex (2,3,4),false,(121919/200000)⟩, ⟨areaIndex (4,5,9),true,(154093/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(297437/1000000)⟩, ⟨areaIndex (2,4,5),false,(598081/1000000)⟩, ⟨areaIndex (2,4,9),false,(121919/200000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 61, 524, 527, 464, 519],⟨areaIndex (3,5,7),false,(154017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[8, 62, 525, 528, 12, 518],⟨areaIndex (4,7,9),false,(409407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 28, 2, 526, 556, 27, 54],⟨areaIndex (0,1,7),true,(180957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 29, 3, 527, 468, 25, 52],⟨areaIndex (1,5,7),true,(190743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 30, 4, 528, 62, 536, 22],⟨areaIndex (1,7,8),true,(166917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[16, 31, 5, 529, 22, 58],⟨areaIndex (2,5,7),true,(171827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[17, 32, 6, 530, 16, 15],⟨areaIndex (4,5,7),false,(453183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[499, 20, 7, 1, 54, 526, 524],⟨areaIndex (3,4,7),true,(216397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[500, 517, 23, 45, 55, 527, 525],⟨areaIndex (3,4,8),true,(31887/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[501, 518, 24, 46, 63, 43],⟨areaIndex (3,5,8),true,(54291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 521, 14, 0, 548, 475, 547],⟨areaIndex (1,2,8),true,(170927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[59, 42, 520, 522, 14, 35],⟨areaIndex (0,5,8),true,(48941/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(48941/500000)⟩, ⟨areaIndex (1,2,8),true,(170927/1000000)⟩, ⟨areaIndex (3,5,8),true,(54291/500000)⟩,
   ⟨areaIndex (3,4,8),true,(31887/250000)⟩, ⟨areaIndex (3,4,7),true,(216397/1000000)⟩, ⟨areaIndex (4,5,7),false,(453183/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(171827/1000000)⟩, ⟨areaIndex (1,7,8),true,(166917/1000000)⟩, ⟨areaIndex (1,5,7),true,(190743/500000)⟩,
   ⟨areaIndex (0,1,7),true,(180957/1000000)⟩, ⟨areaIndex (4,7,9),false,(409407/1000000)⟩, ⟨areaIndex (3,5,7),false,(154017/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[60, 43, 521, 523, 8, 61],⟨areaIndex (1,5,8),true,(28677/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, true⟩,[61, 44, 522, 524, 508, 14],⟨areaIndex (1,8,9),false,(630721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[62, 45, 523, 525, 8, 67],⟨areaIndex (2,5,8),true,(169357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,4,9, false⟩,[63, 46, 524, 526, 24, 13],⟨areaIndex (4,8,9),false,(37003/125000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 527],⟨areaIndex (2,3,5),true,(702741/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 528],⟨areaIndex (2,5,9),true,(702741/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 557, 548],⟨areaIndex (0,1,9),true,(366957/1000000)⟩⟩, .regular ⟨.polynomial 69,[7, 52, 528],⟨areaIndex (0,5,9),true,(339079/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[52, 7, 10],⟨areaIndex (1,3,5),true,(125093/200000)⟩⟩, .regular ⟨.polynomial 36,[17, 551, 34],⟨areaIndex (1,5,9),true,(806659/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[517, 18, 552],⟨areaIndex (5,7,9),false,(478859/1000000)⟩⟩, .regular ⟨.polynomial 37,[550, 547, 15],⟨areaIndex (2,3,4),true,(402397/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(402397/1000000)⟩, ⟨areaIndex (5,7,9),false,(478859/1000000)⟩, ⟨areaIndex (1,5,9),true,(806659/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(125093/200000)⟩, ⟨areaIndex (0,5,9),true,(339079/1000000)⟩, ⟨areaIndex (0,1,9),true,(366957/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(702741/1000000)⟩, ⟨areaIndex (2,3,5),true,(702741/1000000)⟩, ⟨areaIndex (4,8,9),false,(37003/125000)⟩,
   ⟨areaIndex (2,5,8),true,(169357/1000000)⟩, ⟨areaIndex (1,8,9),false,(630721/1000000)⟩, ⟨areaIndex (1,5,8),true,(28677/125000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 38,[53, 9, 537],⟨areaIndex (2,4,5),true,(390513/1000000)⟩⟩, .regular ⟨.polynomial 66,[549, 25, 51],⟨areaIndex (2,4,9),true,(8043/20000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 30, 537],⟨areaIndex (3,5,7),true,(91673/250000)⟩⟩, .regular ⟨.polynomial 39,[540, 33, 538],⟨areaIndex (4,5,7),true,(145309/500000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 28, 552, 10, 39],⟨areaIndex (2,5,7),true,(5371/31250)⟩⟩, .regular ⟨.polynomial 67,[580, 42, 9, 25, 524],⟨areaIndex (0,5,7),true,(21011/125000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 539, 10, 541, 7],⟨areaIndex (0,5,8),true,(98497/1000000)⟩⟩, .regular ⟨.polynomial 6,[27, 540, 9, 542, 8],⟨areaIndex (1,5,8),true,(230751/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 541, 17, 66, 524],⟨areaIndex (3,5,8),true,(108621/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 542, 15, 544, 10],⟨areaIndex (2,5,8),true,(8493/50000)⟩⟩,
   .regular ⟨.polynomial 62,[568, 47, 564, 7, 36],⟨areaIndex (3,7,9),true,(24611/200000)⟩⟩, .regular ⟨.polynomial 8,[571, 48, 565, 17, 530],⟨areaIndex (2,7,9),true,(100957/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(100957/1000000)⟩, ⟨areaIndex (3,7,9),true,(24611/200000)⟩, ⟨areaIndex (2,5,8),true,(8493/50000)⟩,
   ⟨areaIndex (3,5,8),true,(108621/1000000)⟩, ⟨areaIndex (1,5,8),true,(230751/1000000)⟩, ⟨areaIndex (0,5,8),true,(98497/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(21011/125000)⟩, ⟨areaIndex (2,5,7),true,(5371/31250)⟩, ⟨areaIndex (4,5,7),true,(145309/500000)⟩,
   ⟨areaIndex (3,5,7),true,(91673/250000)⟩, ⟨areaIndex (2,4,9),true,(8043/20000)⟩, ⟨areaIndex (2,4,5),true,(390513/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 43,[59, 44, 14, 553, 56],⟨areaIndex (3,5,9),true,(146463/1000000)⟩⟩, .regular ⟨.polynomial 68,[554, 64, 56, 580, 60, 578, 49],⟨areaIndex (0,8,9),true,(150353/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[549, 12, 547, 562, 51, 67, 48],⟨areaIndex (7,8,9),true,(37043/250000)⟩⟩, .regular ⟨.polynomial 46,[577, 11, 18, 563, 504, 31, 503],⟨areaIndex (1,4,7),true,(110047/500000)⟩⟩,
   .regular ⟨.polynomial 15,[578, 553, 23, 572, 505, 31, 539],⟨areaIndex (2,4,8),true,(128251/1000000)⟩⟩, .regular ⟨.polynomial 47,[66, 552, 573, 11, 582, 37, 34],⟨areaIndex (0,1,8),true,(94627/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 55, 561, 6, 17, 7, 506],⟨areaIndex (4,7,9),true,(13169/62500)⟩⟩, .regular ⟨.polynomial 50,[1, 584, 575],⟨areaIndex (0,1,4),true,(187627/500000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 6, 553],⟨areaIndex (0,5,9),true,(6837/20000)⟩⟩, .regular ⟨.polynomial 52,[579, 575, 10],⟨areaIndex (1,3,9),true,(61811/200000)⟩⟩,
   .regular ⟨.polynomial 19,[578, 14, 559],⟨areaIndex (1,4,5),true,(416751/1000000)⟩⟩, .regular ⟨.polynomial 64,[66, 542, 56],⟨areaIndex (1,4,5),false,(365409/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(365409/500000)⟩, ⟨areaIndex (1,4,5),true,(416751/1000000)⟩, ⟨areaIndex (1,3,9),true,(61811/200000)⟩,
   ⟨areaIndex (0,5,9),true,(6837/20000)⟩, ⟨areaIndex (0,1,4),true,(187627/500000)⟩, ⟨areaIndex (4,7,9),true,(13169/62500)⟩,
   ⟨areaIndex (0,1,8),true,(94627/500000)⟩, ⟨areaIndex (2,4,8),true,(128251/1000000)⟩, ⟨areaIndex (1,4,7),true,(110047/500000)⟩,
   ⟨areaIndex (7,8,9),true,(37043/250000)⟩, ⟨areaIndex (0,8,9),true,(150353/1000000)⟩, ⟨areaIndex (3,5,9),true,(146463/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 53,[8, 578, 5],⟨areaIndex (1,4,9),true,(261899/500000)⟩⟩, .regular ⟨.polynomial 73,[581, 35, 33],⟨areaIndex (1,4,9),false,(166749/200000)⟩⟩,
   .regular ⟨.polynomial 55,[45, 580, 11],⟨areaIndex (1,8,9),true,(408089/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 17, 564],⟨areaIndex (2,4,5),true,(391111/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[576, 16, 9],⟨areaIndex (2,4,9),true,(404661/1000000)⟩⟩, .regular ⟨.polynomial 23,[58, 17, 14],⟨areaIndex (2,8,9),true,(17601/50000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 58, 565],⟨areaIndex (3,5,7),true,(366731/1000000)⟩⟩, .regular ⟨.polynomial 65,[566, 564, 16],⟨areaIndex (5,7,9),true,(83543/250000)⟩⟩,
   .regular ⟨.polynomial 57,[12],⟨areaIndex (1,3,4),false,(312373/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,9),false,(608889/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(595339/1000000)⟩⟩, .regular ⟨.polynomial 25,[41],⟨areaIndex (4,5,9),false,(297259/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(297259/1000000)⟩, ⟨areaIndex (2,4,5),false,(595339/1000000)⟩, ⟨areaIndex (2,4,9),false,(608889/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(312373/500000)⟩, ⟨areaIndex (5,7,9),true,(83543/250000)⟩, ⟨areaIndex (3,5,7),true,(366731/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(17601/50000)⟩, ⟨areaIndex (2,4,9),true,(404661/1000000)⟩, ⟨areaIndex (2,4,5),true,(391111/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(408089/1000000)⟩, ⟨areaIndex (1,4,9),false,(166749/200000)⟩, ⟨areaIndex (1,4,9),true,(261899/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.support 58 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [32, 37] ⟨areaIndex (4,5,9),true,(154581/1000000)⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[13, 574, 29, 593, 598, 585, 32],⟨areaIndex (2,7,8),true,(25759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[14, 575, 30, 594, 596, 54, 7],⟨areaIndex (3,7,8),true,(33359/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[558, 7, 593, 59, 614, 18],⟨areaIndex (0,5,7),true,(10587/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[559, 8, 594, 60, 559],⟨areaIndex (1,5,7),false,(526173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[560, 9, 595, 61, 601, 47],⟨areaIndex (2,7,9),true,(3161/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[8, 23, 0, 590, 620, 22, 47],⟨areaIndex (0,1,7),true,(181733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[9, 24, 1, 591, 532, 20, 45],⟨areaIndex (1,5,7),true,(382477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[10, 25, 2, 592, 57, 600, 17],⟨areaIndex (1,7,8),true,(42023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[11, 26, 3, 593, 17, 51],⟨areaIndex (2,5,7),true,(43077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[12, 27, 4, 594, 11, 10],⟨areaIndex (4,5,7),false,(450911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[563, 15, 5, 1, 47, 590, 588],⟨areaIndex (3,4,7),true,(108947/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(108947/500000)⟩, ⟨areaIndex (4,5,7),false,(450911/1000000)⟩, ⟨areaIndex (2,5,7),true,(43077/250000)⟩,
   ⟨areaIndex (1,7,8),true,(42023/250000)⟩, ⟨areaIndex (1,5,7),true,(382477/1000000)⟩, ⟨areaIndex (0,1,7),true,(181733/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(3161/31250)⟩, ⟨areaIndex (1,5,7),false,(526173/1000000)⟩, ⟨areaIndex (0,5,7),true,(10587/62500)⟩,
   ⟨areaIndex (3,7,8),true,(33359/200000)⟩, ⟨areaIndex (2,7,8),true,(25759/250000)⟩, ⟨areaIndex (4,5,9),true,(154581/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[564, 581, 18, 38, 48, 591, 589],⟨areaIndex (3,4,8),true,(63879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[565, 582, 19, 39, 56, 36],⟨areaIndex (3,5,8),true,(54499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[51, 35, 583, 585, 10, 29],⟨areaIndex (0,5,8),true,(99289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[52, 36, 584, 586, 5, 57],⟨areaIndex (2,5,8),true,(21243/125000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 587],⟨areaIndex (2,3,5),true,(351443/500000)⟩⟩, .regular ⟨.polynomial 32,[15, 588],⟨areaIndex (2,5,9),true,(351443/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 617, 608],⟨areaIndex (0,1,9),true,(367733/1000000)⟩⟩, .regular ⟨.polynomial 69,[4, 41, 588],⟨areaIndex (0,5,9),true,(171321/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 610, 24],⟨areaIndex (1,5,9),true,(809649/1000000)⟩⟩, .regular ⟨.polynomial 36,[576, 13, 611],⟨areaIndex (5,7,9),false,(119467/250000)⟩⟩,
   .regular ⟨.polynomial 37,[609, 606, 10],⟨areaIndex (2,3,4),true,(201947/500000)⟩⟩, .regular ⟨.polynomial 38,[42, 7, 596],⟨areaIndex (2,4,5),true,(78239/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(78239/200000)⟩, ⟨areaIndex (2,3,4),true,(201947/500000)⟩, ⟨areaIndex (5,7,9),false,(119467/250000)⟩,
   ⟨areaIndex (1,5,9),true,(809649/1000000)⟩, ⟨areaIndex (0,5,9),true,(171321/500000)⟩, ⟨areaIndex (0,1,9),true,(367733/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(351443/500000)⟩, ⟨areaIndex (2,3,5),true,(351443/500000)⟩, ⟨areaIndex (2,5,8),true,(21243/125000)⟩,
   ⟨areaIndex (0,5,8),true,(99289/1000000)⟩, ⟨areaIndex (3,5,8),true,(54499/500000)⟩, ⟨areaIndex (3,4,8),true,(63879/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 66,[608, 18, 41],⟨areaIndex (2,4,9),true,(50607/125000)⟩⟩, .regular ⟨.polynomial 60,[11, 22, 596],⟨areaIndex (3,5,7),true,(368793/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 20, 610, 8, 28],⟨areaIndex (2,5,7),true,(21543/125000)⟩⟩, .regular ⟨.polynomial 67,[638, 31, 7, 19, 582],⟨areaIndex (0,5,7),true,(34013/200000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 597, 8, 599, 6],⟨areaIndex (0,5,8),true,(4989/50000)⟩⟩, .regular ⟨.polynomial 6,[21, 598, 8, 600, 7],⟨areaIndex (1,5,8),true,(58001/250000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 599, 12, 601, 8],⟨areaIndex (2,5,8),true,(42583/250000)⟩⟩, .regular ⟨.polynomial 62,[625, 35, 621, 5, 26],⟨areaIndex (3,7,9),true,(124247/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[628, 36, 622, 14, 587],⟨areaIndex (2,7,9),true,(50583/500000)⟩⟩, .regular ⟨.polynomial 43,[47, 32, 12, 610, 43],⟨areaIndex (3,5,9),true,(36903/250000)⟩⟩,
   .regular ⟨.polynomial 68,[611, 52, 45, 637, 48, 635, 37],⟨areaIndex (0,8,9),true,(152151/1000000)⟩⟩, .regular ⟨.polynomial 63,[606, 10, 604, 619, 39, 54, 36],⟨areaIndex (7,8,9),true,(468/3125)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(468/3125)⟩, ⟨areaIndex (0,8,9),true,(152151/1000000)⟩, ⟨areaIndex (3,5,9),true,(36903/250000)⟩,
   ⟨areaIndex (2,7,9),true,(50583/500000)⟩, ⟨areaIndex (3,7,9),true,(124247/1000000)⟩, ⟨areaIndex (2,5,8),true,(42583/250000)⟩,
   ⟨areaIndex (1,5,8),true,(58001/250000)⟩, ⟨areaIndex (0,5,8),true,(4989/50000)⟩, ⟨areaIndex (0,5,7),true,(34013/200000)⟩,
   ⟨areaIndex (2,5,7),true,(21543/125000)⟩, ⟨areaIndex (3,5,7),true,(368793/1000000)⟩, ⟨areaIndex (2,4,9),true,(50607/125000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 15,[634, 609, 19, 628, 561, 23, 595],⟨areaIndex (2,4,8),true,(32081/250000)⟩⟩, .regular ⟨.polynomial 47,[53, 608, 629, 9, 638, 29, 26],⟨areaIndex (0,1,8),true,(191357/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 42, 617, 5, 14, 6, 562],⟨areaIndex (4,7,9),true,(212771/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 640, 631],⟨areaIndex (0,1,4),true,(377357/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 5, 609],⟨areaIndex (0,5,9),true,(344931/1000000)⟩⟩, .regular ⟨.polynomial 52,[635, 631, 9],⟨areaIndex (1,3,9),true,(310247/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[634, 12, 615],⟨areaIndex (1,4,5),true,(104501/250000)⟩⟩, .regular ⟨.polynomial 64,[54, 598, 43],⟨areaIndex (1,4,5),false,(363403/500000)⟩⟩,
   .regular ⟨.polynomial 55,[35, 634, 8],⟨areaIndex (1,8,9),true,(102713/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 14, 618],⟨areaIndex (2,4,5),true,(48957/125000)⟩⟩,
   .regular ⟨.polynomial 22,[630, 13, 7],⟨areaIndex (2,4,9),true,(406937/1000000)⟩⟩, .regular ⟨.polynomial 23,[45, 14, 11],⟨areaIndex (2,8,9),true,(176981/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(176981/500000)⟩, ⟨areaIndex (2,4,9),true,(406937/1000000)⟩, ⟨areaIndex (2,4,5),true,(48957/125000)⟩,
   ⟨areaIndex (1,8,9),true,(102713/250000)⟩, ⟨areaIndex (1,4,5),false,(363403/500000)⟩, ⟨areaIndex (1,4,5),true,(104501/250000)⟩,
   ⟨areaIndex (1,3,9),true,(310247/1000000)⟩, ⟨areaIndex (0,5,9),true,(344931/1000000)⟩, ⟨areaIndex (0,1,4),true,(377357/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(212771/1000000)⟩, ⟨areaIndex (0,1,8),true,(191357/1000000)⟩, ⟨areaIndex (2,4,8),true,(32081/250000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 65,[619, 617, 12],⟨areaIndex (5,7,9),true,(4197/12500)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (1,3,4),false,(622643/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,9),false,(76043/125000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(593063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[8, 625, 22, 644, 650, 29, 35],⟨areaIndex (2,3,8),true,(186553/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[608, 4, 643, 45, 664, 12],⟨areaIndex (0,5,7),true,(85569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[609, 5, 644, 46, 650, 36],⟨areaIndex (2,7,9),true,(101321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[4, 16, 0, 639, 580, 12, 34],⟨areaIndex (1,5,7),true,(383273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[5, 17, 1, 640, 10, 38],⟨areaIndex (2,5,7),true,(43171/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[609, 626, 9, 26, 40, 23],⟨areaIndex (3,5,8),true,(21867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[36, 22, 627, 629, 4, 17],⟨areaIndex (0,5,8),true,(50217/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[37, 23, 628, 630, 3, 38],⟨areaIndex (1,5,8),true,(232159/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(232159/1000000)⟩, ⟨areaIndex (0,5,8),true,(50217/500000)⟩, ⟨areaIndex (3,5,8),true,(21867/200000)⟩,
   ⟨areaIndex (2,5,7),true,(43171/250000)⟩, ⟨areaIndex (1,5,7),true,(383273/1000000)⟩, ⟨areaIndex (2,7,9),true,(101321/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(85569/500000)⟩, ⟨areaIndex (2,3,8),true,(186553/500000)⟩, ⟨areaIndex (2,4,5),false,(593063/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(76043/125000)⟩, ⟨areaIndex (1,3,4),false,(622643/1000000)⟩, ⟨areaIndex (5,7,9),true,(4197/12500)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[38, 24, 629, 631, 3, 42],⟨areaIndex (2,5,8),true,(85199/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(85199/500000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(367733/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(50217/500000)⟩, ⟨areaIndex (0,5,9),true,(344931/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),false,(622643/1000000)⟩, ⟨areaIndex (1,3,9),true,(310247/1000000)⟩, ⟨areaIndex (1,4,5),true,(104501/250000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(232159/1000000)⟩, ⟨areaIndex (1,5,9),true,(809649/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(102713/250000)⟩, ⟨areaIndex (2,3,4),true,(201947/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(186553/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(593063/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(32081/250000)⟩,
   ⟨areaIndex (2,4,9),true,(406937/1000000)⟩, ⟨areaIndex (2,5,8),true,(85199/500000)⟩, ⟨areaIndex (2,5,9),true,(351443/500000)⟩,
   ⟨areaIndex (3,5,8),true,(21867/200000)⟩, ⟨areaIndex (3,7,9),true,(124247/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(4197/12500)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmpStage0
