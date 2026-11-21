module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppmpmH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(632061/1000000)), ((74899/500000),(201211/500000)), ((630783/1000000),(440367/500000)), ((51/80),(907/1000)), ((630783/1000000),(440367/500000)), ((373553/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((96211/200000),(393867/500000)), ((244001/1000000),(17849/31250)), ((74899/500000),(111589/200000)), ((590353/1000000),(893069/1000000)), ((98139/125000),(1)), ((127233/1000000),(523269/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(399418613391/500000000000)⟩, ⟨areaIndex (2,4,5),false,(440367/500000)⟩, ⟨areaIndex (2,3,5),false,(941337181/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(379644524969/500000000000)⟩, ⟨areaIndex (1,4,5),false,(440367/500000)⟩, ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(493034393/500000000)⟩, ⟨areaIndex (1,2,4),false,(91367/125000)⟩, ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩,
   ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩, ⟨areaIndex (0,3,9),false,(779767/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(620833/1000000)⟩, ⟨areaIndex (0,2,4),false,(440367/500000)⟩, ⟨areaIndex (0,2,3),false,(437104562613/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59633/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(175749533567/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(85304936633/500000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(22343591769/62500000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(62895437387/500000000000)⟩, ⟨areaIndex (0,2,4),true,(630783/1000000)⟩, ⟨areaIndex (0,2,3),true,(542119064739/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(49076194389/250000000000)⟩, ⟨areaIndex (0,1,7),true,(128006409133/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(66434327899/200000000000)⟩, ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (399418613391/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941337181/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (379644524969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (331479731467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (493034393/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (91367/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (82869869/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (273394365711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437104562613/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59633/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (175749533567/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (20468627/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (85304936633/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (22343591769/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (62895437387/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (630783/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (542119064739/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (49076194389/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (128006409133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (66434327899/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (208932383367/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 4 1 2 3 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 3 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 9 1 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 2 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 0 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,3,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 0 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 2 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 9 0 3 4 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 48, 17],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 33, 20],⟨areaIndex (2,4,8),false,(347367/500000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 33, 37, 36, 4],⟨areaIndex (2,4,9),true,(103913/1000000)⟩⟩, .regular ⟨.polynomial 3,[37, 33, 36, 35, 1],⟨areaIndex (2,5,7),true,(105351/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 38, 57, 49, 8],⟨areaIndex (0,2,5),true,(3979/31250)⟩⟩, .regular ⟨.polynomial 5,[39, 21, 36, 24, 5],⟨areaIndex (2,5,8),true,(4531/40000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 34, 53, 49, 9],⟨areaIndex (0,2,9),true,(1661/15625)⟩⟩, .regular ⟨.polynomial 7,[43, 67, 47, 62, 51, 61, 15],⟨areaIndex (0,4,7),true,(152729/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 60, 26, 62, 30, 0, 18],⟨areaIndex (3,7,8),true,(3793/40000)⟩⟩, .regular ⟨.polynomial 9,[31, 60, 25, 63, 30, 61, 19],⟨areaIndex (3,8,9),true,(129653/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 58, 33, 67, 50, 59, 21],⟨areaIndex (1,5,7),true,(187357/1000000)⟩⟩, .regular ⟨.polynomial 11,[40, 72, 59, 57, 4, 51, 16],⟨areaIndex (0,2,7),true,(28167/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(28167/250000)⟩, ⟨areaIndex (1,5,7),true,(187357/1000000)⟩, ⟨areaIndex (3,8,9),true,(129653/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3793/40000)⟩, ⟨areaIndex (0,4,7),true,(152729/1000000)⟩, ⟨areaIndex (0,2,9),true,(1661/15625)⟩,
   ⟨areaIndex (2,5,8),true,(4531/40000)⟩, ⟨areaIndex (0,2,5),true,(3979/31250)⟩, ⟨areaIndex (2,5,7),true,(105351/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(103913/1000000)⟩, ⟨areaIndex (2,4,8),false,(347367/500000)⟩, ⟨areaIndex (0,5,7),false,(434833/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[29, 73, 60, 53, 61, 52, 17],⟨areaIndex (0,5,7),true,(49093/250000)⟩⟩, .regular ⟨.polynomial 12,[30, 74, 61, 54, 62, 53, 12],⟨areaIndex (1,3,9),true,(59879/200000)⟩⟩,
   .regular ⟨.polynomial 13,[75, 47, 54, 69, 72, 52, 21],⟨areaIndex (0,3,7),true,(15431/100000)⟩⟩, .regular ⟨.polynomial 14,[69, 9, 40, 10, 67, 52, 16],⟨areaIndex (0,3,8),true,(20581/200000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 12, 42, 61, 56, 50, 18],⟨areaIndex (1,4,7),true,(20749/200000)⟩⟩, .regular ⟨.polynomial 16,[69, 38, 64, 44, 68, 39, 29],⟨areaIndex (4,8,9),true,(6857/50000)⟩⟩,
   .regular ⟨.polynomial 17,[79, 37, 59, 70, 77, 43, 30],⟨areaIndex (1,4,8),true,(36367/200000)⟩⟩, .regular ⟨.polynomial 18,[42, 71, 6, 44, 4, 38, 31],⟨areaIndex (4,7,8),true,(3773/40000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 70, 42],⟨areaIndex (0,3,5),true,(57781/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 69, 41],⟨areaIndex (0,3,9),true,(34031/100000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 70, 39],⟨areaIndex (0,5,9),true,(95593/250000)⟩⟩, .regular ⟨.polynomial 22,[56, 53, 3],⟨areaIndex (2,4,8),true,(11213/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11213/40000)⟩, ⟨areaIndex (0,5,9),true,(95593/250000)⟩, ⟨areaIndex (0,3,9),true,(34031/100000)⟩,
   ⟨areaIndex (0,3,5),true,(57781/200000)⟩, ⟨areaIndex (4,7,8),true,(3773/40000)⟩, ⟨areaIndex (1,4,8),true,(36367/200000)⟩,
   ⟨areaIndex (4,8,9),true,(6857/50000)⟩, ⟨areaIndex (1,4,7),true,(20749/200000)⟩, ⟨areaIndex (0,3,8),true,(20581/200000)⟩,
   ⟨areaIndex (0,3,7),true,(15431/100000)⟩, ⟨areaIndex (1,3,9),true,(59879/200000)⟩, ⟨areaIndex (0,5,7),true,(49093/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[20, 53, 41],⟨areaIndex (2,5,9),true,(291351/1000000)⟩⟩, .regular ⟨.polynomial 24,[47, 16, 43],⟨areaIndex (3,5,7),true,(11233/40000)⟩⟩,
   .regular ⟨.polynomial 25,[48, 16, 42],⟨areaIndex (3,5,9),true,(315653/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(708649/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[74],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 28,[82],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 29,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[41, 50, 81, 83, 89, 14, 20],⟨areaIndex (1,7,8),true,(30523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[42, 51, 82, 84, 88, 70, 69],⟨areaIndex (2,3,8),true,(288939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 52, 83, 85, 18, 59, 7],⟨areaIndex (3,7,8),true,(135373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[44, 53, 84, 86, 12, 58, 7],⟨areaIndex (3,8,9),true,(172933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[44, 52, 83, 22, 97, 6, 78],⟨areaIndex (1,2,7),true,(60431/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(60431/500000)⟩, ⟨areaIndex (3,8,9),true,(172933/1000000)⟩, ⟨areaIndex (3,7,8),true,(135373/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(288939/1000000)⟩, ⟨areaIndex (1,7,8),true,(30523/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(708649/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(315653/1000000)⟩, ⟨areaIndex (3,5,7),true,(11233/40000)⟩, ⟨areaIndex (2,5,9),true,(291351/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[45, 53, 84, 23, 46, 8],⟨areaIndex (4,5,7),false,(72281/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[45, 73, 77, 1, 97, 92, 91],⟨areaIndex (0,4,7),true,(112791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[46, 74, 78, 2, 19, 14, 63],⟨areaIndex (4,7,8),true,(131739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[46, 72, 22, 3, 25, 74, 63],⟨areaIndex (3,7,9),true,(5963/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 55, 79, 8, 82, 65, 64],⟨areaIndex (3,4,7),true,(20333/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 63, 35, 8, 79, 42],⟨areaIndex (2,4,8),false,(332769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 3, 72, 75, 76, 36],⟨areaIndex (2,5,7),true,(22561/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 61, 4, 62, 98, 13, 31],⟨areaIndex (0,2,8),true,(233891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[7, 62, 5, 63, 78, 1],⟨areaIndex (2,5,8),true,(64879/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 61, 27, 64, 46, 42],⟨areaIndex (2,4,8),false,(63593/100000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 94, 6],⟨areaIndex (0,3,9),true,(36657/100000)⟩⟩, .regular ⟨.polynomial 31,[11, 87, 83],⟨areaIndex (1,2,3),true,(153431/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(153431/500000)⟩, ⟨areaIndex (0,3,9),true,(36657/100000)⟩, ⟨areaIndex (2,4,8),false,(63593/100000)⟩,
   ⟨areaIndex (2,5,8),true,(64879/500000)⟩, ⟨areaIndex (0,2,8),true,(233891/1000000)⟩, ⟨areaIndex (2,5,7),true,(22561/200000)⟩,
   ⟨areaIndex (2,4,8),false,(332769/500000)⟩, ⟨areaIndex (3,4,7),true,(20333/200000)⟩, ⟨areaIndex (3,7,9),true,(5963/50000)⟩,
   ⟨areaIndex (4,7,8),true,(131739/1000000)⟩, ⟨areaIndex (0,4,7),true,(112791/500000)⟩, ⟨areaIndex (4,5,7),false,(72281/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[81, 78, 9],⟨areaIndex (2,4,8),true,(317739/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 78, 66],⟨areaIndex (2,5,9),true,(59761/200000)⟩⟩,
   .regular ⟨.polynomial 34,[72, 16, 68],⟨areaIndex (3,5,7),true,(321373/1000000)⟩⟩, .regular ⟨.polynomial 35,[73, 16, 67],⟨areaIndex (3,5,9),true,(358933/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[107, 82, 8, 85, 6],⟨areaIndex (0,2,7),true,(31613/250000)⟩⟩, .regular ⟨.polynomial 2,[91, 3, 88, 87, 22],⟨areaIndex (2,4,9),true,(110451/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[88, 84, 87, 9, 8],⟨areaIndex (2,5,7),true,(30117/250000)⟩⟩, .regular ⟨.polynomial 37,[116, 4, 34, 95, 61],⟨areaIndex (0,3,7),true,(32687/200000)⟩⟩,
   .regular ⟨.polynomial 38,[90, 74, 1, 75, 19],⟨areaIndex (2,5,8),true,(130991/1000000)⟩⟩, .regular ⟨.polynomial 12,[74, 118, 105, 98, 34, 97, 62],⟨areaIndex (0,5,7),true,(210873/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[112, 1, 83, 28, 110, 95, 59],⟨areaIndex (0,3,8),true,(121451/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 111, 36, 84, 12, 78, 71],⟨areaIndex (4,8,9),true,(82979/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(82979/500000)⟩, ⟨areaIndex (0,3,8),true,(121451/1000000)⟩, ⟨areaIndex (0,5,7),true,(210873/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(130991/1000000)⟩, ⟨areaIndex (0,3,7),true,(32687/200000)⟩, ⟨areaIndex (2,5,7),true,(30117/250000)⟩,
   ⟨areaIndex (2,4,9),true,(110451/1000000)⟩, ⟨areaIndex (0,2,7),true,(31613/250000)⟩, ⟨areaIndex (3,5,9),true,(358933/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(321373/1000000)⟩, ⟨areaIndex (2,5,9),true,(59761/200000)⟩, ⟨areaIndex (2,4,8),true,(317739/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[1, 110, 82],⟨areaIndex (0,3,5),true,(307451/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 109, 21],⟨areaIndex (0,3,9),true,(75139/200000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 110, 79],⟨areaIndex (0,5,9),true,(396873/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 92, 80],⟨areaIndex (2,5,9),true,(76617/250000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (4,5,9),false,(173383/250000)⟩⟩, .regular ⟨.polynomial 27,[17],⟨areaIndex (1,2,5),true,(153431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[79, 99, 28, 13, 4, 101, 90],⟨areaIndex (3,7,9),true,(2457/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[77, 86, 117, 119, 11, 26, 16],⟨areaIndex (3,7,8),true,(149539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[77, 85, 116, 10, 130, 2, 111],⟨areaIndex (1,2,7),true,(31259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[78, 86, 117, 11, 79, 4],⟨areaIndex (4,5,7),false,(28383/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[78, 106, 110, 1, 51, 21, 95],⟨areaIndex (4,7,8),true,(34247/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[72, 90, 14, 22, 106, 95, 19],⟨areaIndex (3,8,9),true,(188939/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(188939/1000000)⟩, ⟨areaIndex (4,7,8),true,(34247/250000)⟩, ⟨areaIndex (4,5,7),false,(28383/50000)⟩,
   ⟨areaIndex (1,2,7),true,(31259/250000)⟩, ⟨areaIndex (3,7,8),true,(149539/1000000)⟩, ⟨areaIndex (3,7,9),true,(2457/20000)⟩,
   ⟨areaIndex (1,2,5),true,(153431/500000)⟩, ⟨areaIndex (4,5,9),false,(173383/250000)⟩, ⟨areaIndex (2,5,9),true,(76617/250000)⟩,
   ⟨areaIndex (0,5,9),true,(396873/1000000)⟩, ⟨areaIndex (0,3,9),true,(75139/200000)⟩, ⟨areaIndex (0,3,5),true,(307451/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[26, 1, 102, 105, 106, 15],⟨areaIndex (2,5,7),true,(15081/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 91, 2, 92, 128, 43, 20],⟨areaIndex (0,2,8),true,(245889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 90, 14, 93, 75, 20],⟨areaIndex (2,4,8),false,(629717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 91, 15, 94, 109, 11],⟨areaIndex (2,5,8),true,(67079/500000)⟩⟩,
   .regular ⟨.polynomial 32,[109, 106, 5],⟨areaIndex (2,4,8),true,(80747/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 106, 94],⟨areaIndex (2,5,9),true,(38331/125000)⟩⟩,
   .regular ⟨.polynomial 34,[100, 10, 96],⟨areaIndex (3,5,7),true,(335539/1000000)⟩⟩, .regular ⟨.polynomial 35,[101, 7, 95],⟨areaIndex (3,5,9),true,(374939/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[135, 110, 6, 113, 5],⟨areaIndex (0,2,7),true,(129471/1000000)⟩⟩, .regular ⟨.polynomial 2,[119, 3, 116, 115, 50],⟨areaIndex (2,4,9),true,(55741/500000)⟩⟩,
   .regular ⟨.polynomial 3,[116, 112, 115, 6, 7],⟨areaIndex (2,5,7),true,(61153/500000)⟩⟩, .regular ⟨.polynomial 37,[144, 4, 22, 123, 89],⟨areaIndex (0,3,7),true,(171187/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(171187/1000000)⟩, ⟨areaIndex (2,5,7),true,(61153/500000)⟩, ⟨areaIndex (2,4,9),true,(55741/500000)⟩,
   ⟨areaIndex (0,2,7),true,(129471/1000000)⟩, ⟨areaIndex (3,5,9),true,(374939/1000000)⟩, ⟨areaIndex (3,5,7),true,(335539/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(38331/125000)⟩, ⟨areaIndex (2,4,8),true,(80747/250000)⟩, ⟨areaIndex (2,5,8),true,(67079/500000)⟩,
   ⟨areaIndex (2,4,8),false,(629717/1000000)⟩, ⟨areaIndex (0,2,8),true,(245889/1000000)⟩, ⟨areaIndex (2,5,7),true,(15081/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[118, 100, 6, 103, 19],⟨areaIndex (2,5,8),true,(134183/1000000)⟩⟩, .regular ⟨.polynomial 12,[102, 146, 133, 126, 22, 125, 90],⟨areaIndex (0,5,7),true,(53227/250000)⟩⟩,
   .regular ⟨.polynomial 14,[140, 1, 111, 56, 138, 123, 87],⟨areaIndex (0,3,8),true,(121907/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 10, 9, 112, 122, 106, 56],⟨areaIndex (4,8,9),true,(5453/31250)⟩⟩,
   .regular ⟨.polynomial 19,[1, 138, 110],⟨areaIndex (0,3,5),true,(307907/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 137, 22],⟨areaIndex (0,3,9),true,(387037/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 138, 107],⟨areaIndex (0,5,9),true,(99727/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 120, 108],⟨areaIndex (2,5,9),true,(154153/500000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (4,5,9),false,(345847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[107, 129, 9, 12, 145, 16, 118],⟨areaIndex (4,7,8),true,(34509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[107, 127, 56, 13, 4, 129, 118],⟨areaIndex (3,7,9),true,(7753/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[105, 114, 145, 147, 11, 54, 16],⟨areaIndex (3,7,8),true,(153267/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(153267/1000000)⟩, ⟨areaIndex (3,7,9),true,(7753/62500)⟩, ⟨areaIndex (4,7,8),true,(34509/250000)⟩,
   ⟨areaIndex (4,5,9),false,(345847/500000)⟩, ⟨areaIndex (2,5,9),true,(154153/500000)⟩, ⟨areaIndex (0,5,9),true,(99727/250000)⟩,
   ⟨areaIndex (0,3,9),true,(387037/1000000)⟩, ⟨areaIndex (0,3,5),true,(307907/1000000)⟩, ⟨areaIndex (4,8,9),true,(5453/31250)⟩,
   ⟨areaIndex (0,3,8),true,(121907/1000000)⟩, ⟨areaIndex (0,5,7),true,(53227/250000)⟩, ⟨areaIndex (2,5,8),true,(134183/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[105, 113, 144, 10, 106, 3],⟨areaIndex (4,5,7),false,(566373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[98, 116, 12, 20, 132, 121, 17],⟨areaIndex (3,8,9),true,(98197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[23, 4, 128, 131, 132, 13],⟨areaIndex (2,5,7),true,(12231/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 117, 5, 118, 154, 69, 18],⟨areaIndex (0,2,8),true,(24823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[7, 116, 12, 119, 101, 18],⟨areaIndex (2,4,8),false,(39307/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[8, 117, 13, 120, 135, 9],⟨areaIndex (2,5,8),true,(67381/500000)⟩⟩,
   .regular ⟨.polynomial 32,[135, 132, 8],⟨areaIndex (2,4,8),true,(81009/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 132, 120],⟨areaIndex (2,5,9),true,(30831/100000)⟩⟩,
   .regular ⟨.polynomial 34,[126, 8, 122],⟨areaIndex (3,5,7),true,(339267/1000000)⟩⟩, .regular ⟨.polynomial 35,[127, 7, 121],⟨areaIndex (3,5,9),true,(191197/500000)⟩⟩,
   .regular ⟨.polynomial 36,[161, 136, 6, 139, 5],⟨areaIndex (0,2,7),true,(129983/1000000)⟩⟩, .regular ⟨.polynomial 2,[145, 3, 142, 141, 76],⟨areaIndex (2,4,9),true,(111701/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(111701/1000000)⟩, ⟨areaIndex (0,2,7),true,(129983/1000000)⟩, ⟨areaIndex (3,5,9),true,(191197/500000)⟩,
   ⟨areaIndex (3,5,7),true,(339267/1000000)⟩, ⟨areaIndex (2,5,9),true,(30831/100000)⟩, ⟨areaIndex (2,4,8),true,(81009/250000)⟩,
   ⟨areaIndex (2,5,8),true,(67381/500000)⟩, ⟨areaIndex (2,4,8),false,(39307/62500)⟩, ⟨areaIndex (0,2,8),true,(24823/100000)⟩,
   ⟨areaIndex (2,5,7),true,(12231/100000)⟩, ⟨areaIndex (3,8,9),true,(98197/500000)⟩, ⟨areaIndex (4,5,7),false,(566373/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[142, 138, 141, 6, 7],⟨areaIndex (2,5,7),true,(15319/125000)⟩⟩, .regular ⟨.polynomial 37,[170, 4, 20, 149, 115],⟨areaIndex (0,3,7),true,(17281/100000)⟩⟩,
   .regular ⟨.polynomial 5,[144, 126, 6, 129, 17],⟨areaIndex (2,5,8),true,(134763/1000000)⟩⟩, .regular ⟨.polynomial 12,[128, 172, 159, 152, 20, 151, 116],⟨areaIndex (0,5,7),true,(213193/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[166, 1, 137, 82, 164, 149, 113],⟨areaIndex (0,3,8),true,(12199/100000)⟩⟩, .regular ⟨.polynomial 40,[7, 10, 9, 138, 148, 132, 82],⟨areaIndex (4,8,9),true,(177763/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 164, 136],⟨areaIndex (0,3,5),true,(30799/100000)⟩⟩, .regular ⟨.polynomial 20,[5, 163, 20],⟨areaIndex (0,3,9),true,(194929/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 164, 133],⟨areaIndex (0,5,9),true,(399193/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 146, 134],⟨areaIndex (2,5,9),true,(38569/125000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (4,5,9),false,(86431/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[133, 155, 9, 12, 171, 16, 144],⟨areaIndex (4,7,8),true,(13867/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(13867/100000)⟩, ⟨areaIndex (4,5,9),false,(86431/125000)⟩, ⟨areaIndex (2,5,9),true,(38569/125000)⟩,
   ⟨areaIndex (0,5,9),true,(399193/1000000)⟩, ⟨areaIndex (0,3,9),true,(194929/500000)⟩, ⟨areaIndex (0,3,5),true,(30799/100000)⟩,
   ⟨areaIndex (4,8,9),true,(177763/1000000)⟩, ⟨areaIndex (0,3,8),true,(12199/100000)⟩, ⟨areaIndex (0,5,7),true,(213193/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(134763/1000000)⟩, ⟨areaIndex (0,3,7),true,(17281/100000)⟩, ⟨areaIndex (2,5,7),true,(15319/125000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[133, 153, 82, 13, 4, 155, 144],⟨areaIndex (3,7,9),true,(62173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 140, 171, 173, 11, 80, 16],⟨areaIndex (3,7,8),true,(154177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[131, 139, 170, 10, 132, 3],⟨areaIndex (4,5,7),false,(566201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[124, 142, 12, 20, 158, 147, 17],⟨areaIndex (3,8,9),true,(12467/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 142, 4, 143, 179, 94, 17],⟨areaIndex (0,2,8),true,(7773/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[6, 141, 11, 144, 126, 17],⟨areaIndex (2,4,8),false,(628793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[7, 142, 12, 145, 160, 8],⟨areaIndex (2,5,8),true,(134843/1000000)⟩⟩, .regular ⟨.polynomial 32,[160, 157, 7],⟨areaIndex (2,4,8),true,(32467/100000)⟩⟩,
   .regular ⟨.polynomial 34,[150, 6, 146],⟨areaIndex (3,5,7),true,(340177/1000000)⟩⟩, .regular ⟨.polynomial 35,[151, 5, 145],⟨areaIndex (3,5,9),true,(6023/15625)⟩⟩,
   .regular ⟨.polynomial 36,[185, 160, 5, 163, 4],⟨areaIndex (0,2,7),true,(65041/500000)⟩⟩, .regular ⟨.polynomial 2,[169, 13, 166, 165, 100],⟨areaIndex (2,4,9),true,(27933/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(27933/250000)⟩, ⟨areaIndex (0,2,7),true,(65041/500000)⟩, ⟨areaIndex (3,5,9),true,(6023/15625)⟩,
   ⟨areaIndex (3,5,7),true,(340177/1000000)⟩, ⟨areaIndex (2,4,8),true,(32467/100000)⟩, ⟨areaIndex (2,5,8),true,(134843/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(628793/1000000)⟩, ⟨areaIndex (0,2,8),true,(7773/31250)⟩, ⟨areaIndex (3,8,9),true,(12467/62500)⟩,
   ⟨areaIndex (4,5,7),false,(566201/1000000)⟩, ⟨areaIndex (3,7,8),true,(154177/1000000)⟩, ⟨areaIndex (3,7,9),true,(62173/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[166, 162, 165, 5, 6],⟨areaIndex (2,5,7),true,(122587/1000000)⟩⟩, .regular ⟨.polynomial 37,[194, 4, 18, 173, 139],⟨areaIndex (0,3,7),true,(173203/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[151, 195, 182, 175, 17, 174, 139],⟨areaIndex (0,5,7),true,(213233/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 7, 17, 160, 170, 154, 104],⟨areaIndex (4,8,9),true,(179157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[190, 152, 161, 19, 188, 6, 17],⟨areaIndex (0,3,8),true,(15307/125000)⟩⟩, .regular ⟨.polynomial 19,[0, 187, 159],⟨areaIndex (0,3,5),true,(38557/125000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 186, 17],⟨areaIndex (0,3,9),true,(390549/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 187, 156],⟨areaIndex (0,5,9),true,(399233/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 169, 157],⟨areaIndex (2,5,9),true,(308587/1000000)⟩⟩, .regular ⟨.polynomial 26,[0],⟨areaIndex (4,5,9),false,(691413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[156, 178, 8, 11, 194, 14, 167],⟨areaIndex (4,7,8),true,(138899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[156, 176, 105, 12, 4, 178, 167],⟨areaIndex (3,7,9),true,(124419/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(124419/1000000)⟩, ⟨areaIndex (4,7,8),true,(138899/1000000)⟩, ⟨areaIndex (4,5,9),false,(691413/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(308587/1000000)⟩, ⟨areaIndex (0,5,9),true,(399233/1000000)⟩, ⟨areaIndex (0,3,9),true,(390549/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(38557/125000)⟩, ⟨areaIndex (0,3,8),true,(15307/125000)⟩, ⟨areaIndex (4,8,9),true,(179157/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(213233/1000000)⟩, ⟨areaIndex (0,3,7),true,(173203/1000000)⟩, ⟨areaIndex (2,5,7),true,(122587/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[154, 163, 194, 196, 10, 103, 15],⟨areaIndex (3,7,8),true,(154399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[154, 162, 193, 10, 155, 3],⟨areaIndex (4,5,7),false,(17693/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[147, 165, 19, 18, 181, 170, 16],⟨areaIndex (3,8,9),true,(40163/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 165, 4, 166, 202, 117, 16],⟨areaIndex (0,2,8),true,(12443/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[6, 164, 12, 167, 149, 16],⟨areaIndex (2,4,8),false,(78597/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[7, 165, 13, 168, 183, 8],⟨areaIndex (2,5,8),true,(26971/200000)⟩⟩,
   .regular ⟨.polynomial 32,[183, 180, 7],⟨areaIndex (2,4,8),true,(324899/1000000)⟩⟩, .regular ⟨.polynomial 34,[173, 6, 169],⟨areaIndex (3,5,7),true,(340399/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[174, 5, 168],⟨areaIndex (3,5,9),true,(77363/200000)⟩⟩, .regular ⟨.polynomial 36,[208, 183, 5, 186, 4],⟨areaIndex (0,2,7),true,(16263/125000)⟩⟩,
   .regular ⟨.polynomial 2,[192, 13, 189, 188, 123],⟨areaIndex (2,4,9),true,(111737/1000000)⟩⟩, .regular ⟨.polynomial 3,[189, 185, 188, 5, 6],⟨areaIndex (2,5,7),true,(3831/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(3831/31250)⟩, ⟨areaIndex (2,4,9),true,(111737/1000000)⟩, ⟨areaIndex (0,2,7),true,(16263/125000)⟩,
   ⟨areaIndex (3,5,9),true,(77363/200000)⟩, ⟨areaIndex (3,5,7),true,(340399/1000000)⟩, ⟨areaIndex (2,4,8),true,(324899/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(26971/200000)⟩, ⟨areaIndex (2,4,8),false,(78597/125000)⟩, ⟨areaIndex (0,2,8),true,(12443/50000)⟩,
   ⟨areaIndex (3,8,9),true,(40163/200000)⟩, ⟨areaIndex (4,5,7),false,(17693/31250)⟩, ⟨areaIndex (3,7,8),true,(154399/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[217, 4, 18, 196, 162],⟨areaIndex (0,3,7),true,(86671/500000)⟩⟩, .regular ⟨.polynomial 12,[174, 218, 205, 198, 17, 197, 162],⟨areaIndex (0,5,7),true,(213239/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 7, 17, 183, 193, 177, 127],⟨areaIndex (4,8,9),true,(179739/1000000)⟩⟩, .regular ⟨.polynomial 41,[213, 175, 184, 19, 211, 6, 17],⟨areaIndex (0,3,8),true,(15331/125000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 210, 182],⟨areaIndex (0,3,5),true,(38581/125000)⟩⟩, .regular ⟨.polynomial 20,[4, 209, 17],⟨areaIndex (0,3,9),true,(390761/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 210, 179],⟨areaIndex (0,5,9),true,(399239/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 192, 180],⟨areaIndex (2,5,9),true,(19287/62500)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (4,5,9),false,(43213/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[179, 201, 8, 11, 217, 14, 190],⟨areaIndex (4,7,8),true,(138981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[179, 199, 128, 12, 4, 201, 190],⟨areaIndex (3,7,9),true,(124441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[177, 186, 217, 219, 10, 126, 15],⟨areaIndex (3,7,8),true,(7723/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(7723/50000)⟩, ⟨areaIndex (3,7,9),true,(124441/1000000)⟩, ⟨areaIndex (4,7,8),true,(138981/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(43213/62500)⟩, ⟨areaIndex (2,5,9),true,(19287/62500)⟩, ⟨areaIndex (0,5,9),true,(399239/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(390761/1000000)⟩, ⟨areaIndex (0,3,5),true,(38581/125000)⟩, ⟨areaIndex (0,3,8),true,(15331/125000)⟩,
   ⟨areaIndex (4,8,9),true,(179739/1000000)⟩, ⟨areaIndex (0,5,7),true,(213239/1000000)⟩, ⟨areaIndex (0,3,7),true,(86671/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[177, 185, 216, 10, 178, 3],⟨areaIndex (4,5,7),false,(566173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[170, 188, 19, 18, 204, 193, 16],⟨areaIndex (3,8,9),true,(201387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 188, 4, 189, 225, 140, 16],⟨areaIndex (0,2,8),true,(3889/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[6, 187, 12, 190, 172, 16],⟨areaIndex (2,4,8),false,(628773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[7, 188, 13, 191, 206, 8],⟨areaIndex (2,5,8),true,(16857/125000)⟩⟩, .regular ⟨.polynomial 32,[206, 203, 7],⟨areaIndex (2,4,8),true,(324981/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[196, 6, 192],⟨areaIndex (3,5,7),true,(17023/50000)⟩⟩, .regular ⟨.polynomial 35,[197, 5, 191],⟨areaIndex (3,5,9),true,(387387/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[231, 206, 5, 209, 4],⟨areaIndex (0,2,7),true,(13011/100000)⟩⟩, .regular ⟨.polynomial 3,[211, 207, 210, 4, 5],⟨areaIndex (2,5,7),true,(122593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[239, 3, 17, 218, 184],⟨areaIndex (0,3,7),true,(34677/200000)⟩⟩, .regular ⟨.polynomial 12,[196, 240, 227, 220, 16, 219, 184],⟨areaIndex (0,5,7),true,(5331/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(5331/25000)⟩, ⟨areaIndex (0,3,7),true,(34677/200000)⟩, ⟨areaIndex (2,5,7),true,(122593/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13011/100000)⟩, ⟨areaIndex (3,5,9),true,(387387/1000000)⟩, ⟨areaIndex (3,5,7),true,(17023/50000)⟩,
   ⟨areaIndex (2,4,8),true,(324981/1000000)⟩, ⟨areaIndex (2,5,8),true,(16857/125000)⟩, ⟨areaIndex (2,4,8),false,(628773/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3889/15625)⟩, ⟨areaIndex (3,8,9),true,(201387/1000000)⟩, ⟨areaIndex (4,5,7),false,(566173/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[4, 6, 16, 205, 215, 199, 149],⟨areaIndex (4,8,9),true,(179979/1000000)⟩⟩, .regular ⟨.polynomial 41,[235, 197, 206, 18, 233, 5, 16],⟨areaIndex (0,3,8),true,(122727/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 232, 204],⟨areaIndex (0,3,5),true,(308727/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 231, 16],⟨areaIndex (0,3,9),true,(195413/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 232, 201],⟨areaIndex (0,5,9),true,(9981/25000)⟩⟩, .regular ⟨.polynomial 23,[7, 214, 202],⟨areaIndex (2,5,9),true,(308593/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (4,5,9),false,(691407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[201, 223, 8, 10, 239, 13, 212],⟨areaIndex (4,7,8),true,(139009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[201, 221, 150, 11, 4, 223, 212],⟨areaIndex (3,7,9),true,(3889/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[199, 208, 239, 241, 10, 148, 14],⟨areaIndex (3,7,8),true,(77239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[199, 207, 238, 10, 200, 3],⟨areaIndex (4,5,7),false,(141543/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[192, 210, 18, 17, 226, 215, 15],⟨areaIndex (3,8,9),true,(1613/8000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(1613/8000)⟩, ⟨areaIndex (4,5,7),false,(141543/250000)⟩, ⟨areaIndex (3,7,8),true,(77239/500000)⟩,
   ⟨areaIndex (3,7,9),true,(3889/31250)⟩, ⟨areaIndex (4,7,8),true,(139009/1000000)⟩, ⟨areaIndex (4,5,9),false,(691407/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(308593/1000000)⟩, ⟨areaIndex (0,5,9),true,(9981/25000)⟩, ⟨areaIndex (0,3,9),true,(195413/500000)⟩,
   ⟨areaIndex (0,3,5),true,(308727/1000000)⟩, ⟨areaIndex (0,3,8),true,(122727/1000000)⟩, ⟨areaIndex (4,8,9),true,(179979/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 210, 4, 211, 247, 162, 15],⟨areaIndex (0,2,8),true,(248907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[6, 209, 12, 212, 227, 7],⟨areaIndex (2,5,8),true,(134857/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[227, 224, 6],⟨areaIndex (2,4,8),true,(325009/1000000)⟩⟩, .regular ⟨.polynomial 34,[217, 5, 213],⟨areaIndex (3,5,7),true,(170239/500000)⟩⟩,
   .regular ⟨.polynomial 35,[218, 4, 212],⟨areaIndex (3,5,9),true,(3101/8000)⟩⟩, .regular ⟨.polynomial 36,[252, 227, 4, 230, 25],⟨areaIndex (0,2,7),true,(2033/15625)⟩⟩,
   .regular ⟨.polynomial 37,[259, 2, 15, 238, 204],⟨areaIndex (0,3,7),true,(173401/1000000)⟩⟩, .regular ⟨.polynomial 41,[253, 215, 224, 14, 251, 2, 12],⟨areaIndex (0,3,8),true,(122759/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 250, 222],⟨areaIndex (0,3,5),true,(308759/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 249, 12],⟨areaIndex (0,3,9),true,(390849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[216, 238, 3, 4, 254, 7, 227],⟨areaIndex (4,7,8),true,(139019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[216, 236, 165, 5, 1, 238, 227],⟨areaIndex (3,7,9),true,(2489/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2489/20000)⟩, ⟨areaIndex (4,7,8),true,(139019/1000000)⟩, ⟨areaIndex (0,3,9),true,(390849/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(308759/1000000)⟩, ⟨areaIndex (0,3,8),true,(122759/1000000)⟩, ⟨areaIndex (0,3,7),true,(173401/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2033/15625)⟩, ⟨areaIndex (3,5,9),true,(3101/8000)⟩, ⟨areaIndex (3,5,7),true,(170239/500000)⟩,
   ⟨areaIndex (2,4,8),true,(325009/1000000)⟩, ⟨areaIndex (2,5,8),true,(134857/1000000)⟩, ⟨areaIndex (0,2,8),true,(248907/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[214, 223, 254, 256, 5, 163, 8],⟨areaIndex (3,7,8),true,(38621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[206, 224, 11, 10, 240, 229, 8],⟨areaIndex (3,8,9),true,(100861/500000)⟩⟩,
   .regular ⟨.polynomial 32,[239, 236, 3],⟨areaIndex (2,4,8),true,(325019/1000000)⟩⟩, .regular ⟨.polynomial 34,[229, 2, 225],⟨areaIndex (3,5,7),true,(85121/250000)⟩⟩,
   .regular ⟨.polynomial 35,[230, 2, 224],⟨areaIndex (3,5,9),true,(193861/500000)⟩⟩, .regular ⟨.polynomial 37,[270, 1, 8, 249, 215],⟨areaIndex (0,3,7),true,(86703/500000)⟩⟩,
   .regular ⟨.polynomial 41,[264, 226, 235, 25, 262, 1, 23],⟨areaIndex (0,3,8),true,(30693/250000)⟩⟩, .regular ⟨.polynomial 19,[0, 261, 233],⟨areaIndex (0,3,5),true,(77193/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 260, 8],⟨areaIndex (0,3,9),true,(48857/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[227, 249, 3, 15, 265, 6, 238],⟨areaIndex (4,7,8),true,(69511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[227, 247, 176, 16, 1, 249, 238],⟨areaIndex (3,7,9),true,(124451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[225, 234, 265, 267, 5, 174, 7],⟨areaIndex (3,7,8),true,(77243/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(77243/500000)⟩, ⟨areaIndex (3,7,9),true,(124451/1000000)⟩, ⟨areaIndex (4,7,8),true,(69511/500000)⟩,
   ⟨areaIndex (0,3,9),true,(48857/125000)⟩, ⟨areaIndex (0,3,5),true,(77193/250000)⟩, ⟨areaIndex (0,3,8),true,(30693/250000)⟩,
   ⟨areaIndex (0,3,7),true,(86703/500000)⟩, ⟨areaIndex (3,5,9),true,(193861/500000)⟩, ⟨areaIndex (3,5,7),true,(85121/250000)⟩,
   ⟨areaIndex (2,4,8),true,(325019/1000000)⟩, ⟨areaIndex (3,8,9),true,(100861/500000)⟩, ⟨areaIndex (3,7,8),true,(38621/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[249, 246, 2],⟨areaIndex (2,4,8),true,(162511/500000)⟩⟩, .regular ⟨.polynomial 34,[239, 1, 235],⟨areaIndex (3,5,7),true,(170243/500000)⟩⟩,
   .regular ⟨.polynomial 37,[279, 0, 6, 258, 224],⟨areaIndex (0,3,7),true,(5419/31250)⟩⟩, .regular ⟨.polynomial 20,[0, 267, 4],⟨areaIndex (0,3,9),true,(390859/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(390859/1000000)⟩, ⟨areaIndex (0,3,7),true,(5419/31250)⟩, ⟨areaIndex (3,5,7),true,(170243/500000)⟩,
   ⟨areaIndex (2,4,8),true,(162511/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(390859/1000000)⟩, ⟨areaIndex (0,5,9),true,(9981/25000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(162511/500000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhStage1
