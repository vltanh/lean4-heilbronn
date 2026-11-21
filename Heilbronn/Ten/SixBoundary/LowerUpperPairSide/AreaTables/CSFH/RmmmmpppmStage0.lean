module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((9039/62500),(7689/10000)), ((27181/250000),(201211/500000)), ((416331/1000000),(881577/1000000)), ((156767/250000),(907/1000)), ((369207/1000000),(844051/1000000)), ((156767/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((241341/500000),(6823/8000)), ((120333/1000000),(565491/1000000)), ((84921/500000),(605747/1000000)), ((152833/500000),(379779/500000)), ((71/100),(1)), ((120333/1000000),(29519/50000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(7643625839/12500000000)⟩, ⟨areaIndex (2,3,9),false,(459153141223/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(961281217/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(156602617/250000000)⟩, ⟨areaIndex (1,3,5),false,(247472167/250000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(786667/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,4),false,(7419905381/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(369207/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156767/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1145365569/10000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(950243391/2500000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (7643625839/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (459153141223/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (961281217/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (156602617/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (247472167/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (786667/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7419905381/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (369207/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156767/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1145365569/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (950243391/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 0 1 2 3

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 7 0 2 3 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (4,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 3 1 4 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 1 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 1 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 0 2 3 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,3,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,4,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,4,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 3 0 4 7 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,1,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,1,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 52, 27],⟨areaIndex (0,3,7),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 49, 27],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 29, 24],⟨areaIndex (3,5,7),false,(387641/500000)⟩⟩, .regular ⟨.polynomial 3,[63, 38, 61, 41, 13],⟨areaIndex (1,2,5),true,(102203/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 33, 58, 42, 12],⟨areaIndex (1,2,4),true,(741/5000)⟩⟩, .regular ⟨.polynomial 5,[60, 28, 59, 32, 8],⟨areaIndex (0,2,7),true,(31893/200000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 29, 33, 30, 9],⟨areaIndex (2,5,7),true,(19731/125000)⟩⟩, .regular ⟨.polynomial 7,[55, 26, 46, 33, 5],⟨areaIndex (3,8,9),true,(12507/125000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 56, 20, 63, 29, 58, 7],⟨areaIndex (2,5,8),true,(62351/500000)⟩⟩, .regular ⟨.polynomial 9,[38, 49, 32, 56, 36, 53, 16],⟨areaIndex (3,4,7),true,(56081/500000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 64, 50, 5, 66, 33, 10],⟨areaIndex (0,1,7),true,(122779/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 25, 46, 34, 7, 1, 13],⟨areaIndex (1,4,7),true,(153567/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(153567/1000000)⟩, ⟨areaIndex (0,1,7),true,(122779/1000000)⟩, ⟨areaIndex (3,4,7),true,(56081/500000)⟩,
   ⟨areaIndex (2,5,8),true,(62351/500000)⟩, ⟨areaIndex (3,8,9),true,(12507/125000)⟩, ⟨areaIndex (2,5,7),true,(19731/125000)⟩,
   ⟨areaIndex (0,2,7),true,(31893/200000)⟩, ⟨areaIndex (1,2,4),true,(741/5000)⟩, ⟨areaIndex (1,2,5),true,(102203/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(387641/500000)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩, ⟨areaIndex (0,3,7),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 29, 50, 57, 67, 43, 22],⟨areaIndex (2,4,8),true,(120243/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 25, 39, 56, 61, 6, 10],⟨areaIndex (0,2,8),true,(33913/250000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 26, 49, 35, 10, 29, 16],⟨areaIndex (1,7,8),true,(48773/500000)⟩⟩, .regular ⟨.polynomial 15,[4, 55, 45],⟨areaIndex (0,1,9),true,(308779/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 55, 8],⟨areaIndex (0,3,9),true,(35757/125000)⟩⟩, .regular ⟨.polynomial 17,[5, 47, 30],⟨areaIndex (1,4,9),true,(339567/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 48, 29],⟨areaIndex (1,8,9),true,(141773/500000)⟩⟩, .regular ⟨.polynomial 19,[46, 42, 9],⟨areaIndex (2,3,4),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 20,[58],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[50],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(350919/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(350919/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(149081/500000)⟩, ⟨areaIndex (1,8,9),true,(141773/500000)⟩,
   ⟨areaIndex (1,4,9),true,(339567/1000000)⟩, ⟨areaIndex (0,3,9),true,(35757/125000)⟩, ⟨areaIndex (0,1,9),true,(308779/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(48773/500000)⟩, ⟨areaIndex (0,2,8),true,(33913/250000)⟩, ⟨areaIndex (2,4,8),true,(120243/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[33, 55, 69, 81, 79, 62, 4],⟨areaIndex (2,3,8),true,(333417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[34, 56, 70, 82, 19, 62, 48],⟨areaIndex (2,7,8),true,(10133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[35, 57, 71, 83, 75, 60, 16],⟨areaIndex (3,7,8),true,(59357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[36, 58, 72, 84, 10, 60, 43],⟨areaIndex (3,8,9),true,(14051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[36, 3, 76, 14, 78, 56],⟨areaIndex (3,5,8),true,(107281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[37, 4, 77, 15, 75, 53, 47],⟨areaIndex (4,5,8),true,(121841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[37, 50, 70, 24, 81, 10, 46],⟨areaIndex (3,4,7),true,(61689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[37, 3, 70, 79, 38, 32],⟨areaIndex (2,8,9),false,(9128/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[37, 59, 66, 69, 63, 19, 49],⟨areaIndex (4,7,8),true,(1933/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[36, 2, 56, 60, 41, 84],⟨areaIndex (0,3,7),false,(304591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[37, 3, 57, 61, 13, 69, 66],⟨areaIndex (1,5,7),true,(13227/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[38, 4, 58, 62, 13, 53],⟨areaIndex (3,5,7),false,(311939/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(311939/500000)⟩, ⟨areaIndex (1,5,7),true,(13227/40000)⟩, ⟨areaIndex (0,3,7),false,(304591/500000)⟩,
   ⟨areaIndex (4,7,8),true,(1933/20000)⟩, ⟨areaIndex (2,8,9),false,(9128/15625)⟩, ⟨areaIndex (3,4,7),true,(61689/500000)⟩,
   ⟨areaIndex (4,5,8),true,(121841/1000000)⟩, ⟨areaIndex (3,5,8),true,(107281/1000000)⟩, ⟨areaIndex (3,8,9),true,(14051/100000)⟩,
   ⟨areaIndex (3,7,8),true,(59357/500000)⟩, ⟨areaIndex (2,7,8),true,(10133/100000)⟩, ⟨areaIndex (2,3,8),true,(333417/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[39, 5, 59, 63, 12, 13],⟨areaIndex (4,5,7),false,(67359/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[15, 8, 28, 12, 75, 16],⟨areaIndex (1,2,8),true,(3523/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[38, 51, 58, 61, 98, 97, 22],⟨areaIndex (0,1,7),true,(30821/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[39, 52, 59, 62, 1, 70, 20],⟨areaIndex (1,7,8),true,(129267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 51, 60, 14, 20, 57, 56],⟨areaIndex (3,4,7),true,(6283/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 53, 14, 12, 96, 94, 35],⟨areaIndex (0,2,8),true,(97009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 54, 15, 13, 80, 21, 79],⟨areaIndex (1,2,8),true,(156119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 55, 16, 14, 71, 36],⟨areaIndex (2,5,8),true,(32649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[7, 56, 11, 14, 103, 102, 5],⟨areaIndex (0,1,8),true,(34729/250000)⟩⟩, .regular ⟨.polynomial 23,[86, 19],⟨areaIndex (0,2,3),true,(35059/50000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 58],⟨areaIndex (2,3,5),true,(35059/50000)⟩⟩, .regular ⟨.polynomial 25,[2, 92, 78],⟨areaIndex (0,1,4),true,(81229/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(81229/250000)⟩, ⟨areaIndex (2,3,5),true,(35059/50000)⟩, ⟨areaIndex (0,2,3),true,(35059/50000)⟩,
   ⟨areaIndex (0,1,8),true,(34729/250000)⟩, ⟨areaIndex (2,5,8),true,(32649/250000)⟩, ⟨areaIndex (1,2,8),true,(156119/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(97009/500000)⟩, ⟨areaIndex (3,4,7),true,(6283/50000)⟩, ⟨areaIndex (1,7,8),true,(129267/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30821/200000)⟩, ⟨areaIndex (1,2,8),true,(3523/25000)⟩, ⟨areaIndex (4,5,7),false,(67359/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[6, 93, 35],⟨areaIndex (0,2,4),true,(407261/1000000)⟩⟩, .regular ⟨.polynomial 27,[97, 88, 21],⟨areaIndex (0,3,9),true,(32651/100000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 80, 61],⟨areaIndex (1,8,9),true,(315267/1000000)⟩⟩, .regular ⟨.polynomial 29,[78, 74, 10],⟨areaIndex (2,3,4),true,(15583/50000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 8, 22],⟨areaIndex (2,4,5),true,(9317/25000)⟩⟩, .regular ⟨.polynomial 31,[23, 20, 65],⟨areaIndex (4,5,7),true,(311491/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 77, 5, 81, 57],⟨areaIndex (0,2,7),true,(41141/250000)⟩⟩, .regular ⟨.polynomial 6,[8, 78, 82, 2, 58],⟨areaIndex (2,5,7),true,(15943/100000)⟩⟩,
   .regular ⟨.polynomial 32,[106, 31, 104, 9, 64],⟨areaIndex (3,5,8),true,(108031/1000000)⟩⟩, .regular ⟨.polynomial 33,[95, 75, 92, 5, 35],⟨areaIndex (1,3,4),true,(122039/500000)⟩⟩,
   .regular ⟨.polynomial 34,[111, 76, 104, 11, 34],⟨areaIndex (0,3,5),true,(26309/250000)⟩⟩, .regular ⟨.polynomial 35,[94, 71, 24, 2, 23],⟨areaIndex (1,5,8),true,(30147/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(30147/200000)⟩, ⟨areaIndex (0,3,5),true,(26309/250000)⟩, ⟨areaIndex (1,3,4),true,(122039/500000)⟩,
   ⟨areaIndex (3,5,8),true,(108031/1000000)⟩, ⟨areaIndex (2,5,7),true,(15943/100000)⟩, ⟨areaIndex (0,2,7),true,(41141/250000)⟩,
   ⟨areaIndex (4,5,7),true,(311491/1000000)⟩, ⟨areaIndex (2,4,5),true,(9317/25000)⟩, ⟨areaIndex (2,3,4),true,(15583/50000)⟩,
   ⟨areaIndex (1,8,9),true,(315267/1000000)⟩, ⟨areaIndex (0,3,9),true,(32651/100000)⟩, ⟨areaIndex (0,2,4),true,(407261/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[91, 10, 9, 111, 42, 108, 70],⟨areaIndex (4,8,9),true,(11893/100000)⟩⟩, .regular ⟨.polynomial 8,[5, 109, 73, 15, 35, 2, 27],⟨areaIndex (2,5,8),true,(18611/125000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 0, 79, 41, 93, 15, 38],⟨areaIndex (1,3,8),true,(181661/1000000)⟩⟩, .regular ⟨.polynomial 11,[101, 9, 98, 86, 42, 22, 41],⟨areaIndex (1,4,7),true,(198767/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[102, 34, 17, 95, 43, 81, 68],⟨areaIndex (2,4,8),true,(31607/250000)⟩⟩, .regular ⟨.polynomial 39,[19, 77, 6, 39, 118, 38, 43],⟨areaIndex (0,7,8),true,(3833/40000)⟩⟩,
   .regular ⟨.polynomial 14,[104, 78, 101, 40, 45, 39, 44],⟨areaIndex (1,7,8),true,(6759/50000)⟩⟩, .regular ⟨.polynomial 40,[22, 115, 4],⟨areaIndex (0,1,3),true,(413577/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 113, 3],⟨areaIndex (0,2,4),true,(206723/500000)⟩⟩, .regular ⟨.polynomial 42,[117, 3, 42],⟨areaIndex (0,3,7),true,(307539/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[115, 109, 9],⟨areaIndex (0,4,9),true,(30493/100000)⟩⟩, .regular ⟨.polynomial 44,[102, 11, 41],⟨areaIndex (1,4,5),true,(45697/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(45697/125000)⟩, ⟨areaIndex (0,4,9),true,(30493/100000)⟩, ⟨areaIndex (0,3,7),true,(307539/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(206723/500000)⟩, ⟨areaIndex (0,1,3),true,(413577/1000000)⟩, ⟨areaIndex (1,7,8),true,(6759/50000)⟩,
   ⟨areaIndex (0,7,8),true,(3833/40000)⟩, ⟨areaIndex (2,4,8),true,(31607/250000)⟩, ⟨areaIndex (1,4,7),true,(198767/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(181661/1000000)⟩, ⟨areaIndex (2,5,8),true,(18611/125000)⟩, ⟨areaIndex (4,8,9),true,(11893/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[8, 102, 85],⟨areaIndex (1,4,9),true,(384767/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 103, 84],⟨areaIndex (1,8,9),true,(16059/50000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 12, 44],⟨areaIndex (2,4,5),true,(397157/1000000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(602843/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24],⟨areaIndex (2,4,5),false,(34417/50000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(602843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[87, 109, 123, 33, 32, 116, 26],⟨areaIndex (2,3,8),true,(33803/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[88, 110, 124, 34, 24, 116, 102],⟨areaIndex (2,7,8),true,(101969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[89, 111, 125, 35, 10, 114, 39],⟨areaIndex (3,7,8),true,(31501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[90, 112, 126, 36, 31, 114, 97],⟨areaIndex (3,8,9),true,(7279/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[90, 3, 130, 40, 89, 83],⟨areaIndex (2,8,9),false,(4563/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[91, 4, 131, 41, 24, 36],⟨areaIndex (3,5,8),true,(28289/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(28289/250000)⟩, ⟨areaIndex (2,8,9),false,(4563/8000)⟩, ⟨areaIndex (3,8,9),true,(7279/50000)⟩,
   ⟨areaIndex (3,7,8),true,(31501/250000)⟩, ⟨areaIndex (2,7,8),true,(101969/1000000)⟩, ⟨areaIndex (2,3,8),true,(33803/100000)⟩,
   ⟨areaIndex (2,3,4),false,(602843/1000000)⟩, ⟨areaIndex (2,4,5),false,(34417/50000)⟩, ⟨areaIndex (2,4,9),false,(602843/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(397157/1000000)⟩, ⟨areaIndex (1,8,9),true,(16059/50000)⟩, ⟨areaIndex (1,4,9),true,(384767/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[50, 3, 18, 132, 130, 102, 30],⟨areaIndex (4,5,8),true,(25271/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[90, 112, 119, 122, 116, 20, 102],⟨areaIndex (4,7,8),true,(97479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 45, 109, 113, 146, 18, 38],⟨areaIndex (0,1,7),true,(22279/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 46, 110, 114, 41, 18],⟨areaIndex (0,2,7),true,(10747/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 47, 111, 115, 96, 139],⟨areaIndex (0,3,7),false,(598179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 48, 112, 116, 68, 124, 17],⟨areaIndex (1,5,7),true,(86513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 49, 113, 117, 68, 108],⟨areaIndex (3,5,7),false,(612809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 104, 111, 114, 48, 122, 17],⟨areaIndex (1,7,8),true,(68969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 103, 112, 12, 40, 109, 108],⟨areaIndex (3,4,7),true,(32163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 105, 12, 9, 25, 151, 6],⟨areaIndex (0,1,8),true,(157389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 106, 13, 10, 48, 147, 6],⟨areaIndex (0,2,8),true,(49969/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 107, 14, 11, 133, 74, 132],⟨areaIndex (1,2,8),true,(9967/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9967/62500)⟩, ⟨areaIndex (0,2,8),true,(49969/250000)⟩, ⟨areaIndex (0,1,8),true,(157389/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(32163/250000)⟩, ⟨areaIndex (1,7,8),true,(68969/500000)⟩, ⟨areaIndex (3,5,7),false,(612809/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(86513/250000)⟩, ⟨areaIndex (0,3,7),false,(598179/1000000)⟩, ⟨areaIndex (0,2,7),true,(10747/62500)⟩,
   ⟨areaIndex (0,1,7),true,(22279/125000)⟩, ⟨areaIndex (4,7,8),true,(97479/1000000)⟩, ⟨areaIndex (4,5,8),true,(25271/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[30, 16],⟨areaIndex (0,2,3),true,(176161/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 109],⟨areaIndex (2,3,5),true,(701819/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 143, 33],⟨areaIndex (0,2,4),true,(52413/125000)⟩⟩, .regular ⟨.polynomial 27,[147, 138, 17],⟨areaIndex (0,3,9),true,(16579/50000)⟩⟩,
   .regular ⟨.polynomial 47,[145, 34, 14],⟨areaIndex (0,4,7),true,(8947/31250)⟩⟩, .regular ⟨.polynomial 28,[9, 131, 112],⟨areaIndex (1,8,9),true,(161969/500000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 125, 9],⟨areaIndex (2,3,4),true,(78663/250000)⟩⟩, .regular ⟨.polynomial 30,[38, 41, 18],⟨areaIndex (2,4,5),true,(401671/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 18, 116],⟨areaIndex (4,5,7),true,(158417/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 128, 6, 132, 27],⟨areaIndex (0,2,7),true,(17339/100000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 129, 133, 2, 28],⟨areaIndex (2,5,7),true,(85117/500000)⟩⟩, .regular ⟨.polynomial 32,[48, 28, 155, 9, 115],⟨areaIndex (3,5,8),true,(113223/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(113223/1000000)⟩, ⟨areaIndex (2,5,7),true,(85117/500000)⟩, ⟨areaIndex (0,2,7),true,(17339/100000)⟩,
   ⟨areaIndex (4,5,7),true,(158417/500000)⟩, ⟨areaIndex (2,4,5),true,(401671/1000000)⟩, ⟨areaIndex (2,3,4),true,(78663/250000)⟩,
   ⟨areaIndex (1,8,9),true,(161969/500000)⟩, ⟨areaIndex (0,4,7),true,(8947/31250)⟩, ⟨areaIndex (0,3,9),true,(16579/50000)⟩,
   ⟨areaIndex (0,2,4),true,(52413/125000)⟩, ⟨areaIndex (2,3,5),true,(701819/1000000)⟩, ⟨areaIndex (0,2,3),true,(176161/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[166, 10, 49, 87, 112],⟨areaIndex (0,2,5),true,(23899/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 127, 155, 11, 32],⟨areaIndex (0,3,5),true,(13467/125000)⟩⟩,
   .regular ⟨.polynomial 35,[145, 122, 20, 2, 19],⟨areaIndex (1,5,8),true,(1591/10000)⟩⟩, .regular ⟨.polynomial 36,[142, 11, 9, 162, 38, 159, 121],⟨areaIndex (4,8,9),true,(25161/200000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 160, 124, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(9649/62500)⟩⟩, .regular ⟨.polynomial 49,[10, 155, 131, 18, 9, 161, 91],⟨areaIndex (0,4,8),true,(93943/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 3, 132, 18, 16, 145, 37],⟨areaIndex (1,3,8),true,(94547/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 140, 155, 12, 44, 142, 123],⟨areaIndex (4,7,9),true,(94591/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[154, 11, 151, 139, 95, 23, 94],⟨areaIndex (1,4,7),true,(201331/1000000)⟩⟩, .regular ⟨.polynomial 38,[155, 32, 19, 148, 96, 134, 121],⟨areaIndex (2,4,8),true,(127761/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 130, 8, 38, 9, 37, 96],⟨areaIndex (0,7,8),true,(97643/1000000)⟩⟩, .regular ⟨.polynomial 40,[25, 167, 4],⟨areaIndex (0,1,3),true,(439483/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(439483/1000000)⟩, ⟨areaIndex (0,7,8),true,(97643/1000000)⟩, ⟨areaIndex (2,4,8),true,(127761/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(201331/1000000)⟩, ⟨areaIndex (4,7,9),true,(94591/1000000)⟩, ⟨areaIndex (1,3,8),true,(94547/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93943/1000000)⟩, ⟨areaIndex (2,5,8),true,(9649/62500)⟩, ⟨areaIndex (4,8,9),true,(25161/200000)⟩,
   ⟨areaIndex (1,5,8),true,(1591/10000)⟩, ⟨areaIndex (0,3,5),true,(13467/125000)⟩, ⟨areaIndex (0,2,5),true,(23899/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 52,[26, 6, 151],⟨areaIndex (0,1,4),true,(86083/250000)⟩⟩, .regular ⟨.polynomial 41,[26, 7, 3],⟨areaIndex (0,2,4),true,(21079/50000)⟩⟩,
   .regular ⟨.polynomial 42,[170, 3, 41],⟨areaIndex (0,3,7),true,(316647/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 162, 11],⟨areaIndex (0,4,9),true,(78187/250000)⟩⟩,
   .regular ⟨.polynomial 44,[155, 13, 39],⟨areaIndex (1,4,5),true,(75691/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 155, 9],⟨areaIndex (1,4,9),true,(194461/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 13, 41],⟨areaIndex (2,4,5),true,(817/2000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(1183/2000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (2,4,5),false,(171337/250000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(1183/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[139, 161, 16, 36, 33, 168, 27],⟨areaIndex (2,3,8),true,(339911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[140, 162, 17, 37, 25, 168, 154],⟨areaIndex (2,7,8),true,(4123/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4123/40000)⟩, ⟨areaIndex (2,3,8),true,(339911/1000000)⟩, ⟨areaIndex (2,3,4),false,(1183/2000)⟩,
   ⟨areaIndex (2,4,5),false,(171337/250000)⟩, ⟨areaIndex (2,4,9),false,(1183/2000)⟩, ⟨areaIndex (2,4,5),true,(817/2000)⟩,
   ⟨areaIndex (1,4,9),true,(194461/500000)⟩, ⟨areaIndex (1,4,5),true,(75691/200000)⟩, ⟨areaIndex (0,4,9),true,(78187/250000)⟩,
   ⟨areaIndex (0,3,7),true,(316647/1000000)⟩, ⟨areaIndex (0,2,4),true,(21079/50000)⟩, ⟨areaIndex (0,1,4),true,(86083/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[141, 163, 18, 38, 9, 166, 39],⟨areaIndex (3,7,8),true,(128593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[142, 164, 19, 39, 33, 166, 149],⟨areaIndex (3,8,9),true,(36613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[142, 3, 182, 39, 141, 135],⟨areaIndex (2,8,9),false,(56883/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[143, 4, 183, 40, 25, 37],⟨areaIndex (3,5,8),true,(114399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[47, 3, 17, 184, 182, 154, 31],⟨areaIndex (4,5,8),true,(127799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[142, 164, 171, 174, 168, 19, 154],⟨areaIndex (4,7,8),true,(48829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 45, 161, 165, 198, 18, 17],⟨areaIndex (0,1,7),true,(11687/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 46, 162, 166, 42, 17],⟨areaIndex (0,2,7),true,(177073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 47, 163, 167, 148, 191],⟨areaIndex (0,3,7),false,(59257/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 48, 164, 168, 120, 176, 16],⟨areaIndex (1,5,7),true,(174681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 49, 165, 169, 120, 160],⟨areaIndex (3,5,7),false,(9487/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 27, 163, 166, 47, 174, 41],⟨areaIndex (1,7,8),true,(139939/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(139939/1000000)⟩, ⟨areaIndex (3,5,7),false,(9487/15625)⟩, ⟨areaIndex (1,5,7),true,(174681/500000)⟩,
   ⟨areaIndex (0,3,7),false,(59257/100000)⟩, ⟨areaIndex (0,2,7),true,(177073/1000000)⟩, ⟨areaIndex (0,1,7),true,(11687/62500)⟩,
   ⟨areaIndex (4,7,8),true,(48829/500000)⟩, ⟨areaIndex (4,5,8),true,(127799/1000000)⟩, ⟨areaIndex (3,5,8),true,(114399/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(56883/100000)⟩, ⟨areaIndex (3,8,9),true,(36613/250000)⟩, ⟨areaIndex (3,7,8),true,(128593/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 155, 164, 12, 41, 161, 160],⟨areaIndex (3,4,7),true,(64619/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 157, 12, 9, 25, 203, 6],⟨areaIndex (0,1,8),true,(8189/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 158, 13, 10, 49, 37, 6],⟨areaIndex (0,2,8),true,(40847/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 159, 14, 11, 185, 126, 184],⟨areaIndex (1,2,8),true,(80441/500000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 16],⟨areaIndex (0,2,3),true,(44223/62500)⟩⟩, .regular ⟨.polynomial 24,[17, 161],⟨areaIndex (2,3,5),true,(28117/40000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 32],⟨areaIndex (0,2,4),true,(425939/1000000)⟩⟩, .regular ⟨.polynomial 27,[199, 190, 17],⟨areaIndex (0,3,9),true,(83113/250000)⟩⟩,
   .regular ⟨.polynomial 47,[38, 33, 14],⟨areaIndex (0,4,7),true,(72311/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 183, 164],⟨areaIndex (1,8,9),true,(325939/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 177, 9],⟨areaIndex (2,3,4),true,(157619/500000)⟩⟩, .regular ⟨.polynomial 30,[37, 42, 18],⟨areaIndex (2,4,5),true,(51243/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(51243/125000)⟩, ⟨areaIndex (2,3,4),true,(157619/500000)⟩, ⟨areaIndex (1,8,9),true,(325939/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(72311/250000)⟩, ⟨areaIndex (0,3,9),true,(83113/250000)⟩, ⟨areaIndex (0,2,4),true,(425939/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(28117/40000)⟩, ⟨areaIndex (0,2,3),true,(44223/62500)⟩, ⟨areaIndex (1,2,8),true,(80441/500000)⟩,
   ⟨areaIndex (0,2,8),true,(40847/200000)⟩, ⟨areaIndex (0,1,8),true,(8189/50000)⟩, ⟨areaIndex (3,4,7),true,(64619/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[19, 18, 168],⟨areaIndex (4,5,7),true,(318457/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 180, 6, 184, 27],⟨areaIndex (0,2,7),true,(89109/500000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 181, 185, 2, 28],⟨areaIndex (2,5,7),true,(174973/1000000)⟩⟩, .regular ⟨.polynomial 32,[49, 28, 207, 9, 167],⟨areaIndex (3,5,8),true,(22903/200000)⟩⟩,
   .regular ⟨.polynomial 48,[218, 10, 50, 139, 164],⟨areaIndex (0,2,5),true,(19281/200000)⟩⟩, .regular ⟨.polynomial 34,[0, 179, 207, 11, 32],⟨areaIndex (0,3,5),true,(108467/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[197, 174, 20, 2, 19],⟨areaIndex (1,5,8),true,(161939/1000000)⟩⟩, .regular ⟨.polynomial 36,[194, 11, 9, 214, 37, 211, 173],⟨areaIndex (4,8,9),true,(2533/20000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 212, 176, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(2459/15625)⟩⟩, .regular ⟨.polynomial 49,[10, 207, 183, 18, 9, 213, 143],⟨areaIndex (0,4,8),true,(47649/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 3, 184, 18, 16, 197, 37],⟨areaIndex (1,3,8),true,(191703/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 192, 207, 12, 43, 194, 175],⟨areaIndex (4,7,9),true,(3831/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(3831/40000)⟩, ⟨areaIndex (1,3,8),true,(191703/1000000)⟩, ⟨areaIndex (0,4,8),true,(47649/500000)⟩,
   ⟨areaIndex (2,5,8),true,(2459/15625)⟩, ⟨areaIndex (4,8,9),true,(2533/20000)⟩, ⟨areaIndex (1,5,8),true,(161939/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(108467/1000000)⟩, ⟨areaIndex (0,2,5),true,(19281/200000)⟩, ⟨areaIndex (3,5,8),true,(22903/200000)⟩,
   ⟨areaIndex (2,5,7),true,(174973/1000000)⟩, ⟨areaIndex (0,2,7),true,(89109/500000)⟩, ⟨areaIndex (4,5,7),true,(318457/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[206, 11, 203, 191, 147, 23, 146],⟨areaIndex (1,4,7),true,(202011/1000000)⟩⟩, .regular ⟨.polynomial 38,[207, 32, 19, 200, 148, 186, 173],⟨areaIndex (2,4,8),true,(128271/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 182, 8, 38, 9, 37, 148],⟨areaIndex (0,7,8),true,(19709/200000)⟩⟩, .regular ⟨.polynomial 40,[25, 219, 4],⟨areaIndex (0,1,3),true,(448483/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 6, 203],⟨areaIndex (0,1,4),true,(176039/500000)⟩⟩, .regular ⟨.polynomial 41,[26, 7, 3],⟨areaIndex (0,2,4),true,(106951/250000)⟩⟩,
   .regular ⟨.polynomial 42,[222, 3, 41],⟨areaIndex (0,3,7),true,(160069/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 214, 11],⟨areaIndex (0,4,9),true,(78737/250000)⟩⟩,
   .regular ⟨.polynomial 44,[207, 13, 39],⟨areaIndex (1,4,5),true,(191369/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 207, 9],⟨areaIndex (1,4,9),true,(195393/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 13, 41],⟨areaIndex (2,4,5),true,(206723/500000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(293277/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(293277/500000)⟩, ⟨areaIndex (2,4,5),true,(206723/500000)⟩, ⟨areaIndex (1,4,9),true,(195393/500000)⟩,
   ⟨areaIndex (1,4,5),true,(191369/500000)⟩, ⟨areaIndex (0,4,9),true,(78737/250000)⟩, ⟨areaIndex (0,3,7),true,(160069/500000)⟩,
   ⟨areaIndex (0,2,4),true,(106951/250000)⟩, ⟨areaIndex (0,1,4),true,(176039/500000)⟩, ⟨areaIndex (0,1,3),true,(448483/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19709/200000)⟩, ⟨areaIndex (2,4,8),true,(128271/1000000)⟩, ⟨areaIndex (1,4,7),true,(202011/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[25],⟨areaIndex (2,4,5),false,(342381/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(293277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[191, 213, 16, 36, 33, 220, 27],⟨areaIndex (2,3,8),true,(170357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[192, 214, 17, 37, 25, 220, 206],⟨areaIndex (2,7,8),true,(103681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[193, 215, 18, 38, 9, 218, 39],⟨areaIndex (3,7,8),true,(129467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[194, 216, 19, 39, 33, 218, 201],⟨areaIndex (3,8,9),true,(146901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[194, 3, 234, 39, 193, 187],⟨areaIndex (2,8,9),false,(567681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[195, 4, 235, 40, 25, 37],⟨areaIndex (3,5,8),true,(28723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[47, 3, 17, 236, 234, 206, 31],⟨areaIndex (4,5,8),true,(2006/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[194, 216, 223, 226, 220, 19, 206],⟨areaIndex (4,7,8),true,(48863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 45, 213, 217, 250, 18, 17],⟨areaIndex (0,1,7),true,(4761/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 46, 214, 218, 42, 17],⟨areaIndex (0,2,7),true,(11251/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(11251/62500)⟩, ⟨areaIndex (0,1,7),true,(4761/25000)⟩, ⟨areaIndex (4,7,8),true,(48863/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2006/15625)⟩, ⟨areaIndex (3,5,8),true,(28723/250000)⟩, ⟨areaIndex (2,8,9),false,(567681/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(146901/1000000)⟩, ⟨areaIndex (3,7,8),true,(129467/1000000)⟩, ⟨areaIndex (2,7,8),true,(103681/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(170357/500000)⟩, ⟨areaIndex (2,3,4),false,(293277/500000)⟩, ⟨areaIndex (2,4,5),false,(342381/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 47, 215, 219, 200, 243],⟨areaIndex (0,3,7),false,(590057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 48, 216, 220, 172, 228, 16],⟨areaIndex (1,5,7),true,(70127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 49, 217, 221, 172, 212],⟨areaIndex (3,5,7),false,(3779/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 27, 215, 218, 47, 226, 41],⟨areaIndex (1,7,8),true,(141017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 207, 216, 12, 41, 213, 212],⟨areaIndex (3,4,7),true,(2022/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 209, 12, 9, 25, 255, 6],⟨areaIndex (0,1,8),true,(10387/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 210, 13, 10, 49, 37, 6],⟨areaIndex (0,2,8),true,(41259/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 211, 14, 11, 237, 178, 236],⟨areaIndex (1,2,8),true,(32287/200000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 16],⟨areaIndex (0,2,3),true,(177269/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 213],⟨areaIndex (2,3,5),true,(703531/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 32],⟨areaIndex (0,2,4),true,(53733/125000)⟩⟩, .regular ⟨.polynomial 27,[251, 242, 17],⟨areaIndex (0,3,9),true,(332901/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(332901/1000000)⟩, ⟨areaIndex (0,2,4),true,(53733/125000)⟩, ⟨areaIndex (2,3,5),true,(703531/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(177269/250000)⟩, ⟨areaIndex (1,2,8),true,(32287/200000)⟩, ⟨areaIndex (0,2,8),true,(41259/200000)⟩,
   ⟨areaIndex (0,1,8),true,(10387/62500)⟩, ⟨areaIndex (3,4,7),true,(2022/15625)⟩, ⟨areaIndex (1,7,8),true,(141017/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(3779/6250)⟩, ⟨areaIndex (1,5,7),true,(70127/200000)⟩, ⟨areaIndex (0,3,7),false,(590057/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[38, 33, 14],⟨areaIndex (0,4,7),true,(291569/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 235, 216],⟨areaIndex (1,8,9),true,(327017/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[233, 229, 9],⟨areaIndex (2,3,4),true,(19713/62500)⟩⟩, .regular ⟨.polynomial 30,[37, 42, 18],⟨areaIndex (2,4,5),true,(414031/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 18, 220],⟨areaIndex (4,5,7),true,(31911/100000)⟩⟩, .regular ⟨.polynomial 5,[8, 232, 6, 236, 27],⟨areaIndex (0,2,7),true,(90291/500000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 233, 237, 2, 28],⟨areaIndex (2,5,7),true,(177193/1000000)⟩⟩, .regular ⟨.polynomial 32,[49, 28, 259, 9, 219],⟨areaIndex (3,5,8),true,(22991/200000)⟩⟩,
   .regular ⟨.polynomial 48,[270, 10, 50, 191, 216],⟨areaIndex (0,2,5),true,(24167/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 231, 259, 11, 32],⟨areaIndex (0,3,5),true,(108677/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[249, 226, 20, 2, 19],⟨areaIndex (1,5,8),true,(20389/125000)⟩⟩, .regular ⟨.polynomial 36,[246, 11, 9, 266, 37, 263, 225],⟨areaIndex (4,8,9),true,(6353/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(6353/50000)⟩, ⟨areaIndex (1,5,8),true,(20389/125000)⟩, ⟨areaIndex (0,3,5),true,(108677/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(24167/250000)⟩, ⟨areaIndex (3,5,8),true,(22991/200000)⟩, ⟨areaIndex (2,5,7),true,(177193/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(90291/500000)⟩, ⟨areaIndex (4,5,7),true,(31911/100000)⟩, ⟨areaIndex (2,4,5),true,(414031/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(19713/62500)⟩, ⟨areaIndex (1,8,9),true,(327017/1000000)⟩, ⟨areaIndex (0,4,7),true,(291569/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 8,[5, 264, 228, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(79391/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 259, 235, 18, 9, 265, 195],⟨areaIndex (0,4,8),true,(47973/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 3, 236, 18, 16, 249, 37],⟨areaIndex (1,3,8),true,(38521/200000)⟩⟩, .regular ⟨.polynomial 51,[14, 244, 259, 12, 43, 246, 227],⟨areaIndex (4,7,9),true,(48133/500000)⟩⟩,
   .regular ⟨.polynomial 11,[258, 11, 255, 243, 199, 23, 198],⟨areaIndex (1,4,7),true,(25283/125000)⟩⟩, .regular ⟨.polynomial 38,[259, 32, 19, 252, 200, 238, 225],⟨areaIndex (2,4,8),true,(128493/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 234, 8, 38, 9, 37, 200],⟨areaIndex (0,7,8),true,(98927/1000000)⟩⟩, .regular ⟨.polynomial 40,[25, 271, 4],⟨areaIndex (0,1,3),true,(451797/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 6, 255],⟨areaIndex (0,1,4),true,(177569/500000)⟩⟩, .regular ⟨.polynomial 41,[26, 7, 3],⟨areaIndex (0,2,4),true,(215367/500000)⟩⟩,
   .regular ⟨.polynomial 42,[274, 3, 41],⟨areaIndex (0,3,7),true,(160697/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 266, 11],⟨areaIndex (0,4,9),true,(158003/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(158003/500000)⟩, ⟨areaIndex (0,3,7),true,(160697/500000)⟩, ⟨areaIndex (0,2,4),true,(215367/500000)⟩,
   ⟨areaIndex (0,1,4),true,(177569/500000)⟩, ⟨areaIndex (0,1,3),true,(451797/1000000)⟩, ⟨areaIndex (0,7,8),true,(98927/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(128493/1000000)⟩, ⟨areaIndex (1,4,7),true,(25283/125000)⟩, ⟨areaIndex (4,7,9),true,(48133/500000)⟩,
   ⟨areaIndex (1,3,8),true,(38521/200000)⟩, ⟨areaIndex (0,4,8),true,(47973/500000)⟩, ⟨areaIndex (2,5,8),true,(79391/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[259, 13, 39],⟨areaIndex (1,4,5),true,(24031/62500)⟩⟩, .regular ⟨.polynomial 17,[8, 259, 9],⟨areaIndex (1,4,9),true,(39153/100000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 13, 41],⟨areaIndex (2,4,5),true,(415659/1000000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(584341/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (2,4,5),false,(42787/62500)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(584341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[243, 265, 16, 36, 33, 272, 27],⟨areaIndex (2,3,8),true,(341059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[244, 266, 17, 37, 25, 272, 258],⟨areaIndex (2,7,8),true,(103977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[245, 267, 18, 38, 9, 270, 39],⟨areaIndex (3,7,8),true,(129781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[246, 268, 19, 39, 33, 270, 253],⟨areaIndex (3,8,9),true,(1839/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[246, 3, 286, 39, 245, 239],⟨areaIndex (2,8,9),false,(283569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[247, 4, 287, 40, 25, 37],⟨areaIndex (3,5,8),true,(115077/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(115077/1000000)⟩, ⟨areaIndex (2,8,9),false,(283569/500000)⟩, ⟨areaIndex (3,8,9),true,(1839/12500)⟩,
   ⟨areaIndex (3,7,8),true,(129781/1000000)⟩, ⟨areaIndex (2,7,8),true,(103977/1000000)⟩, ⟨areaIndex (2,3,8),true,(341059/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(584341/1000000)⟩, ⟨areaIndex (2,4,5),false,(42787/62500)⟩, ⟨areaIndex (2,4,9),false,(584341/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(415659/1000000)⟩, ⟨areaIndex (1,4,9),true,(39153/100000)⟩, ⟨areaIndex (1,4,5),true,(24031/62500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[47, 3, 17, 288, 286, 258, 31],⟨areaIndex (4,5,8),true,(128637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[246, 268, 275, 278, 272, 19, 258],⟨areaIndex (4,7,8),true,(24439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 45, 265, 269, 302, 18, 17],⟨areaIndex (0,1,7),true,(11989/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 46, 266, 270, 42, 17],⟨areaIndex (0,2,7),true,(45351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 47, 267, 271, 252, 295],⟨areaIndex (0,3,7),false,(294459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 48, 268, 272, 224, 280, 16],⟨areaIndex (1,5,7),true,(175593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 49, 269, 273, 224, 264],⟨areaIndex (3,5,7),false,(301747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 27, 267, 270, 47, 278, 41],⟨areaIndex (1,7,8),true,(70759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 259, 268, 12, 41, 265, 264],⟨areaIndex (3,4,7),true,(12947/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 261, 12, 9, 25, 307, 6],⟨areaIndex (0,1,8),true,(33427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 262, 13, 10, 49, 37, 6],⟨areaIndex (0,2,8),true,(207199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 263, 14, 11, 289, 230, 288],⟨areaIndex (1,2,8),true,(80831/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(80831/500000)⟩, ⟨areaIndex (0,2,8),true,(207199/1000000)⟩, ⟨areaIndex (0,1,8),true,(33427/200000)⟩,
   ⟨areaIndex (3,4,7),true,(12947/100000)⟩, ⟨areaIndex (1,7,8),true,(70759/500000)⟩, ⟨areaIndex (3,5,7),false,(301747/500000)⟩,
   ⟨areaIndex (1,5,7),true,(175593/500000)⟩, ⟨areaIndex (0,3,7),false,(294459/500000)⟩, ⟨areaIndex (0,2,7),true,(45351/250000)⟩,
   ⟨areaIndex (0,1,7),true,(11989/62500)⟩, ⟨areaIndex (4,7,8),true,(24439/250000)⟩, ⟨areaIndex (4,5,8),true,(128637/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[29, 16],⟨areaIndex (0,2,3),true,(354877/500000)⟩⟩, .regular ⟨.polynomial 24,[17, 265],⟨areaIndex (2,3,5),true,(703827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 32],⟨areaIndex (0,2,4),true,(215819/500000)⟩⟩, .regular ⟨.polynomial 27,[303, 294, 17],⟨areaIndex (0,3,9),true,(1041/3125)⟩⟩,
   .regular ⟨.polynomial 47,[38, 33, 14],⟨areaIndex (0,4,7),true,(292629/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 287, 268],⟨areaIndex (1,8,9),true,(163759/500000)⟩⟩,
   .regular ⟨.polynomial 29,[285, 281, 9],⟨areaIndex (2,3,4),true,(31547/100000)⟩⟩, .regular ⟨.polynomial 30,[37, 42, 18],⟨areaIndex (2,4,5),true,(51989/125000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 18, 272],⟨areaIndex (4,5,7),true,(319393/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 284, 6, 288, 27],⟨areaIndex (0,2,7),true,(22707/125000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 285, 289, 2, 28],⟨areaIndex (2,5,7),true,(17821/100000)⟩⟩, .regular ⟨.polynomial 32,[49, 28, 311, 9, 271],⟨areaIndex (3,5,8),true,(28777/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(28777/250000)⟩, ⟨areaIndex (2,5,7),true,(17821/100000)⟩, ⟨areaIndex (0,2,7),true,(22707/125000)⟩,
   ⟨areaIndex (4,5,7),true,(319393/1000000)⟩, ⟨areaIndex (2,4,5),true,(51989/125000)⟩, ⟨areaIndex (2,3,4),true,(31547/100000)⟩,
   ⟨areaIndex (1,8,9),true,(163759/500000)⟩, ⟨areaIndex (0,4,7),true,(292629/1000000)⟩, ⟨areaIndex (0,3,9),true,(1041/3125)⟩,
   ⟨areaIndex (0,2,4),true,(215819/500000)⟩, ⟨areaIndex (2,3,5),true,(703827/1000000)⟩, ⟨areaIndex (0,2,3),true,(354877/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 48,[322, 10, 50, 243, 268],⟨areaIndex (0,2,5),true,(19351/200000)⟩⟩, .regular ⟨.polynomial 34,[0, 283, 311, 11, 32],⟨areaIndex (0,3,5),true,(27189/250000)⟩⟩,
   .regular ⟨.polynomial 35,[301, 278, 20, 2, 19],⟨areaIndex (1,5,8),true,(5113/31250)⟩⟩, .regular ⟨.polynomial 36,[298, 11, 9, 318, 37, 315, 277],⟨areaIndex (4,8,9),true,(63619/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 316, 280, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(6377/40000)⟩⟩, .regular ⟨.polynomial 49,[10, 311, 287, 18, 9, 317, 247],⟨areaIndex (0,4,8),true,(48119/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 3, 288, 18, 16, 301, 37],⟨areaIndex (1,3,8),true,(192971/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 296, 311, 12, 43, 298, 279],⟨areaIndex (4,7,9),true,(96493/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[310, 11, 307, 295, 251, 23, 250],⟨areaIndex (1,4,7),true,(20237/100000)⟩⟩, .regular ⟨.polynomial 38,[311, 32, 19, 304, 252, 290, 277],⟨areaIndex (2,4,8),true,(8037/62500)⟩⟩,
   .regular ⟨.polynomial 39,[21, 286, 8, 38, 9, 37, 252],⟨areaIndex (0,7,8),true,(99087/1000000)⟩⟩, .regular ⟨.polynomial 40,[25, 323, 4],⟨areaIndex (0,1,3),true,(226553/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(226553/500000)⟩, ⟨areaIndex (0,7,8),true,(99087/1000000)⟩, ⟨areaIndex (2,4,8),true,(8037/62500)⟩,
   ⟨areaIndex (1,4,7),true,(20237/100000)⟩, ⟨areaIndex (4,7,9),true,(96493/1000000)⟩, ⟨areaIndex (1,3,8),true,(192971/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(48119/500000)⟩, ⟨areaIndex (2,5,8),true,(6377/40000)⟩, ⟨areaIndex (4,8,9),true,(63619/500000)⟩,
   ⟨areaIndex (1,5,8),true,(5113/31250)⟩, ⟨areaIndex (0,3,5),true,(27189/250000)⟩, ⟨areaIndex (0,2,5),true,(19351/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[26, 6, 307],⟨areaIndex (0,1,4),true,(356373/1000000)⟩⟩, .regular ⟨.polynomial 41,[26, 7, 3],⟨areaIndex (0,2,4),true,(432029/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[326, 3, 41],⟨areaIndex (0,3,7),true,(80467/250000)⟩⟩, .regular ⟨.polynomial 43,[9, 318, 11],⟨areaIndex (0,4,9),true,(79119/250000)⟩⟩,
   .regular ⟨.polynomial 44,[311, 13, 39],⟨areaIndex (1,4,5),true,(385253/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 311, 9],⟨areaIndex (1,4,9),true,(391863/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 13, 41],⟨areaIndex (2,4,5),true,(208327/500000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(291673/500000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (2,4,5),false,(68453/100000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(291673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[295, 317, 16, 36, 33, 324, 27],⟨areaIndex (2,3,8),true,(68241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[296, 318, 17, 37, 25, 324, 310],⟨areaIndex (2,7,8),true,(6507/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(6507/62500)⟩, ⟨areaIndex (2,3,8),true,(68241/200000)⟩, ⟨areaIndex (2,3,4),false,(291673/500000)⟩,
   ⟨areaIndex (2,4,5),false,(68453/100000)⟩, ⟨areaIndex (2,4,9),false,(291673/500000)⟩, ⟨areaIndex (2,4,5),true,(208327/500000)⟩,
   ⟨areaIndex (1,4,9),true,(391863/1000000)⟩, ⟨areaIndex (1,4,5),true,(385253/1000000)⟩, ⟨areaIndex (0,4,9),true,(79119/250000)⟩,
   ⟨areaIndex (0,3,7),true,(80467/250000)⟩, ⟨areaIndex (0,2,4),true,(432029/1000000)⟩, ⟨areaIndex (0,1,4),true,(356373/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[297, 319, 18, 38, 9, 322, 39],⟨areaIndex (3,7,8),true,(1299/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[298, 320, 19, 39, 33, 322, 305],⟨areaIndex (3,8,9),true,(7361/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[298, 3, 338, 39, 297, 291],⟨areaIndex (2,8,9),false,(566899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[299, 4, 339, 40, 25, 37],⟨areaIndex (3,5,8),true,(28789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[47, 3, 17, 340, 338, 310, 31],⟨areaIndex (4,5,8),true,(128751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[298, 320, 327, 330, 324, 19, 310],⟨areaIndex (4,7,8),true,(97769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 45, 317, 321, 354, 18, 17],⟨areaIndex (0,1,7),true,(96199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 46, 318, 322, 42, 17],⟨areaIndex (0,2,7),true,(45507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 47, 319, 323, 304, 347],⟨areaIndex (0,3,7),false,(147101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 48, 320, 324, 276, 332, 16],⟨areaIndex (1,5,7),true,(35143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 49, 321, 325, 276, 316],⟨areaIndex (3,5,7),false,(602977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 27, 319, 322, 47, 330, 41],⟨areaIndex (1,7,8),true,(28349/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28349/200000)⟩, ⟨areaIndex (3,5,7),false,(602977/1000000)⟩, ⟨areaIndex (1,5,7),true,(35143/100000)⟩,
   ⟨areaIndex (0,3,7),false,(147101/250000)⟩, ⟨areaIndex (0,2,7),true,(45507/250000)⟩, ⟨areaIndex (0,1,7),true,(96199/500000)⟩,
   ⟨areaIndex (4,7,8),true,(97769/1000000)⟩, ⟨areaIndex (4,5,8),true,(128751/1000000)⟩, ⟨areaIndex (3,5,8),true,(28789/250000)⟩,
   ⟨areaIndex (2,8,9),false,(566899/1000000)⟩, ⟨areaIndex (3,8,9),true,(7361/50000)⟩, ⟨areaIndex (3,7,8),true,(1299/10000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 311, 320, 12, 41, 317, 316],⟨areaIndex (3,4,7),true,(16187/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 313, 12, 9, 25, 359, 6],⟨areaIndex (0,1,8),true,(167523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 314, 13, 10, 49, 37, 6],⟨areaIndex (0,2,8),true,(103793/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 315, 14, 11, 341, 282, 340],⟨areaIndex (1,2,8),true,(161757/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 16],⟨areaIndex (0,2,3),true,(710049/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 317],⟨areaIndex (2,3,5),true,(351981/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 32],⟨areaIndex (0,2,4),true,(13513/31250)⟩⟩, .regular ⟨.polynomial 27,[355, 346, 17],⟨areaIndex (0,3,9),true,(16661/50000)⟩⟩,
   .regular ⟨.polynomial 47,[38, 33, 14],⟨areaIndex (0,4,7),true,(146547/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 339, 320],⟨areaIndex (1,8,9),true,(65549/200000)⟩⟩,
   .regular ⟨.polynomial 29,[337, 333, 9],⟨areaIndex (2,3,4),true,(39437/125000)⟩⟩, .regular ⟨.polynomial 30,[37, 42, 18],⟨areaIndex (2,4,5),true,(6512/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(6512/15625)⟩, ⟨areaIndex (2,3,4),true,(39437/125000)⟩, ⟨areaIndex (1,8,9),true,(65549/200000)⟩,
   ⟨areaIndex (0,4,7),true,(146547/500000)⟩, ⟨areaIndex (0,3,9),true,(16661/50000)⟩, ⟨areaIndex (0,2,4),true,(13513/31250)⟩,
   ⟨areaIndex (2,3,5),true,(351981/500000)⟩, ⟨areaIndex (0,2,3),true,(710049/1000000)⟩, ⟨areaIndex (1,2,8),true,(161757/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(103793/500000)⟩, ⟨areaIndex (0,1,8),true,(167523/1000000)⟩, ⟨areaIndex (3,4,7),true,(16187/125000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[19, 18, 324],⟨areaIndex (4,5,7),true,(1997/6250)⟩⟩, .regular ⟨.polynomial 5,[8, 336, 6, 340, 27],⟨areaIndex (0,2,7),true,(182137/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 337, 341, 2, 28],⟨areaIndex (2,5,7),true,(11167/62500)⟩⟩, .regular ⟨.polynomial 32,[49, 28, 363, 9, 323],⟨areaIndex (3,5,8),true,(11517/100000)⟩⟩,
   .regular ⟨.polynomial 48,[374, 10, 50, 295, 320],⟨areaIndex (0,2,5),true,(9679/100000)⟩⟩, .regular ⟨.polynomial 34,[0, 335, 363, 11, 32],⟨areaIndex (0,3,5),true,(108789/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[353, 330, 20, 2, 19],⟨areaIndex (1,5,8),true,(163839/1000000)⟩⟩, .regular ⟨.polynomial 36,[350, 11, 9, 370, 37, 367, 329],⟨areaIndex (4,8,9),true,(127319/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 368, 332, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(31943/200000)⟩⟩, .regular ⟨.polynomial 49,[10, 363, 339, 18, 9, 369, 299],⟨areaIndex (0,4,8),true,(6023/62500)⟩⟩,
   .regular ⟨.polynomial 50,[11, 3, 340, 18, 16, 353, 37],⟨areaIndex (1,3,8),true,(24141/125000)⟩⟩, .regular ⟨.polynomial 51,[14, 348, 363, 12, 43, 350, 331],⟨areaIndex (4,7,9),true,(48297/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(48297/500000)⟩, ⟨areaIndex (1,3,8),true,(24141/125000)⟩, ⟨areaIndex (0,4,8),true,(6023/62500)⟩,
   ⟨areaIndex (2,5,8),true,(31943/200000)⟩, ⟨areaIndex (4,8,9),true,(127319/1000000)⟩, ⟨areaIndex (1,5,8),true,(163839/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(108789/1000000)⟩, ⟨areaIndex (0,2,5),true,(9679/100000)⟩, ⟨areaIndex (3,5,8),true,(11517/100000)⟩,
   ⟨areaIndex (2,5,7),true,(11167/62500)⟩, ⟨areaIndex (0,2,7),true,(182137/1000000)⟩, ⟨areaIndex (4,5,7),true,(1997/6250)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 11,[362, 11, 359, 347, 303, 23, 302],⟨areaIndex (1,4,7),true,(202417/1000000)⟩⟩, .regular ⟨.polynomial 38,[363, 32, 19, 356, 304, 342, 329],⟨areaIndex (2,4,8),true,(128637/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 338, 8, 38, 9, 37, 304],⟨areaIndex (0,7,8),true,(19831/200000)⟩⟩, .regular ⟨.polynomial 40,[25, 375, 4],⟨areaIndex (0,1,3),true,(453651/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 6, 359],⟨areaIndex (0,1,4),true,(356891/1000000)⟩⟩, .regular ⟨.polynomial 41,[26, 7, 3],⟨areaIndex (0,2,4),true,(432591/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[378, 3, 41],⟨areaIndex (0,3,7),true,(64411/200000)⟩⟩, .regular ⟨.polynomial 43,[9, 370, 11],⟨areaIndex (0,4,9),true,(316687/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[363, 13, 39],⟨areaIndex (1,4,5),true,(38559/100000)⟩⟩, .regular ⟨.polynomial 17,[8, 363, 9],⟨areaIndex (1,4,9),true,(392011/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 13, 41],⟨areaIndex (2,4,5),true,(417103/1000000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(582897/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(582897/1000000)⟩, ⟨areaIndex (2,4,5),true,(417103/1000000)⟩, ⟨areaIndex (1,4,9),true,(392011/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(38559/100000)⟩, ⟨areaIndex (0,4,9),true,(316687/1000000)⟩, ⟨areaIndex (0,3,7),true,(64411/200000)⟩,
   ⟨areaIndex (0,2,4),true,(432591/1000000)⟩, ⟨areaIndex (0,1,4),true,(356891/1000000)⟩, ⟨areaIndex (0,1,3),true,(453651/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19831/200000)⟩, ⟨areaIndex (2,4,8),true,(128637/1000000)⟩, ⟨areaIndex (1,4,7),true,(202417/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 22,[25],⟨areaIndex (2,4,5),false,(85563/125000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(582897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[347, 369, 16, 36, 33, 376, 27],⟨areaIndex (2,3,8),true,(170633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[348, 370, 17, 37, 25, 376, 362],⟨areaIndex (2,7,8),true,(26043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[349, 371, 18, 38, 9, 374, 39],⟨areaIndex (3,7,8),true,(129949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[350, 372, 19, 39, 33, 374, 357],⟨areaIndex (3,8,9),true,(73633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[350, 3, 390, 39, 349, 343],⟨areaIndex (2,8,9),false,(566797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[351, 4, 391, 40, 25, 37],⟨areaIndex (3,5,8),true,(115191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[47, 3, 17, 392, 390, 362, 31],⟨areaIndex (4,5,8),true,(64401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[350, 372, 379, 382, 376, 19, 362],⟨areaIndex (4,7,8),true,(3911/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 45, 369, 373, 406, 18, 17],⟨areaIndex (0,1,7),true,(48161/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 46, 370, 374, 42, 17],⟨areaIndex (0,2,7),true,(36461/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(36461/200000)⟩, ⟨areaIndex (0,1,7),true,(48161/250000)⟩, ⟨areaIndex (4,7,8),true,(3911/40000)⟩,
   ⟨areaIndex (4,5,8),true,(64401/500000)⟩, ⟨areaIndex (3,5,8),true,(115191/1000000)⟩, ⟨areaIndex (2,8,9),false,(566797/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(73633/500000)⟩, ⟨areaIndex (3,7,8),true,(129949/1000000)⟩, ⟨areaIndex (2,7,8),true,(26043/250000)⟩,
   ⟨areaIndex (2,3,8),true,(170633/500000)⟩, ⟨areaIndex (2,3,4),false,(582897/1000000)⟩, ⟨areaIndex (2,4,5),false,(85563/125000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 47, 371, 375, 356, 399],⟨areaIndex (0,3,7),false,(588171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 48, 372, 376, 328, 384, 16],⟨areaIndex (1,5,7),true,(351539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 49, 373, 377, 328, 368],⟨areaIndex (3,5,7),false,(602743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 27, 371, 374, 47, 382, 41],⟨areaIndex (1,7,8),true,(141847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 363, 372, 12, 41, 369, 368],⟨areaIndex (3,4,7),true,(129507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 365, 12, 9, 25, 411, 6],⟨areaIndex (0,1,8),true,(167689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 366, 13, 10, 49, 37, 6],⟨areaIndex (0,2,8),true,(41551/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 367, 14, 11, 393, 334, 392],⟨areaIndex (1,2,8),true,(161799/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 16],⟨areaIndex (0,2,3),true,(710177/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 369],⟨areaIndex (2,3,5),true,(352011/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 32],⟨areaIndex (0,2,4),true,(10819/25000)⟩⟩, .regular ⟨.polynomial 27,[407, 398, 17],⟨areaIndex (0,3,9),true,(166633/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(166633/500000)⟩, ⟨areaIndex (0,2,4),true,(10819/25000)⟩, ⟨areaIndex (2,3,5),true,(352011/500000)⟩,
   ⟨areaIndex (0,2,3),true,(710177/1000000)⟩, ⟨areaIndex (1,2,8),true,(161799/1000000)⟩, ⟨areaIndex (0,2,8),true,(41551/200000)⟩,
   ⟨areaIndex (0,1,8),true,(167689/1000000)⟩, ⟨areaIndex (3,4,7),true,(129507/1000000)⟩, ⟨areaIndex (1,7,8),true,(141847/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(602743/1000000)⟩, ⟨areaIndex (1,5,7),true,(351539/1000000)⟩, ⟨areaIndex (0,3,7),false,(588171/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[38, 33, 14],⟨areaIndex (0,4,7),true,(146649/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 391, 372],⟨areaIndex (1,8,9),true,(327847/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[389, 385, 9],⟨areaIndex (2,3,4),true,(315507/1000000)⟩⟩, .regular ⟨.polynomial 30,[37, 42, 18],⟨areaIndex (2,4,5),true,(208577/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 18, 376],⟨areaIndex (4,5,7),true,(319577/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 388, 6, 392, 27],⟨areaIndex (0,2,7),true,(182353/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 389, 393, 2, 28],⟨areaIndex (2,5,7),true,(178881/1000000)⟩⟩, .regular ⟨.polynomial 32,[49, 28, 415, 9, 375],⟨areaIndex (3,5,8),true,(115197/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[426, 10, 50, 347, 372],⟨areaIndex (0,2,5),true,(19361/200000)⟩⟩, .regular ⟨.polynomial 34,[0, 387, 415, 11, 32],⟨areaIndex (0,3,5),true,(27201/250000)⟩⟩,
   .regular ⟨.polynomial 35,[405, 382, 20, 2, 19],⟨areaIndex (1,5,8),true,(163939/1000000)⟩⟩, .regular ⟨.polynomial 36,[402, 11, 9, 422, 37, 419, 381],⟨areaIndex (4,8,9),true,(25471/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(25471/200000)⟩, ⟨areaIndex (1,5,8),true,(163939/1000000)⟩, ⟨areaIndex (0,3,5),true,(27201/250000)⟩,
   ⟨areaIndex (0,2,5),true,(19361/200000)⟩, ⟨areaIndex (3,5,8),true,(115197/1000000)⟩, ⟨areaIndex (2,5,7),true,(178881/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(182353/1000000)⟩, ⟨areaIndex (4,5,7),true,(319577/1000000)⟩, ⟨areaIndex (2,4,5),true,(208577/500000)⟩,
   ⟨areaIndex (2,3,4),true,(315507/1000000)⟩, ⟨areaIndex (1,8,9),true,(327847/1000000)⟩, ⟨areaIndex (0,4,7),true,(146649/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 8,[5, 420, 384, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(31969/200000)⟩⟩, .regular ⟨.polynomial 49,[10, 415, 391, 18, 9, 421, 351],⟨areaIndex (0,4,8),true,(48213/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 3, 392, 18, 16, 405, 37],⟨areaIndex (1,3,8),true,(96599/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 400, 415, 12, 43, 402, 383],⟨areaIndex (4,7,9),true,(48319/500000)⟩⟩,
   .regular ⟨.polynomial 38,[414, 31, 18, 407, 355, 393, 380],⟨areaIndex (2,4,8),true,(128657/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 389, 7, 37, 8, 36, 355],⟨areaIndex (0,7,8),true,(6199/62500)⟩⟩,
   .regular ⟨.polynomial 40,[24, 426, 3],⟨areaIndex (0,1,3),true,(453887/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 5, 410],⟨areaIndex (0,1,4),true,(71423/200000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 6, 3],⟨areaIndex (0,2,4),true,(216419/500000)⟩⟩, .regular ⟨.polynomial 42,[429, 3, 40],⟨areaIndex (0,3,7),true,(322133/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 421, 10],⟨areaIndex (0,4,9),true,(316781/1000000)⟩⟩, .regular ⟨.polynomial 44,[414, 12, 38],⟨areaIndex (1,4,5),true,(385741/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(385741/1000000)⟩, ⟨areaIndex (0,4,9),true,(316781/1000000)⟩, ⟨areaIndex (0,3,7),true,(322133/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(216419/500000)⟩, ⟨areaIndex (0,1,4),true,(71423/200000)⟩, ⟨areaIndex (0,1,3),true,(453887/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6199/62500)⟩, ⟨areaIndex (2,4,8),true,(128657/1000000)⟩, ⟨areaIndex (4,7,9),true,(48319/500000)⟩,
   ⟨areaIndex (1,3,8),true,(96599/500000)⟩, ⟨areaIndex (0,4,8),true,(48213/500000)⟩, ⟨areaIndex (2,5,8),true,(31969/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 45,[7, 11, 39],⟨areaIndex (2,4,5),true,(52163/125000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(72837/125000)⟩⟩,
   .regular ⟨.polynomial 22,[23],⟨areaIndex (2,4,5),false,(684493/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(72837/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[397, 419, 14, 34, 31, 426, 25],⟨areaIndex (2,3,8),true,(341293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[398, 420, 15, 35, 23, 426, 412],⟨areaIndex (2,7,8),true,(104199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[399, 421, 16, 36, 8, 424, 37],⟨areaIndex (3,7,8),true,(129969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[400, 422, 17, 37, 31, 424, 407],⟨areaIndex (3,8,9),true,(73643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[400, 3, 440, 37, 399, 393],⟨areaIndex (2,8,9),false,(566753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[401, 4, 441, 38, 23, 35],⟨areaIndex (3,5,8),true,(57603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[45, 3, 16, 442, 440, 412, 29],⟨areaIndex (4,5,8),true,(5153/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[400, 422, 429, 432, 426, 18, 412],⟨areaIndex (4,7,8),true,(48889/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(48889/500000)⟩, ⟨areaIndex (4,5,8),true,(5153/40000)⟩, ⟨areaIndex (3,5,8),true,(57603/500000)⟩,
   ⟨areaIndex (2,8,9),false,(566753/1000000)⟩, ⟨areaIndex (3,8,9),true,(73643/500000)⟩, ⟨areaIndex (3,7,8),true,(129969/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(104199/1000000)⟩, ⟨areaIndex (2,3,8),true,(341293/1000000)⟩, ⟨areaIndex (2,3,4),false,(72837/125000)⟩,
   ⟨areaIndex (2,4,5),false,(684493/1000000)⟩, ⟨areaIndex (2,4,9),false,(72837/125000)⟩, ⟨areaIndex (2,4,5),true,(52163/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 43, 419, 423, 456, 17, 16],⟨areaIndex (0,1,7),true,(12047/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 44, 420, 424, 40, 16],⟨areaIndex (0,2,7),true,(45607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 45, 421, 425, 406, 449],⟨areaIndex (0,3,7),false,(588067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 46, 422, 426, 378, 434, 15],⟨areaIndex (1,5,7),true,(87897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 47, 423, 427, 378, 418],⟨areaIndex (3,5,7),false,(301319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 25, 421, 424, 45, 432, 39],⟨areaIndex (1,7,8),true,(35473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 413, 422, 12, 39, 419, 418],⟨areaIndex (3,4,7),true,(129511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 415, 12, 9, 24, 461, 6],⟨areaIndex (0,1,8),true,(83881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 416, 13, 10, 47, 35, 6],⟨areaIndex (0,2,8),true,(207829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 417, 14, 11, 443, 384, 442],⟨areaIndex (1,2,8),true,(161817/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 16],⟨areaIndex (0,2,3),true,(710233/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 419],⟨areaIndex (2,3,5),true,(704049/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(704049/1000000)⟩, ⟨areaIndex (0,2,3),true,(710233/1000000)⟩, ⟨areaIndex (1,2,8),true,(161817/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(207829/1000000)⟩, ⟨areaIndex (0,1,8),true,(83881/500000)⟩, ⟨areaIndex (3,4,7),true,(129511/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(35473/250000)⟩, ⟨areaIndex (3,5,7),false,(301319/500000)⟩, ⟨areaIndex (1,5,7),true,(87897/250000)⟩,
   ⟨areaIndex (0,3,7),false,(588067/1000000)⟩, ⟨areaIndex (0,2,7),true,(45607/250000)⟩, ⟨areaIndex (0,1,7),true,(12047/62500)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 26,[3, 34, 31],⟨areaIndex (0,2,4),true,(27057/62500)⟩⟩, .regular ⟨.polynomial 27,[457, 448, 17],⟨areaIndex (0,3,9),true,(166643/500000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 32, 14],⟨areaIndex (0,4,7),true,(73347/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 441, 422],⟨areaIndex (1,8,9),true,(81973/250000)⟩⟩,
   .regular ⟨.polynomial 29,[439, 435, 9],⟨areaIndex (2,3,4),true,(315511/1000000)⟩⟩, .regular ⟨.polynomial 30,[36, 40, 18],⟨areaIndex (2,4,5),true,(417327/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 18, 426],⟨areaIndex (4,5,7),true,(319603/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 438, 6, 442, 27],⟨areaIndex (0,2,7),true,(182449/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 439, 443, 2, 28],⟨areaIndex (2,5,7),true,(89487/500000)⟩⟩, .regular ⟨.polynomial 32,[47, 28, 465, 9, 425],⟨areaIndex (3,5,8),true,(115209/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[476, 10, 48, 397, 422],⟨areaIndex (0,2,5),true,(96811/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 437, 465, 11, 32],⟨areaIndex (0,3,5),true,(10881/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(10881/100000)⟩, ⟨areaIndex (0,2,5),true,(96811/1000000)⟩, ⟨areaIndex (3,5,8),true,(115209/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(89487/500000)⟩, ⟨areaIndex (0,2,7),true,(182449/1000000)⟩, ⟨areaIndex (4,5,7),true,(319603/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(417327/1000000)⟩, ⟨areaIndex (2,3,4),true,(315511/1000000)⟩, ⟨areaIndex (1,8,9),true,(81973/250000)⟩,
   ⟨areaIndex (0,4,7),true,(73347/250000)⟩, ⟨areaIndex (0,3,9),true,(166643/500000)⟩, ⟨areaIndex (0,2,4),true,(27057/62500)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 35,[455, 432, 20, 2, 19],⟨areaIndex (1,5,8),true,(10249/62500)⟩⟩, .regular ⟨.polynomial 8,[4, 469, 433, 14, 31, 1, 22],⟨areaIndex (2,5,8),true,(159903/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 464, 440, 17, 8, 470, 400],⟨areaIndex (0,4,8),true,(24113/250000)⟩⟩, .regular ⟨.polynomial 50,[10, 2, 441, 17, 15, 454, 36],⟨areaIndex (1,3,8),true,(193229/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 449, 464, 11, 41, 451, 432],⟨areaIndex (4,7,9),true,(48329/500000)⟩⟩, .regular ⟨.polynomial 38,[463, 30, 17, 456, 404, 442, 429],⟨areaIndex (2,4,8),true,(64333/500000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 438, 6, 36, 7, 35, 404],⟨areaIndex (0,7,8),true,(99197/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 475, 3],⟨areaIndex (0,1,3),true,(453991/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 5, 459],⟨areaIndex (0,1,4),true,(178607/500000)⟩⟩, .regular ⟨.polynomial 41,[24, 6, 3],⟨areaIndex (0,2,4),true,(432947/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[478, 3, 39],⟨areaIndex (0,3,7),true,(161083/500000)⟩⟩, .regular ⟨.polynomial 44,[462, 10, 36],⟨areaIndex (1,4,5),true,(385809/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(385809/1000000)⟩, ⟨areaIndex (0,3,7),true,(161083/500000)⟩, ⟨areaIndex (0,2,4),true,(432947/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(178607/500000)⟩, ⟨areaIndex (0,1,3),true,(453991/1000000)⟩, ⟨areaIndex (0,7,8),true,(99197/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(64333/500000)⟩, ⟨areaIndex (4,7,9),true,(48329/500000)⟩, ⟨areaIndex (1,3,8),true,(193229/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(24113/250000)⟩, ⟨areaIndex (2,5,8),true,(159903/1000000)⟩, ⟨areaIndex (1,5,8),true,(10249/62500)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 45,[6, 10, 37],⟨areaIndex (2,4,5),true,(208697/500000)⟩⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (2,4,9),false,(291303/500000)⟩⟩,
   .regular ⟨.polynomial 22,[21],⟨areaIndex (2,4,5),false,(684489/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(291303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[445, 467, 13, 32, 29, 474, 23],⟨areaIndex (2,3,8),true,(68261/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[446, 468, 14, 33, 21, 474, 460],⟨areaIndex (2,7,8),true,(104211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[447, 469, 15, 34, 7, 472, 35],⟨areaIndex (3,7,8),true,(64989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[448, 470, 16, 35, 29, 472, 455],⟨areaIndex (3,8,9),true,(29459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[448, 3, 488, 35, 447, 441],⟨areaIndex (2,8,9),false,(566733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[449, 4, 489, 36, 21, 33],⟨areaIndex (3,5,8),true,(28803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[43, 3, 15, 490, 488, 460, 27],⟨areaIndex (4,5,8),true,(32209/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 40, 466, 470, 503, 15, 14],⟨areaIndex (0,1,7),true,(192799/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(192799/1000000)⟩, ⟨areaIndex (4,5,8),true,(32209/250000)⟩, ⟨areaIndex (3,5,8),true,(28803/250000)⟩,
   ⟨areaIndex (2,8,9),false,(566733/1000000)⟩, ⟨areaIndex (3,8,9),true,(29459/200000)⟩, ⟨areaIndex (3,7,8),true,(64989/500000)⟩,
   ⟨areaIndex (2,7,8),true,(104211/1000000)⟩, ⟨areaIndex (2,3,8),true,(68261/200000)⟩, ⟨areaIndex (2,3,4),false,(291303/500000)⟩,
   ⟨areaIndex (2,4,5),false,(684489/1000000)⟩, ⟨areaIndex (2,4,9),false,(291303/500000)⟩, ⟨areaIndex (2,4,5),true,(208697/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 41, 467, 471, 37, 14],⟨areaIndex (0,2,7),true,(182483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 42, 468, 472, 453, 496],⟨areaIndex (0,3,7),false,(29401/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 43, 469, 473, 425, 481, 14],⟨areaIndex (1,5,7),true,(35161/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 44, 470, 474, 425, 465],⟨areaIndex (3,5,7),false,(602591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[14, 23, 468, 471, 42, 479, 36],⟨areaIndex (1,7,8),true,(17739/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 460, 469, 11, 36, 466, 465],⟨areaIndex (3,4,7),true,(129513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 462, 11, 8, 22, 508, 6],⟨areaIndex (0,1,8),true,(83897/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 463, 12, 9, 44, 32, 6],⟨areaIndex (0,2,8),true,(103931/500000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 14],⟨areaIndex (0,2,3),true,(355129/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 465],⟨areaIndex (2,3,5),true,(704061/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 494, 484],⟨areaIndex (0,1,9),true,(378799/1000000)⟩⟩, .regular ⟨.polynomial 27,[503, 494, 15],⟨areaIndex (0,3,9),true,(66659/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(66659/200000)⟩, ⟨areaIndex (0,1,9),true,(378799/1000000)⟩, ⟨areaIndex (2,3,5),true,(704061/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(355129/500000)⟩, ⟨areaIndex (0,2,8),true,(103931/500000)⟩, ⟨areaIndex (0,1,8),true,(83897/500000)⟩,
   ⟨areaIndex (3,4,7),true,(129513/1000000)⟩, ⟨areaIndex (1,7,8),true,(17739/125000)⟩, ⟨areaIndex (3,5,7),false,(602591/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(35161/100000)⟩, ⟨areaIndex (0,3,7),false,(29401/50000)⟩, ⟨areaIndex (0,2,7),true,(182483/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 28,[7, 486, 467],⟨areaIndex (1,8,9),true,(40989/125000)⟩⟩, .regular ⟨.polynomial 29,[484, 480, 7],⟨areaIndex (2,3,4),true,(315513/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 36, 15],⟨areaIndex (2,4,5),true,(83481/200000)⟩⟩, .regular ⟨.polynomial 6,[5, 482, 486, 0, 23],⟨areaIndex (2,5,7),true,(22377/125000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 23, 508, 6, 468],⟨areaIndex (3,5,8),true,(57607/500000)⟩⟩, .regular ⟨.polynomial 48,[519, 7, 41, 440, 465],⟨areaIndex (0,2,5),true,(48407/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 480, 508, 8, 27],⟨areaIndex (0,3,5),true,(108813/1000000)⟩⟩, .regular ⟨.polynomial 35,[498, 475, 16, 2, 15],⟨areaIndex (1,5,8),true,(41001/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 512, 476, 11, 26, 1, 18],⟨areaIndex (2,5,8),true,(159929/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 507, 483, 13, 6, 513, 443],⟨areaIndex (0,4,8),true,(96463/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[504, 23, 12, 497, 445, 483, 470],⟨areaIndex (2,4,8),true,(12867/100000)⟩⟩, .regular ⟨.polynomial 39,[14, 479, 4, 29, 5, 28, 445],⟨areaIndex (0,7,8),true,(99203/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(99203/1000000)⟩, ⟨areaIndex (2,4,8),true,(12867/100000)⟩, ⟨areaIndex (0,4,8),true,(96463/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(159929/1000000)⟩, ⟨areaIndex (1,5,8),true,(41001/250000)⟩, ⟨areaIndex (0,3,5),true,(108813/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48407/500000)⟩, ⟨areaIndex (3,5,8),true,(57607/500000)⟩, ⟨areaIndex (2,5,7),true,(22377/125000)⟩,
   ⟨areaIndex (2,4,5),true,(83481/200000)⟩, ⟨areaIndex (2,3,4),true,(315513/1000000)⟩, ⟨areaIndex (1,8,9),true,(40989/125000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 42,[516, 0, 29],⟨areaIndex (0,3,7),true,(322181/1000000)⟩⟩, .regular ⟨.polynomial 44,[500, 5, 26],⟨areaIndex (1,4,5),true,(4823/12500)⟩⟩,
   .regular ⟨.polynomial 45,[3, 5, 27],⟨areaIndex (2,4,5),true,(83487/200000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (2,3,4),false,(116513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[481, 503, 6, 21, 19, 510, 14],⟨areaIndex (2,3,8),true,(34131/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[482, 504, 7, 22, 4, 507, 23],⟨areaIndex (3,7,8),true,(64991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[482, 1, 522, 22, 11, 20],⟨areaIndex (3,5,8),true,(23043/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 25, 498, 502, 454, 510, 5],⟨areaIndex (1,5,7),true,(17581/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 26, 499, 503, 454, 494],⟨areaIndex (3,5,7),false,(602569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[0, 489, 3, 2, 512, 1],⟨areaIndex (1,5,8),true,(164013/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(164013/1000000)⟩, ⟨areaIndex (3,5,7),false,(602569/1000000)⟩, ⟨areaIndex (1,5,7),true,(17581/50000)⟩,
   ⟨areaIndex (3,5,8),true,(23043/200000)⟩, ⟨areaIndex (3,7,8),true,(64991/500000)⟩, ⟨areaIndex (2,3,8),true,(34131/100000)⟩,
   ⟨areaIndex (2,3,4),false,(116513/200000)⟩, ⟨areaIndex (2,4,5),true,(83487/200000)⟩, ⟨areaIndex (1,4,5),true,(4823/12500)⟩,
   ⟨areaIndex (0,3,7),true,(322181/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(378799/1000000)⟩, ⟨areaIndex (0,2,3),true,(355129/500000)⟩,
   ⟨areaIndex (0,3,7),true,(322181/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(66659/200000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(4823/12500)⟩, ⟨areaIndex (1,5,8),true,(164013/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(40989/125000)⟩, ⟨areaIndex (2,3,4),true,(315513/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(34131/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmStage0
