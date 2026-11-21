module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((184053/1000000),(721/1000)), ((113977/1000000),(201211/500000)), ((26349/62500),(881577/1000000)), ((305863/500000),(907/1000)), ((145719/500000),(102133/125000)), ((76443/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((220101/500000),(853663/1000000)), ((149571/1000000),(571263/1000000)), ((113977/1000000),(170277/250000)), ((325777/1000000),(896401/1000000)), ((71/100),(1)), ((30289/250000),(59211/100000))]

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
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(32773837403/50000000000)⟩, ⟨areaIndex (2,3,5),false,(60049543/62500000)⟩, ⟨areaIndex (2,3,4),false,(348229211/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(95350992147/100000000000)⟩, ⟨areaIndex (1,4,9),false,(216130633771/250000000000)⟩, ⟨areaIndex (1,4,5),false,(102133/125000)⟩,
   ⟨areaIndex (1,3,5),false,(989400139/1000000000)⟩, ⟨areaIndex (1,3,4),false,(388732746157/500000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(815947/1000000)⟩, ⟨areaIndex (0,2,9),false,(4166637739/6250000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩,
   ⟨areaIndex (0,1,9),false,(70630950447/100000000000)⟩, ⟨areaIndex (0,1,4),false,(350689441/500000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(145719/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(305782371907/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(163874367/500000000)⟩,
   ⟨areaIndex (0,2,3),true,(22772068377/62500000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(232797885521/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (32773837403/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (60049543/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (348229211/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95350992147/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (216130633771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (102133/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989400139/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (388732746157/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (815947/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (4166637739/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (70630950447/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (350689441/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (145719/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (305782371907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (163874367/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (22772068377/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (232797885521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 2 3 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 9 0 2 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(0,3,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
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
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,1,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 7 0 1 3 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 9 0 1 3 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 26, 23],⟨areaIndex (3,5,7),false,(774793/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 36, 52, 39, 15],⟨areaIndex (1,2,5),true,(104067/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 30, 49, 40, 13],⟨areaIndex (1,2,4),true,(66323/500000)⟩⟩, .regular ⟨.polynomial 3,[30, 27, 29, 28, 5],⟨areaIndex (2,5,7),true,(32897/250000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 23, 50, 37, 11],⟨areaIndex (0,3,9),true,(3999/31250)⟩⟩, .regular ⟨.polynomial 5,[32, 20, 1, 23, 4],⟨areaIndex (2,5,8),true,(99097/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 45, 30, 1, 32, 47, 16],⟨areaIndex (3,4,7),true,(95693/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 36, 31, 56, 50, 43, 11],⟨areaIndex (0,2,7),true,(95283/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 55, 47, 5, 57, 32, 8],⟨areaIndex (0,1,7),true,(52453/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 25, 36, 40, 7, 29, 15],⟨areaIndex (2,4,8),true,(2531/25000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 49, 56, 32, 57, 27, 21],⟨areaIndex (4,7,9),true,(93081/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 50, 40],⟨areaIndex (0,1,9),true,(145453/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(145453/500000)⟩, ⟨areaIndex (4,7,9),true,(93081/1000000)⟩, ⟨areaIndex (2,4,8),true,(2531/25000)⟩,
   ⟨areaIndex (0,1,7),true,(52453/500000)⟩, ⟨areaIndex (0,2,7),true,(95283/1000000)⟩, ⟨areaIndex (3,4,7),true,(95693/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(99097/1000000)⟩, ⟨areaIndex (0,3,9),true,(3999/31250)⟩, ⟨areaIndex (2,5,7),true,(32897/250000)⟩,
   ⟨areaIndex (1,2,4),true,(66323/500000)⟩, ⟨areaIndex (1,2,5),true,(104067/1000000)⟩, ⟨areaIndex (3,5,7),false,(774793/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 36, 5],⟨areaIndex (2,3,4),true,(281693/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 7, 29],⟨areaIndex (2,4,5),true,(293337/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[67],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[54],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 17,[45],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (2,4,5),false,(718307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[33, 51, 62, 70, 68, 58, 7],⟨areaIndex (2,3,8),true,(145337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[34, 52, 63, 71, 16, 54, 40],⟨areaIndex (3,8,9),true,(122299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[32, 44, 61, 14, 68, 9, 41],⟨areaIndex (3,4,7),true,(14527/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[33, 45, 62, 15, 67, 2, 1],⟨areaIndex (3,7,8),true,(124763/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(124763/1000000)⟩, ⟨areaIndex (3,4,7),true,(14527/100000)⟩, ⟨areaIndex (3,8,9),true,(122299/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(145337/500000)⟩, ⟨areaIndex (2,4,5),false,(718307/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,5),true,(293337/1000000)⟩, ⟨areaIndex (2,3,4),true,(281693/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[32, 50, 58, 61, 55, 14, 44],⟨areaIndex (4,7,8),true,(11763/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[30, 41, 55, 56, 63, 12, 52],⟨areaIndex (2,3,8),true,(163271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[31, 42, 56, 57, 63, 50, 22],⟨areaIndex (2,7,8),true,(6087/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[29, 4, 51, 53, 10, 62, 59],⟨areaIndex (1,5,7),true,(20213/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[30, 5, 52, 54, 55, 14],⟨areaIndex (2,5,7),true,(131841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[31, 6, 53, 55, 11, 50],⟨areaIndex (3,5,7),false,(326177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[32, 7, 54, 56, 10, 11],⟨areaIndex (4,5,7),false,(283667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[31, 20, 53, 55, 85, 83, 19],⟨areaIndex (0,1,7),true,(147469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 47, 8, 50, 67, 4],⟨areaIndex (1,5,8),true,(13329/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 48, 9, 51, 60, 4],⟨areaIndex (2,5,8),true,(29433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 49, 9, 50, 86, 85, 2],⟨areaIndex (0,1,8),true,(66209/500000)⟩⟩, .support 19 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [68, 47] ⟨areaIndex (0,3,9),true,(172457/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(172457/1000000)⟩, ⟨areaIndex (0,1,8),true,(66209/500000)⟩, ⟨areaIndex (2,5,8),true,(29433/250000)⟩,
   ⟨areaIndex (1,5,8),true,(13329/100000)⟩, ⟨areaIndex (0,1,7),true,(147469/1000000)⟩, ⟨areaIndex (4,5,7),false,(283667/500000)⟩,
   ⟨areaIndex (3,5,7),false,(326177/500000)⟩, ⟨areaIndex (2,5,7),true,(131841/1000000)⟩, ⟨areaIndex (1,5,7),true,(20213/62500)⟩,
   ⟨areaIndex (2,7,8),true,(6087/62500)⟩, ⟨areaIndex (2,3,8),true,(163271/500000)⟩, ⟨areaIndex (4,7,8),true,(11763/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[9, 51],⟨areaIndex (2,3,5),true,(348621/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 79, 68],⟨areaIndex (0,1,4),true,(159209/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 77, 67],⟨areaIndex (0,1,9),true,(333469/1000000)⟩⟩, .regular ⟨.polynomial 23,[70, 6, 55],⟨areaIndex (1,4,5),true,(31929/100000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 64, 17],⟨areaIndex (2,3,4),true,(33127/100000)⟩⟩, .regular ⟨.polynomial 25,[31, 7, 57],⟨areaIndex (2,4,5),true,(77993/250000)⟩⟩,
   .regular ⟨.polynomial 26,[93, 75, 3, 77, 45],⟨areaIndex (0,1,3),true,(241093/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 67, 69, 1, 45],⟨areaIndex (2,5,7),true,(134763/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[82, 65, 79, 3, 26],⟨areaIndex (1,3,4),true,(251973/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 60, 1, 63, 15],⟨areaIndex (2,5,8),true,(118611/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 70, 92, 83, 8, 72, 30],⟨areaIndex (0,2,7),true,(108157/1000000)⟩⟩, .regular ⟨.polynomial 9,[85, 63, 10, 78, 30, 67, 53],⟨areaIndex (2,4,8),true,(29497/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(29497/250000)⟩, ⟨areaIndex (0,2,7),true,(108157/1000000)⟩, ⟨areaIndex (2,5,8),true,(118611/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(251973/1000000)⟩, ⟨areaIndex (2,5,7),true,(134763/1000000)⟩, ⟨areaIndex (0,1,3),true,(241093/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(77993/250000)⟩, ⟨areaIndex (2,3,4),true,(33127/100000)⟩, ⟨areaIndex (1,4,5),true,(31929/100000)⟩,
   ⟨areaIndex (0,1,9),true,(333469/1000000)⟩, ⟨areaIndex (0,1,4),true,(159209/500000)⟩, ⟨areaIndex (2,3,5),true,(348621/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[3, 87, 94, 77, 10, 65, 33],⟨areaIndex (4,7,9),true,(2739/25000)⟩⟩, .regular ⟨.polynomial 30,[84, 88, 94, 78, 100, 66, 34],⟨areaIndex (5,7,9),true,(126867/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 4, 66],⟨areaIndex (2,4,5),true,(329599/1000000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (1,3,4),false,(340791/500000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (3,4,5),false,(151379/500000)⟩⟩, .regular ⟨.polynomial 18,[12],⟨areaIndex (2,4,5),false,(66873/100000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(670401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[68, 86, 97, 20, 19, 88, 74],⟨areaIndex (3,8,9),true,(64099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[66, 78, 95, 9, 102, 15, 75],⟨areaIndex (3,4,7),true,(76093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[67, 79, 96, 10, 101, 31, 1],⟨areaIndex (3,7,8),true,(131289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[67, 76, 98, 102, 97, 75, 8],⟨areaIndex (7,8,9),true,(4843/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[67, 85, 93, 96, 90, 11, 79],⟨areaIndex (4,7,8),true,(24087/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24087/250000)⟩, ⟨areaIndex (7,8,9),true,(4843/50000)⟩, ⟨areaIndex (3,7,8),true,(131289/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(76093/500000)⟩, ⟨areaIndex (3,8,9),true,(64099/500000)⟩, ⟨areaIndex (2,3,4),false,(670401/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(66873/100000)⟩, ⟨areaIndex (3,4,5),false,(151379/500000)⟩, ⟨areaIndex (1,3,4),false,(340791/500000)⟩,
   ⟨areaIndex (2,4,5),true,(329599/1000000)⟩, ⟨areaIndex (5,7,9),true,(126867/1000000)⟩, ⟨areaIndex (4,7,9),true,(2739/25000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[65, 76, 27, 91, 98, 19, 23],⟨areaIndex (2,3,8),true,(83783/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[66, 77, 28, 92, 98, 85, 17],⟨areaIndex (2,7,8),true,(97753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 86, 88, 45, 97, 22],⟨areaIndex (1,5,7),true,(330723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 87, 89, 26, 12],⟨areaIndex (2,5,7),true,(71223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 88, 90, 46, 85],⟨areaIndex (3,5,7),false,(80307/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 8, 89, 91, 11, 12],⟨areaIndex (4,5,7),false,(262597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[66, 17, 88, 90, 120, 28, 27],⟨areaIndex (0,1,7),true,(1591/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 82, 9, 85, 102, 4],⟨areaIndex (1,5,8),true,(68201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 83, 10, 86, 31, 4],⟨areaIndex (2,5,8),true,(2431/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 84, 9, 85, 31, 120, 2],⟨areaIndex (0,1,8),true,(144621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 85],⟨areaIndex (2,3,5),true,(697603/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 113, 102],⟨areaIndex (0,1,4),true,(330621/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(330621/1000000)⟩, ⟨areaIndex (2,3,5),true,(697603/1000000)⟩, ⟨areaIndex (0,1,8),true,(144621/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2431/20000)⟩, ⟨areaIndex (1,5,8),true,(68201/500000)⟩, ⟨areaIndex (0,1,7),true,(1591/10000)⟩,
   ⟨areaIndex (4,5,7),false,(262597/500000)⟩, ⟨areaIndex (3,5,7),false,(80307/125000)⟩, ⟨areaIndex (2,5,7),true,(71223/500000)⟩,
   ⟨areaIndex (1,5,7),true,(330723/1000000)⟩, ⟨areaIndex (2,7,8),true,(97753/1000000)⟩, ⟨areaIndex (2,3,8),true,(83783/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[5, 111, 101],⟨areaIndex (0,1,9),true,(3451/10000)⟩⟩, .regular ⟨.polynomial 23,[104, 5, 89],⟨areaIndex (1,4,5),true,(161201/500000)⟩⟩,
   .regular ⟨.polynomial 24,[100, 98, 17],⟨areaIndex (2,3,4),true,(169093/500000)⟩⟩, .regular ⟨.polynomial 25,[27, 6, 91],⟨areaIndex (2,4,5),true,(166269/500000)⟩⟩,
   .regular ⟨.polynomial 26,[127, 109, 3, 111, 79],⟨areaIndex (0,1,3),true,(248553/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 101, 103, 1, 22],⟨areaIndex (2,5,7),true,(17863/125000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 99, 113, 3, 60],⟨areaIndex (1,3,4),true,(64159/250000)⟩⟩, .regular ⟨.polynomial 5,[8, 94, 1, 97, 14],⟨areaIndex (2,5,8),true,(121669/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 104, 126, 117, 8, 106, 28],⟨areaIndex (0,2,7),true,(23419/200000)⟩⟩, .regular ⟨.polynomial 9,[119, 97, 10, 112, 64, 101, 87],⟨areaIndex (2,4,8),true,(59011/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 121, 128, 111, 10, 99, 67],⟨areaIndex (4,7,9),true,(13967/125000)⟩⟩, .regular ⟨.polynomial 13,[1, 3, 99],⟨areaIndex (2,4,5),true,(332691/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(332691/1000000)⟩, ⟨areaIndex (4,7,9),true,(13967/125000)⟩, ⟨areaIndex (2,4,8),true,(59011/500000)⟩,
   ⟨areaIndex (0,2,7),true,(23419/200000)⟩, ⟨areaIndex (2,5,8),true,(121669/1000000)⟩, ⟨areaIndex (1,3,4),true,(64159/250000)⟩,
   ⟨areaIndex (2,5,7),true,(17863/125000)⟩, ⟨areaIndex (0,1,3),true,(248553/1000000)⟩, ⟨areaIndex (2,4,5),true,(166269/500000)⟩,
   ⟨areaIndex (2,3,4),true,(169093/500000)⟩, ⟨areaIndex (1,4,5),true,(161201/500000)⟩, ⟨areaIndex (0,1,9),true,(3451/10000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[12],⟨areaIndex (1,3,4),false,(669379/1000000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (3,4,5),false,(302397/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(330907/500000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(667309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[98, 110, 127, 7, 134, 13, 107],⟨areaIndex (3,4,7),true,(3063/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[99, 111, 128, 8, 133, 28, 33],⟨areaIndex (3,7,8),true,(132959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[98, 116, 124, 127, 121, 8, 110],⟨areaIndex (4,7,8),true,(96353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[96, 107, 23, 122, 129, 16, 20],⟨areaIndex (2,3,8),true,(168263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[97, 108, 24, 123, 129, 116, 14],⟨areaIndex (2,7,8),true,(2467/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 117, 119, 76, 128, 19],⟨areaIndex (1,5,7),true,(82849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 118, 120, 23, 10],⟨areaIndex (2,5,7),true,(143587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 119, 121, 77, 116],⟨areaIndex (3,5,7),false,(64123/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(64123/100000)⟩, ⟨areaIndex (2,5,7),true,(143587/1000000)⟩, ⟨areaIndex (1,5,7),true,(82849/250000)⟩,
   ⟨areaIndex (2,7,8),true,(2467/25000)⟩, ⟨areaIndex (2,3,8),true,(168263/500000)⟩, ⟨areaIndex (4,7,8),true,(96353/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(132959/1000000)⟩, ⟨areaIndex (3,4,7),true,(3063/20000)⟩, ⟨areaIndex (2,3,4),false,(667309/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(330907/500000)⟩, ⟨areaIndex (3,4,5),false,(302397/1000000)⟩, ⟨areaIndex (1,3,4),false,(669379/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 120, 122, 9, 10],⟨areaIndex (4,5,7),false,(51949/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[97, 14, 119, 121, 151, 25, 24],⟨areaIndex (0,1,7),true,(81241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 113, 8, 116, 133, 4],⟨areaIndex (1,5,8),true,(136761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 114, 9, 117, 28, 4],⟨areaIndex (2,5,8),true,(61/500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 115, 9, 116, 28, 151, 2],⟨areaIndex (0,1,8),true,(73989/500000)⟩⟩, .regular ⟨.polynomial 20,[8, 116],⟨areaIndex (2,3,5),true,(69853/100000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 144, 133],⟨areaIndex (0,1,4),true,(166989/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 142, 132],⟨areaIndex (0,1,9),true,(174241/500000)⟩⟩,
   .regular ⟨.polynomial 23,[135, 5, 120],⟨areaIndex (1,4,5),true,(322761/1000000)⟩⟩, .regular ⟨.polynomial 24,[131, 129, 16],⟨areaIndex (2,3,4),true,(6783/20000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 6, 122],⟨areaIndex (2,4,5),true,(166511/500000)⟩⟩, .regular ⟨.polynomial 26,[158, 140, 3, 142, 110],⟨areaIndex (0,1,3),true,(125361/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(125361/500000)⟩, ⟨areaIndex (2,4,5),true,(166511/500000)⟩, ⟨areaIndex (2,3,4),true,(6783/20000)⟩,
   ⟨areaIndex (1,4,5),true,(322761/1000000)⟩, ⟨areaIndex (0,1,9),true,(174241/500000)⟩, ⟨areaIndex (0,1,4),true,(166989/500000)⟩,
   ⟨areaIndex (2,3,5),true,(69853/100000)⟩, ⟨areaIndex (0,1,8),true,(73989/500000)⟩, ⟨areaIndex (2,5,8),true,(61/500)⟩,
   ⟨areaIndex (1,5,8),true,(136761/1000000)⟩, ⟨areaIndex (0,1,7),true,(81241/500000)⟩, ⟨areaIndex (4,5,7),false,(51949/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[6, 132, 134, 1, 20],⟨areaIndex (2,5,7),true,(71881/500000)⟩⟩, .regular ⟨.polynomial 27,[147, 130, 144, 3, 91],⟨areaIndex (1,3,4),true,(128643/500000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 125, 1, 128, 14],⟨areaIndex (2,5,8),true,(1527/12500)⟩⟩, .regular ⟨.polynomial 28,[3, 135, 157, 148, 8, 137, 26],⟨areaIndex (0,2,7),true,(119997/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[150, 128, 10, 143, 95, 132, 118],⟨areaIndex (2,4,8),true,(118109/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 152, 159, 142, 10, 130, 98],⟨areaIndex (4,7,9),true,(112253/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 3, 130],⟨areaIndex (2,4,5),true,(333269/1000000)⟩⟩, .regular ⟨.polynomial 15,[12],⟨areaIndex (1,3,4),false,(333011/500000)⟩⟩,
   .regular ⟨.polynomial 17,[14],⟨areaIndex (3,4,5),false,(30147/100000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(13217/20000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(666731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[129, 141, 158, 7, 165, 13, 138],⟨areaIndex (3,4,7),true,(30657/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30657/200000)⟩, ⟨areaIndex (2,3,4),false,(666731/1000000)⟩, ⟨areaIndex (2,4,5),false,(13217/20000)⟩,
   ⟨areaIndex (3,4,5),false,(30147/100000)⟩, ⟨areaIndex (1,3,4),false,(333011/500000)⟩, ⟨areaIndex (2,4,5),true,(333269/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(112253/1000000)⟩, ⟨areaIndex (2,4,8),true,(118109/1000000)⟩, ⟨areaIndex (0,2,7),true,(119997/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1527/12500)⟩, ⟨areaIndex (1,3,4),true,(128643/500000)⟩, ⟨areaIndex (2,5,7),true,(71881/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[130, 142, 159, 8, 164, 28, 64],⟨areaIndex (3,7,8),true,(133307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[129, 147, 155, 158, 152, 8, 141],⟨areaIndex (4,7,8),true,(24091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[127, 138, 23, 153, 160, 16, 20],⟨areaIndex (2,3,8),true,(336819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[128, 139, 24, 154, 160, 147, 14],⟨areaIndex (2,7,8),true,(98777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 148, 150, 107, 159, 19],⟨areaIndex (1,5,7),true,(82873/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 149, 151, 23, 10],⟨areaIndex (2,5,7),true,(71961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 150, 152, 108, 147],⟨areaIndex (3,5,7),false,(641/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 151, 153, 9, 10],⟨areaIndex (4,5,7),false,(259271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[128, 14, 150, 152, 182, 25, 24],⟨areaIndex (0,1,7),true,(81719/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 144, 8, 147, 164, 4],⟨areaIndex (1,5,8),true,(17103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 145, 9, 148, 28, 4],⟨areaIndex (2,5,8),true,(122227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 146, 9, 147, 28, 182, 2],⟨areaIndex (0,1,8),true,(37213/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(37213/250000)⟩, ⟨areaIndex (2,5,8),true,(122227/1000000)⟩, ⟨areaIndex (1,5,8),true,(17103/125000)⟩,
   ⟨areaIndex (0,1,7),true,(81719/500000)⟩, ⟨areaIndex (4,5,7),false,(259271/500000)⟩, ⟨areaIndex (3,5,7),false,(641/1000)⟩,
   ⟨areaIndex (2,5,7),true,(71961/500000)⟩, ⟨areaIndex (1,5,7),true,(82873/250000)⟩, ⟨areaIndex (2,7,8),true,(98777/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(336819/1000000)⟩, ⟨areaIndex (4,7,8),true,(24091/250000)⟩, ⟨areaIndex (3,7,8),true,(133307/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[8, 147],⟨areaIndex (2,3,5),true,(698627/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 175, 164],⟨areaIndex (0,1,4),true,(83713/250000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 173, 163],⟨areaIndex (0,1,9),true,(174719/500000)⟩⟩, .regular ⟨.polynomial 23,[166, 5, 151],⟨areaIndex (1,4,5),true,(40353/125000)⟩⟩,
   .regular ⟨.polynomial 24,[162, 160, 16],⟨areaIndex (2,3,4),true,(67857/200000)⟩⟩, .regular ⟨.polynomial 25,[24, 6, 153],⟨areaIndex (2,4,5),true,(41667/125000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 171, 3, 173, 141],⟨areaIndex (0,1,3),true,(50267/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 163, 165, 1, 20],⟨areaIndex (2,5,7),true,(17993/125000)⟩⟩,
   .regular ⟨.polynomial 27,[178, 161, 175, 3, 122],⟨areaIndex (1,3,4),true,(257377/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 156, 1, 159, 14],⟨areaIndex (2,5,8),true,(24449/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 166, 188, 179, 8, 168, 26],⟨areaIndex (0,2,7),true,(12081/100000)⟩⟩, .regular ⟨.polynomial 9,[181, 159, 10, 174, 126, 163, 149],⟨areaIndex (2,4,8),true,(59059/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(59059/500000)⟩, ⟨areaIndex (0,2,7),true,(12081/100000)⟩, ⟨areaIndex (2,5,8),true,(24449/200000)⟩,
   ⟨areaIndex (1,3,4),true,(257377/1000000)⟩, ⟨areaIndex (2,5,7),true,(17993/125000)⟩, ⟨areaIndex (0,1,3),true,(50267/200000)⟩,
   ⟨areaIndex (2,4,5),true,(41667/125000)⟩, ⟨areaIndex (2,3,4),true,(67857/200000)⟩, ⟨areaIndex (1,4,5),true,(40353/125000)⟩,
   ⟨areaIndex (0,1,9),true,(174719/500000)⟩, ⟨areaIndex (0,1,4),true,(83713/250000)⟩, ⟨areaIndex (2,3,5),true,(698627/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[3, 183, 190, 173, 10, 161, 129],⟨areaIndex (4,7,9),true,(112377/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 3, 161],⟨areaIndex (2,4,5),true,(333363/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12],⟨areaIndex (1,3,4),false,(166287/250000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (3,4,5),false,(301373/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(132143/200000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(666637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[160, 172, 189, 7, 196, 13, 169],⟨areaIndex (3,4,7),true,(19163/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[161, 173, 190, 8, 195, 28, 95],⟨areaIndex (3,7,8),true,(133391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[160, 178, 186, 189, 183, 8, 172],⟨areaIndex (4,7,8),true,(19273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[158, 169, 23, 184, 191, 16, 20],⟨areaIndex (2,3,8),true,(168429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[159, 170, 24, 185, 191, 178, 14],⟨areaIndex (2,7,8),true,(49399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 179, 181, 138, 190, 19],⟨areaIndex (1,5,7),true,(82877/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(82877/250000)⟩, ⟨areaIndex (2,7,8),true,(49399/500000)⟩, ⟨areaIndex (2,3,8),true,(168429/500000)⟩,
   ⟨areaIndex (4,7,8),true,(19273/200000)⟩, ⟨areaIndex (3,7,8),true,(133391/1000000)⟩, ⟨areaIndex (3,4,7),true,(19163/125000)⟩,
   ⟨areaIndex (2,3,4),false,(666637/1000000)⟩, ⟨areaIndex (2,4,5),false,(132143/200000)⟩, ⟨areaIndex (3,4,5),false,(301373/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(166287/250000)⟩, ⟨areaIndex (2,4,5),true,(333363/1000000)⟩, ⟨areaIndex (4,7,9),true,(112377/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 180, 182, 23, 10],⟨areaIndex (2,5,7),true,(143969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 181, 183, 139, 178],⟨areaIndex (3,5,7),false,(320481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 182, 184, 9, 10],⟨areaIndex (4,5,7),false,(518411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[159, 14, 181, 183, 213, 25, 24],⟨areaIndex (0,1,7),true,(81849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 175, 8, 178, 195, 4],⟨areaIndex (1,5,8),true,(68417/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 176, 9, 179, 28, 4],⟨areaIndex (2,5,8),true,(24451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 177, 9, 178, 28, 213, 2],⟨areaIndex (0,1,8),true,(149069/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 178],⟨areaIndex (2,3,5),true,(87331/125000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 206, 195],⟨areaIndex (0,1,4),true,(335069/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 204, 194],⟨areaIndex (0,1,9),true,(174849/500000)⟩⟩,
   .regular ⟨.polynomial 23,[197, 5, 182],⟨areaIndex (1,4,5),true,(161417/500000)⟩⟩, .regular ⟨.polynomial 24,[193, 191, 16],⟨areaIndex (2,3,4),true,(42413/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(42413/125000)⟩, ⟨areaIndex (1,4,5),true,(161417/500000)⟩, ⟨areaIndex (0,1,9),true,(174849/500000)⟩,
   ⟨areaIndex (0,1,4),true,(335069/1000000)⟩, ⟨areaIndex (2,3,5),true,(87331/125000)⟩, ⟨areaIndex (0,1,8),true,(149069/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(24451/200000)⟩, ⟨areaIndex (1,5,8),true,(68417/500000)⟩, ⟨areaIndex (0,1,7),true,(81849/500000)⟩,
   ⟨areaIndex (4,5,7),false,(518411/1000000)⟩, ⟨areaIndex (3,5,7),false,(320481/500000)⟩, ⟨areaIndex (2,5,7),true,(143969/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[24, 6, 184],⟨areaIndex (2,4,5),true,(333373/1000000)⟩⟩, .regular ⟨.polynomial 26,[220, 202, 3, 204, 172],⟨areaIndex (0,1,3),true,(125751/500000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 194, 196, 1, 20],⟨areaIndex (2,5,7),true,(143973/1000000)⟩⟩, .regular ⟨.polynomial 27,[209, 192, 206, 3, 153],⟨areaIndex (1,3,4),true,(25739/100000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 187, 1, 190, 14],⟨areaIndex (2,5,8),true,(122259/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 197, 219, 210, 8, 199, 26],⟨areaIndex (0,2,7),true,(60511/500000)⟩⟩,
   .regular ⟨.polynomial 9,[212, 190, 10, 205, 157, 194, 180],⟨areaIndex (2,4,8),true,(2953/25000)⟩⟩, .regular ⟨.polynomial 29,[3, 214, 221, 204, 10, 192, 160],⟨areaIndex (4,7,9),true,(112407/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 3, 192],⟨areaIndex (2,4,5),true,(333379/1000000)⟩⟩, .regular ⟨.polynomial 15,[12],⟨areaIndex (1,3,4),false,(664931/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14],⟨areaIndex (3,4,5),false,(37669/125000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(82587/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(82587/125000)⟩, ⟨areaIndex (3,4,5),false,(37669/125000)⟩, ⟨areaIndex (1,3,4),false,(664931/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(333379/1000000)⟩, ⟨areaIndex (4,7,9),true,(112407/1000000)⟩, ⟨areaIndex (2,4,8),true,(2953/25000)⟩,
   ⟨areaIndex (0,2,7),true,(60511/500000)⟩, ⟨areaIndex (2,5,8),true,(122259/1000000)⟩, ⟨areaIndex (1,3,4),true,(25739/100000)⟩,
   ⟨areaIndex (2,5,7),true,(143973/1000000)⟩, ⟨areaIndex (0,1,3),true,(125751/500000)⟩, ⟨areaIndex (2,4,5),true,(333373/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(666621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[191, 203, 220, 7, 227, 13, 200],⟨areaIndex (3,4,7),true,(76653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[192, 204, 221, 8, 226, 28, 126],⟨areaIndex (3,7,8),true,(4169/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[191, 209, 217, 220, 214, 8, 203],⟨areaIndex (4,7,8),true,(48183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[189, 200, 23, 215, 222, 16, 20],⟨areaIndex (2,3,8),true,(10527/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[190, 201, 24, 216, 222, 209, 14],⟨areaIndex (2,7,8),true,(98801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 210, 212, 169, 221, 19],⟨areaIndex (1,5,7),true,(331511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 211, 213, 23, 10],⟨areaIndex (2,5,7),true,(143977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 212, 214, 170, 209],⟨areaIndex (3,5,7),false,(160239/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 213, 215, 9, 10],⟨areaIndex (4,5,7),false,(518391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[190, 14, 212, 214, 244, 25, 24],⟨areaIndex (0,1,7),true,(32753/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 206, 8, 209, 226, 4],⟨areaIndex (1,5,8),true,(34209/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(34209/250000)⟩, ⟨areaIndex (0,1,7),true,(32753/200000)⟩, ⟨areaIndex (4,5,7),false,(518391/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(160239/250000)⟩, ⟨areaIndex (2,5,7),true,(143977/1000000)⟩, ⟨areaIndex (1,5,7),true,(331511/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(98801/1000000)⟩, ⟨areaIndex (2,3,8),true,(10527/31250)⟩, ⟨areaIndex (4,7,8),true,(48183/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4169/31250)⟩, ⟨areaIndex (3,4,7),true,(76653/500000)⟩, ⟨areaIndex (2,3,4),false,(666621/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 207, 9, 210, 28, 4],⟨areaIndex (2,5,8),true,(122261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 208, 9, 209, 28, 244, 2],⟨areaIndex (0,1,8),true,(74561/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 209],⟨areaIndex (2,3,5),true,(698651/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 237, 226],⟨areaIndex (0,1,4),true,(167561/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 235, 225],⟨areaIndex (0,1,9),true,(69953/200000)⟩⟩, .regular ⟨.polynomial 24,[223, 221, 15],⟨areaIndex (2,3,4),true,(169653/500000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 5, 214],⟨areaIndex (2,4,5),true,(333381/1000000)⟩⟩, .regular ⟨.polynomial 26,[250, 232, 2, 234, 202],⟨areaIndex (0,1,3),true,(50309/200000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 224, 226, 1, 19],⟨areaIndex (2,5,7),true,(71989/500000)⟩⟩, .regular ⟨.polynomial 27,[239, 222, 236, 3, 183],⟨areaIndex (1,3,4),true,(16087/62500)⟩⟩,
   .regular ⟨.polynomial 28,[2, 226, 248, 239, 6, 228, 24],⟨areaIndex (0,2,7),true,(4843/40000)⟩⟩, .regular ⟨.polynomial 29,[1, 242, 249, 232, 7, 220, 188],⟨areaIndex (4,7,9),true,(56207/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(56207/500000)⟩, ⟨areaIndex (0,2,7),true,(4843/40000)⟩, ⟨areaIndex (1,3,4),true,(16087/62500)⟩,
   ⟨areaIndex (2,5,7),true,(71989/500000)⟩, ⟨areaIndex (0,1,3),true,(50309/200000)⟩, ⟨areaIndex (2,4,5),true,(333381/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(169653/500000)⟩, ⟨areaIndex (0,1,9),true,(69953/200000)⟩, ⟨areaIndex (0,1,4),true,(167561/500000)⟩,
   ⟨areaIndex (2,3,5),true,(698651/1000000)⟩, ⟨areaIndex (0,1,8),true,(74561/500000)⟩, ⟨areaIndex (2,5,8),true,(122261/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[9],⟨areaIndex (3,4,5),false,(301349/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(330347/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(666619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[217, 229, 246, 4, 253, 9, 226],⟨areaIndex (3,4,7),true,(153307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[218, 230, 247, 5, 252, 23, 152],⟨areaIndex (3,7,8),true,(133411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[214, 225, 17, 240, 246, 233, 8],⟨areaIndex (2,7,8),true,(49401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 234, 236, 192, 231],⟨areaIndex (3,5,7),false,(128191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 235, 237, 5, 6],⟨areaIndex (4,5,7),false,(518389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[212, 8, 234, 236, 266, 16, 15],⟨areaIndex (0,1,7),true,(81891/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 228, 4, 231, 18, 12],⟨areaIndex (2,5,8),true,(61131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 229, 30, 230, 18, 265, 1],⟨areaIndex (0,1,8),true,(29827/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 230],⟨areaIndex (2,3,5),true,(174663/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(174663/250000)⟩, ⟨areaIndex (0,1,8),true,(29827/200000)⟩, ⟨areaIndex (2,5,8),true,(61131/500000)⟩,
   ⟨areaIndex (0,1,7),true,(81891/500000)⟩, ⟨areaIndex (4,5,7),false,(518389/1000000)⟩, ⟨areaIndex (3,5,7),false,(128191/200000)⟩,
   ⟨areaIndex (2,7,8),true,(49401/500000)⟩, ⟨areaIndex (3,7,8),true,(133411/1000000)⟩, ⟨areaIndex (3,4,7),true,(153307/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(666619/1000000)⟩, ⟨areaIndex (2,4,5),false,(330347/500000)⟩, ⟨areaIndex (3,4,5),false,(301349/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[1, 258, 247],⟨areaIndex (0,1,4),true,(67027/200000)⟩⟩, .regular ⟨.polynomial 22,[4, 256, 246],⟨areaIndex (0,1,9),true,(174891/500000)⟩⟩,
   .regular ⟨.polynomial 24,[244, 242, 10],⟨areaIndex (2,3,4),true,(339307/1000000)⟩⟩, .regular ⟨.polynomial 25,[44, 5, 235],⟨areaIndex (2,4,5),true,(166691/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 259, 266, 249, 3, 237, 205],⟨areaIndex (4,7,9),true,(3513/31250)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (3,4,5),false,(75337/250000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(660693/1000000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(333309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[0, 16, 248, 250, 1, 2],⟨areaIndex (4,5,7),false,(129597/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[225, 4, 247, 249, 279, 8, 7],⟨areaIndex (0,1,7),true,(163787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 241, 42, 242, 9, 277, 0],⟨areaIndex (0,1,8),true,(74569/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 269, 258],⟨areaIndex (0,1,4),true,(167569/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(167569/500000)⟩, ⟨areaIndex (0,1,8),true,(74569/500000)⟩, ⟨areaIndex (0,1,7),true,(163787/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(129597/250000)⟩, ⟨areaIndex (2,3,4),false,(333309/500000)⟩, ⟨areaIndex (2,4,5),false,(660693/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(75337/250000)⟩, ⟨areaIndex (4,7,9),true,(3513/31250)⟩, ⟨areaIndex (2,4,5),true,(166691/500000)⟩,
   ⟨areaIndex (2,3,4),true,(339307/1000000)⟩, ⟨areaIndex (0,1,9),true,(174891/500000)⟩, ⟨areaIndex (0,1,4),true,(67027/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[2, 267, 257],⟨areaIndex (0,1,9),true,(349787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[229, 8, 251, 253, 283, 1, 0],⟨areaIndex (0,1,7),true,(40947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 245, 46, 246, 2, 281, 0],⟨areaIndex (0,1,8),true,(149139/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 273, 262],⟨areaIndex (0,1,4),true,(335139/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 271, 261],⟨areaIndex (0,1,9),true,(87447/250000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (1,3,4),false,(664861/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(664861/1000000)⟩, ⟨areaIndex (0,1,9),true,(87447/250000)⟩, ⟨areaIndex (0,1,4),true,(335139/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(149139/1000000)⟩, ⟨areaIndex (0,1,7),true,(40947/250000)⟩, ⟨areaIndex (0,1,9),true,(349787/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(87447/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(664861/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(339307/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(4843/50000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmStage1
