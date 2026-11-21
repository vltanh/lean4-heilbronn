module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmmmpmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((28387/200000),(7689/10000)), ((108377/1000000),(201211/500000)), ((58071/125000),(881577/1000000)), ((151971/250000),(907/1000)), ((108377/1000000),(834863/1000000)), ((151971/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((5143/15625),(391483/500000)), ((120279/1000000),(557771/1000000)), ((27321/100000),(443229/500000)), ((180419/500000),(798329/1000000)), ((802377/1000000),(1)), ((120279/1000000),(556159/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(733530830369/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(106647538353/125000000000)⟩, ⟨areaIndex (2,3,5),false,(119599397/125000000)⟩,
   ⟨areaIndex (1,4,9),false,(891623/1000000)⟩, ⟨areaIndex (1,3,9),false,(701458538183/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(989920939/1000000000)⟩,
   ⟨areaIndex (1,2,4),false,(1933/2500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(87494664841/100000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(14862837/25000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(151971/250000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1158054197/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (733530830369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (106647538353/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119599397/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (891623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (701458538183/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989920939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (1933/2500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (87494664841/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (14862837/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (151971/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1158054197/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 1 2 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 1 3 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((879721/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (4,5,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 32, 13],⟨areaIndex (1,4,8),false,(519623/1000000)⟩⟩, .regular ⟨.polynomial 1,[41, 34, 39, 36, 5],⟨areaIndex (1,4,7),true,(129001/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 26, 32, 29, 3],⟨areaIndex (2,3,7),true,(5303/50000)⟩⟩, .regular ⟨.polynomial 3,[60, 40, 52, 47, 13],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 17, 39, 30, 4],⟨areaIndex (1,4,8),true,(771/6250)⟩⟩, .regular ⟨.polynomial 5,[46, 18, 37, 31, 4],⟨areaIndex (2,8,9),true,(24967/250000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 66, 29, 65, 2, 64, 8],⟨areaIndex (0,1,8),true,(101063/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 45, 31, 47, 34, 46, 14],⟨areaIndex (4,5,7),true,(31247/200000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 45, 30, 47, 31, 46, 15],⟨areaIndex (5,7,8),true,(13131/100000)⟩⟩, .regular ⟨.polynomial 9,[47, 34, 42, 40, 45, 36, 15],⟨areaIndex (3,7,9),true,(100673/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 34, 29, 66, 60, 38, 12],⟨areaIndex (0,4,7),true,(11973/100000)⟩⟩, .regular ⟨.polynomial 11,[53, 49, 8],⟨areaIndex (1,2,3),true,(14603/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14603/50000)⟩, ⟨areaIndex (0,4,7),true,(11973/100000)⟩, ⟨areaIndex (3,7,9),true,(100673/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(13131/100000)⟩, ⟨areaIndex (4,5,7),true,(31247/200000)⟩, ⟨areaIndex (0,1,8),true,(101063/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(24967/250000)⟩, ⟨areaIndex (1,4,8),true,(771/6250)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5303/50000)⟩, ⟨areaIndex (1,4,7),true,(129001/1000000)⟩, ⟨areaIndex (1,4,8),false,(519623/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 10, 39],⟨areaIndex (1,2,4),true,(315001/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 8, 31],⟨areaIndex (1,3,4),true,(3867/12500)⟩⟩,
   .regular ⟨.polynomial 14,[52, 47, 4],⟨areaIndex (1,3,9),true,(286673/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 41, 33],⟨areaIndex (2,3,4),true,(295753/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 40, 8],⟨areaIndex (2,4,5),true,(68447/200000)⟩⟩, .regular ⟨.polynomial 17,[43, 11, 30],⟨areaIndex (2,4,9),true,(71467/250000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 40, 9],⟨areaIndex (2,5,8),true,(31731/100000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,4,9),false,(131553/200000)⟩⟩,
   .regular ⟨.polynomial 20,[40],⟨areaIndex (3,5,9),false,(786721/1000000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (1,2,5),true,(14603/50000)⟩⟩,
   .regular ⟨.polynomial 22,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(14603/50000)⟩,
   ⟨areaIndex (3,5,9),false,(786721/1000000)⟩, ⟨areaIndex (2,4,9),false,(131553/200000)⟩, ⟨areaIndex (2,5,8),true,(31731/100000)⟩,
   ⟨areaIndex (2,4,9),true,(71467/250000)⟩, ⟨areaIndex (2,4,5),true,(68447/200000)⟩, ⟨areaIndex (2,3,4),true,(295753/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(286673/1000000)⟩, ⟨areaIndex (1,3,4),true,(3867/12500)⟩, ⟨areaIndex (1,2,4),true,(315001/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[8],⟨areaIndex (2,4,5),false,(704247/1000000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,4),false,(131553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[36, 63, 75, 19, 37, 33],⟨areaIndex (1,2,8),false,(37781/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[37, 64, 76, 20, 84, 15],⟨areaIndex (2,3,8),true,(55613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[37, 25, 78, 83, 76, 11, 48],⟨areaIndex (4,5,7),true,(85537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[38, 1, 78, 83, 77, 12, 49],⟨areaIndex (4,5,8),true,(7439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[38, 57, 19, 85, 39, 82],⟨areaIndex (0,3,7),false,(689/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[0, 47, 77, 80, 84, 60, 52],⟨areaIndex (2,8,9),true,(23621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[5, 54, 66, 74, 17, 61, 47],⟨areaIndex (3,7,9),true,(30699/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[37, 0, 66, 71, 19, 68],⟨areaIndex (1,4,7),true,(66513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[9, 5, 58, 61, 43, 86, 85],⟨areaIndex (0,3,7),false,(313921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 6, 59, 62, 19, 65],⟨areaIndex (2,3,7),true,(65351/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(65351/500000)⟩, ⟨areaIndex (0,3,7),false,(313921/500000)⟩, ⟨areaIndex (1,4,7),true,(66513/500000)⟩,
   ⟨areaIndex (3,7,9),true,(30699/250000)⟩, ⟨areaIndex (2,8,9),true,(23621/200000)⟩, ⟨areaIndex (0,3,7),false,(689/1000)⟩,
   ⟨areaIndex (4,5,8),true,(7439/62500)⟩, ⟨areaIndex (4,5,7),true,(85537/500000)⟩, ⟨areaIndex (2,3,8),true,(55613/500000)⟩,
   ⟨areaIndex (1,2,8),false,(37781/62500)⟩, ⟨areaIndex (2,3,4),false,(131553/200000)⟩, ⟨areaIndex (2,4,5),false,(704247/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 7, 60, 63, 10, 12],⟨areaIndex (3,4,7),false,(524451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 8, 61, 64, 14, 57],⟨areaIndex (3,5,7),false,(65517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[18, 51, 6, 64, 25, 73],⟨areaIndex (1,4,8),true,(7133/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 53, 55, 57, 68, 21, 60],⟨areaIndex (2,8,9),true,(159/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 31, 56, 57, 70, 4],⟨areaIndex (2,3,8),true,(14633/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[20, 53, 56, 58, 91, 88, 86],⟨areaIndex (0,7,8),true,(114987/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[97, 0, 64],⟨areaIndex (0,2,8),true,(300987/1000000)⟩⟩, .regular ⟨.polynomial 25,[92, 1, 59],⟨areaIndex (0,3,7),true,(300987/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[86, 10, 71],⟨areaIndex (1,2,4),true,(159513/500000)⟩⟩, .regular ⟨.polynomial 27,[82, 6, 63],⟨areaIndex (1,3,4),true,(16433/50000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 72, 64],⟨areaIndex (2,3,4),true,(37883/125000)⟩⟩, .regular ⟨.polynomial 29,[74, 71, 18],⟨areaIndex (2,4,5),true,(178537/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(178537/500000)⟩, ⟨areaIndex (2,3,4),true,(37883/125000)⟩, ⟨areaIndex (1,3,4),true,(16433/50000)⟩,
   ⟨areaIndex (1,2,4),true,(159513/500000)⟩, ⟨areaIndex (0,3,7),true,(300987/1000000)⟩, ⟨areaIndex (0,2,8),true,(300987/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(114987/1000000)⟩, ⟨areaIndex (2,3,8),true,(14633/125000)⟩, ⟨areaIndex (2,8,9),true,(159/1250)⟩,
   ⟨areaIndex (1,4,8),true,(7133/50000)⟩, ⟨areaIndex (3,5,7),false,(65517/100000)⟩, ⟨areaIndex (3,4,7),false,(524451/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[74, 8, 61],⟨areaIndex (2,4,9),true,(783/2500)⟩⟩, .regular ⟨.polynomial 31,[19, 62, 61],⟨areaIndex (4,5,9),true,(4766/15625)⟩⟩,
   .regular ⟨.polynomial 2,[3, 74, 80, 77, 25],⟨areaIndex (2,3,7),true,(32917/250000)⟩⟩, .regular ⟨.polynomial 32,[108, 67, 100, 0, 16],⟨areaIndex (2,3,8),true,(122303/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 65, 87, 78, 32],⟨areaIndex (1,4,8),true,(143229/1000000)⟩⟩, .regular ⟨.polynomial 33,[109, 73, 101, 83, 28],⟨areaIndex (0,3,5),true,(12991/125000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 92, 78, 8, 81, 93, 61],⟨areaIndex (4,5,7),true,(21669/125000)⟩⟩, .regular ⟨.polynomial 8,[79, 92, 77, 94, 36, 93, 62],⟨areaIndex (5,7,8),true,(136443/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 80, 75, 34, 94, 8, 33],⟨areaIndex (1,4,7),true,(20019/125000)⟩⟩, .regular ⟨.polynomial 11,[99, 95, 6],⟨areaIndex (1,2,3),true,(79417/250000)⟩⟩,
   .regular ⟨.polynomial 12,[100, 1, 85],⟨areaIndex (1,2,4),true,(43269/125000)⟩⟩, .regular ⟨.polynomial 15,[7, 85, 77],⟨areaIndex (2,3,4),true,(308303/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(308303/1000000)⟩, ⟨areaIndex (1,2,4),true,(43269/125000)⟩, ⟨areaIndex (1,2,3),true,(79417/250000)⟩,
   ⟨areaIndex (1,4,7),true,(20019/125000)⟩, ⟨areaIndex (5,7,8),true,(136443/1000000)⟩, ⟨areaIndex (4,5,7),true,(21669/125000)⟩,
   ⟨areaIndex (0,3,5),true,(12991/125000)⟩, ⟨areaIndex (1,4,8),true,(143229/1000000)⟩, ⟨areaIndex (2,3,8),true,(122303/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32917/250000)⟩, ⟨areaIndex (4,5,9),true,(4766/15625)⟩, ⟨areaIndex (2,4,9),true,(783/2500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[87, 84, 5],⟨areaIndex (2,4,5),true,(44919/125000)⟩⟩, .regular ⟨.polynomial 18,[85, 83, 5],⟨areaIndex (2,5,8),true,(322443/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,4,9),false,(80081/125000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,5),false,(1717/2500)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,5,9),false,(10859/15625)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(79417/250000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(80081/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[76, 16, 23, 122, 115, 6, 87],⟨areaIndex (4,5,7),true,(183011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[77, 16, 117, 25, 116, 7, 88],⟨areaIndex (4,5,8),true,(30203/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[76, 18, 107, 111, 127, 125, 15],⟨areaIndex (0,5,7),true,(1476/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[73, 83, 102, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(117359/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 95, 98, 80, 123, 17],⟨areaIndex (0,3,7),false,(309843/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(309843/500000)⟩, ⟨areaIndex (2,5,8),false,(117359/200000)⟩, ⟨areaIndex (0,5,7),true,(1476/15625)⟩,
   ⟨areaIndex (4,5,8),true,(30203/250000)⟩, ⟨areaIndex (4,5,7),true,(183011/1000000)⟩, ⟨areaIndex (2,3,4),false,(80081/125000)⟩,
   ⟨areaIndex (1,2,5),true,(79417/250000)⟩, ⟨areaIndex (2,5,9),false,(10859/15625)⟩, ⟨areaIndex (2,4,5),false,(1717/2500)⟩,
   ⟨areaIndex (2,4,9),false,(80081/125000)⟩, ⟨areaIndex (2,5,8),true,(322443/1000000)⟩, ⟨areaIndex (2,4,5),true,(44919/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 96, 99, 12, 102],⟨areaIndex (2,3,7),true,(67861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 97, 100, 6, 49],⟨areaIndex (3,4,7),false,(508583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 87, 34, 100, 15, 109],⟨areaIndex (1,4,8),true,(75497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 19, 97, 99, 9, 116],⟨areaIndex (1,2,7),true,(23641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 90, 92, 94, 105, 27, 97],⟨areaIndex (2,8,9),true,(26653/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[56, 89, 92, 94, 33, 7, 122],⟨areaIndex (0,7,8),true,(117759/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[133, 0, 100],⟨areaIndex (0,2,8),true,(303759/1000000)⟩⟩, .regular ⟨.polynomial 25,[128, 1, 95],⟨areaIndex (0,3,7),true,(303759/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 23, 107],⟨areaIndex (1,2,4),true,(86929/250000)⟩⟩, .regular ⟨.polynomial 36,[5, 115, 103],⟨areaIndex (1,2,8),true,(70141/250000)⟩⟩,
   .regular ⟨.polynomial 27,[119, 7, 100],⟨areaIndex (1,3,4),true,(168497/500000)⟩⟩, .regular ⟨.polynomial 29,[110, 107, 15],⟨areaIndex (2,4,5),true,(369011/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(369011/1000000)⟩, ⟨areaIndex (1,3,4),true,(168497/500000)⟩, ⟨areaIndex (1,2,8),true,(70141/250000)⟩,
   ⟨areaIndex (1,2,4),true,(86929/250000)⟩, ⟨areaIndex (0,3,7),true,(303759/1000000)⟩, ⟨areaIndex (0,2,8),true,(303759/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(117759/1000000)⟩, ⟨areaIndex (2,8,9),true,(26653/200000)⟩, ⟨areaIndex (1,2,7),true,(23641/250000)⟩,
   ⟨areaIndex (1,4,8),true,(75497/500000)⟩, ⟨areaIndex (3,4,7),false,(508583/1000000)⟩, ⟨areaIndex (2,3,7),true,(67861/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[110, 7, 97],⟨areaIndex (2,4,9),true,(63853/200000)⟩⟩, .regular ⟨.polynomial 31,[16, 98, 97],⟨areaIndex (4,5,9),true,(76703/250000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 108, 4, 110, 15],⟨areaIndex (1,2,7),true,(23703/250000)⟩⟩, .regular ⟨.polynomial 32,[144, 103, 136, 14, 15],⟨areaIndex (2,3,8),true,(124521/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 101, 123, 114, 25],⟨areaIndex (1,4,8),true,(151221/1000000)⟩⟩, .regular ⟨.polynomial 38,[147, 119, 35, 23, 94],⟨areaIndex (0,2,5),true,(98549/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 110, 138, 120, 26],⟨areaIndex (0,3,5),true,(107319/1000000)⟩⟩, .regular ⟨.polynomial 8,[115, 128, 113, 130, 29, 129, 98],⟨areaIndex (5,7,8),true,(137131/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 116, 111, 26, 130, 8, 69],⟨areaIndex (1,4,7),true,(170107/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 131, 20],⟨areaIndex (1,2,3),true,(161767/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 1, 121],⟨areaIndex (1,2,4),true,(357919/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 129, 117],⟨areaIndex (1,2,8),true,(70203/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(70203/250000)⟩, ⟨areaIndex (1,2,4),true,(357919/1000000)⟩, ⟨areaIndex (1,2,3),true,(161767/500000)⟩,
   ⟨areaIndex (1,4,7),true,(170107/1000000)⟩, ⟨areaIndex (5,7,8),true,(137131/1000000)⟩, ⟨areaIndex (0,3,5),true,(107319/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98549/1000000)⟩, ⟨areaIndex (1,4,8),true,(151221/1000000)⟩, ⟨areaIndex (2,3,8),true,(124521/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(23703/250000)⟩, ⟨areaIndex (4,5,9),true,(76703/250000)⟩, ⟨areaIndex (2,4,9),true,(63853/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[8, 122, 114],⟨areaIndex (2,3,4),true,(310521/1000000)⟩⟩, .regular ⟨.polynomial 18,[121, 119, 5],⟨areaIndex (2,5,8),true,(323131/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,9),false,(630989/1000000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,5),false,(136147/200000)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,5,9),false,(173297/250000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(161767/500000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,3,4),false,(630989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[112, 30, 23, 158, 151, 19, 123],⟨areaIndex (4,5,7),true,(93567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[113, 16, 153, 25, 152, 20, 124],⟨areaIndex (4,5,8),true,(6091/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[112, 32, 143, 18, 163, 15, 14],⟨areaIndex (0,5,7),true,(95699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[109, 119, 138, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(583243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 131, 134, 116, 159, 16],⟨areaIndex (0,3,7),false,(616809/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(616809/1000000)⟩, ⟨areaIndex (2,5,8),false,(583243/1000000)⟩, ⟨areaIndex (0,5,7),true,(95699/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6091/50000)⟩, ⟨areaIndex (4,5,7),true,(93567/500000)⟩, ⟨areaIndex (2,3,4),false,(630989/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(161767/500000)⟩, ⟨areaIndex (2,5,9),false,(173297/250000)⟩, ⟨areaIndex (2,4,5),false,(136147/200000)⟩,
   ⟨areaIndex (2,4,9),false,(630989/1000000)⟩, ⟨areaIndex (2,5,8),true,(323131/1000000)⟩, ⟨areaIndex (2,3,4),true,(310521/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 132, 135, 11, 138],⟨areaIndex (2,3,7),true,(68617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 133, 136, 6, 85],⟨areaIndex (3,4,7),false,(500387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 123, 33, 136, 15, 145],⟨areaIndex (1,4,8),true,(155039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 19, 133, 135, 9, 15],⟨areaIndex (1,2,7),true,(24091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 126, 128, 130, 141, 27, 133],⟨areaIndex (2,8,9),true,(33763/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[92, 125, 128, 130, 33, 7, 158],⟨areaIndex (0,7,8),true,(118233/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[169, 0, 136],⟨areaIndex (0,2,8),true,(304233/1000000)⟩⟩, .regular ⟨.polynomial 25,[164, 1, 131],⟨areaIndex (0,3,7),true,(304233/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 23, 143],⟨areaIndex (1,2,4),true,(359471/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 151, 139],⟨areaIndex (1,2,8),true,(70591/250000)⟩⟩,
   .regular ⟨.polynomial 27,[155, 7, 136],⟨areaIndex (1,3,4),true,(341039/1000000)⟩⟩, .regular ⟨.polynomial 29,[146, 143, 15],⟨areaIndex (2,4,5),true,(186567/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(186567/500000)⟩, ⟨areaIndex (1,3,4),true,(341039/1000000)⟩, ⟨areaIndex (1,2,8),true,(70591/250000)⟩,
   ⟨areaIndex (1,2,4),true,(359471/1000000)⟩, ⟨areaIndex (0,3,7),true,(304233/1000000)⟩, ⟨areaIndex (0,2,8),true,(304233/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(118233/1000000)⟩, ⟨areaIndex (2,8,9),true,(33763/250000)⟩, ⟨areaIndex (1,2,7),true,(24091/250000)⟩,
   ⟨areaIndex (1,4,8),true,(155039/1000000)⟩, ⟨areaIndex (3,4,7),false,(500387/1000000)⟩, ⟨areaIndex (2,3,7),true,(68617/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[146, 7, 133],⟨areaIndex (2,4,9),true,(80263/250000)⟩⟩, .regular ⟨.polynomial 31,[16, 134, 133],⟨areaIndex (4,5,9),true,(15391/50000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 144, 4, 146, 15],⟨areaIndex (1,2,7),true,(24153/250000)⟩⟩, .regular ⟨.polynomial 32,[180, 139, 172, 14, 15],⟨areaIndex (2,3,8),true,(12533/100000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 137, 159, 150, 25],⟨areaIndex (1,4,8),true,(38817/250000)⟩⟩, .regular ⟨.polynomial 38,[183, 155, 34, 23, 130],⟨areaIndex (0,2,5),true,(50137/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 146, 174, 156, 26],⟨areaIndex (0,3,5),true,(108511/1000000)⟩⟩, .regular ⟨.polynomial 8,[151, 164, 149, 166, 29, 165, 134],⟨areaIndex (5,7,8),true,(137223/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 152, 147, 26, 166, 8, 105],⟨areaIndex (1,4,7),true,(172749/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 167, 20],⟨areaIndex (1,2,3),true,(163423/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 1, 157],⟨areaIndex (1,2,4),true,(362361/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 165, 153],⟨areaIndex (1,2,8),true,(70653/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(70653/250000)⟩, ⟨areaIndex (1,2,4),true,(362361/1000000)⟩, ⟨areaIndex (1,2,3),true,(163423/500000)⟩,
   ⟨areaIndex (1,4,7),true,(172749/1000000)⟩, ⟨areaIndex (5,7,8),true,(137223/1000000)⟩, ⟨areaIndex (0,3,5),true,(108511/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50137/500000)⟩, ⟨areaIndex (1,4,8),true,(38817/250000)⟩, ⟨areaIndex (2,3,8),true,(12533/100000)⟩,
   ⟨areaIndex (1,2,7),true,(24153/250000)⟩, ⟨areaIndex (4,5,9),true,(15391/50000)⟩, ⟨areaIndex (2,4,9),true,(80263/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[8, 158, 150],⟨areaIndex (2,3,4),true,(31133/100000)⟩⟩, .regular ⟨.polynomial 18,[157, 155, 5],⟨areaIndex (2,5,8),true,(323223/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,9),false,(313433/500000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,5),false,(169737/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,5,9),false,(34609/50000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(163423/500000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,3,4),false,(313433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[148, 30, 23, 194, 187, 19, 159],⟨areaIndex (4,5,7),true,(18869/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[149, 16, 189, 25, 188, 20, 160],⟨areaIndex (4,5,8),true,(122251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[148, 32, 179, 18, 199, 15, 14],⟨areaIndex (0,5,7),true,(48067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[145, 155, 174, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(581751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 167, 170, 152, 195, 16],⟨areaIndex (0,3,7),false,(24637/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(24637/40000)⟩, ⟨areaIndex (2,5,8),false,(581751/1000000)⟩, ⟨areaIndex (0,5,7),true,(48067/500000)⟩,
   ⟨areaIndex (4,5,8),true,(122251/1000000)⟩, ⟨areaIndex (4,5,7),true,(18869/100000)⟩, ⟨areaIndex (2,3,4),false,(313433/500000)⟩,
   ⟨areaIndex (1,2,5),true,(163423/500000)⟩, ⟨areaIndex (2,5,9),false,(34609/50000)⟩, ⟨areaIndex (2,4,5),false,(169737/250000)⟩,
   ⟨areaIndex (2,4,9),false,(313433/500000)⟩, ⟨areaIndex (2,5,8),true,(323223/1000000)⟩, ⟨areaIndex (2,3,4),true,(31133/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 168, 171, 11, 174],⟨areaIndex (2,3,7),true,(68853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 169, 172, 6, 121],⟨areaIndex (3,4,7),false,(497049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 159, 33, 172, 15, 181],⟨areaIndex (1,4,8),true,(78359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 19, 169, 171, 9, 15],⟨areaIndex (1,2,7),true,(97429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 162, 164, 166, 177, 27, 169],⟨areaIndex (2,8,9),true,(135669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[128, 161, 164, 166, 33, 7, 194],⟨areaIndex (0,7,8),true,(5917/50000)⟩⟩,
   .regular ⟨.polynomial 24,[205, 0, 172],⟨areaIndex (0,2,8),true,(15217/50000)⟩⟩, .regular ⟨.polynomial 25,[200, 1, 167],⟨areaIndex (0,3,7),true,(15217/50000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 23, 179],⟨areaIndex (1,2,4),true,(181589/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 187, 175],⟨areaIndex (1,2,8),true,(283429/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[191, 7, 172],⟨areaIndex (1,3,4),true,(171359/500000)⟩⟩, .regular ⟨.polynomial 29,[182, 179, 15],⟨areaIndex (2,4,5),true,(37469/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(37469/100000)⟩, ⟨areaIndex (1,3,4),true,(171359/500000)⟩, ⟨areaIndex (1,2,8),true,(283429/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(181589/500000)⟩, ⟨areaIndex (0,3,7),true,(15217/50000)⟩, ⟨areaIndex (0,2,8),true,(15217/50000)⟩,
   ⟨areaIndex (0,7,8),true,(5917/50000)⟩, ⟨areaIndex (2,8,9),true,(135669/1000000)⟩, ⟨areaIndex (1,2,7),true,(97429/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(78359/500000)⟩, ⟨areaIndex (3,4,7),false,(497049/1000000)⟩, ⟨areaIndex (2,3,7),true,(68853/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[182, 7, 169],⟨areaIndex (2,4,9),true,(321669/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 170, 169],⟨areaIndex (4,5,9),true,(308251/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 180, 4, 182, 15],⟨areaIndex (1,2,7),true,(97559/1000000)⟩⟩, .regular ⟨.polynomial 32,[216, 175, 208, 14, 15],⟨areaIndex (2,3,8),true,(125581/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 173, 195, 186, 25],⟨areaIndex (1,4,8),true,(156839/1000000)⟩⟩, .regular ⟨.polynomial 38,[219, 191, 34, 23, 166],⟨areaIndex (0,2,5),true,(50513/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 182, 210, 192, 26],⟨areaIndex (0,3,5),true,(108899/1000000)⟩⟩, .regular ⟨.polynomial 8,[187, 200, 185, 202, 29, 201, 170],⟨areaIndex (5,7,8),true,(34309/250000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 188, 183, 26, 202, 8, 141],⟨areaIndex (1,4,7),true,(1741/10000)⟩⟩, .regular ⟨.polynomial 11,[6, 203, 20],⟨areaIndex (1,2,3),true,(65653/200000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 1, 193],⟨areaIndex (1,2,4),true,(364659/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 201, 189],⟨areaIndex (1,2,8),true,(283559/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(283559/1000000)⟩, ⟨areaIndex (1,2,4),true,(364659/1000000)⟩, ⟨areaIndex (1,2,3),true,(65653/200000)⟩,
   ⟨areaIndex (1,4,7),true,(1741/10000)⟩, ⟨areaIndex (5,7,8),true,(34309/250000)⟩, ⟨areaIndex (0,3,5),true,(108899/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50513/500000)⟩, ⟨areaIndex (1,4,8),true,(156839/1000000)⟩, ⟨areaIndex (2,3,8),true,(125581/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(97559/1000000)⟩, ⟨areaIndex (4,5,9),true,(308251/1000000)⟩, ⟨areaIndex (2,4,9),true,(321669/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[8, 194, 186],⟨areaIndex (2,3,4),true,(311581/1000000)⟩⟩, .regular ⟨.polynomial 18,[193, 191, 5],⟨areaIndex (2,5,8),true,(80809/250000)⟩⟩,
   .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,9),false,(62531/100000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,5),false,(678331/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,5,9),false,(691749/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(65653/200000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,3,4),false,(62531/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[184, 30, 23, 230, 223, 19, 195],⟨areaIndex (4,5,7),true,(37851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[185, 16, 225, 25, 224, 20, 196],⟨areaIndex (4,5,8),true,(122413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[184, 32, 215, 18, 235, 15, 14],⟨areaIndex (0,5,7),true,(9631/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[181, 191, 210, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(581159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 203, 206, 188, 231, 16],⟨areaIndex (0,3,7),false,(307811/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(307811/500000)⟩, ⟨areaIndex (2,5,8),false,(581159/1000000)⟩, ⟨areaIndex (0,5,7),true,(9631/100000)⟩,
   ⟨areaIndex (4,5,8),true,(122413/1000000)⟩, ⟨areaIndex (4,5,7),true,(37851/200000)⟩, ⟨areaIndex (2,3,4),false,(62531/100000)⟩,
   ⟨areaIndex (1,2,5),true,(65653/200000)⟩, ⟨areaIndex (2,5,9),false,(691749/1000000)⟩, ⟨areaIndex (2,4,5),false,(678331/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(62531/100000)⟩, ⟨areaIndex (2,5,8),true,(80809/250000)⟩, ⟨areaIndex (2,3,4),true,(311581/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 204, 207, 11, 210],⟨areaIndex (2,3,7),true,(68933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 205, 208, 6, 157],⟨areaIndex (3,4,7),false,(247901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 195, 33, 208, 15, 217],⟨areaIndex (1,4,8),true,(3149/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 19, 205, 207, 9, 15],⟨areaIndex (1,2,7),true,(97907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 198, 200, 202, 213, 27, 205],⟨areaIndex (2,8,9),true,(33973/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[164, 197, 200, 202, 33, 7, 230],⟨areaIndex (0,7,8),true,(59187/500000)⟩⟩,
   .regular ⟨.polynomial 24,[241, 0, 208],⟨areaIndex (0,2,8),true,(152187/500000)⟩⟩, .regular ⟨.polynomial 25,[236, 1, 203],⟨areaIndex (0,3,7),true,(152187/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 23, 215],⟨areaIndex (1,2,4),true,(365007/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 223, 211],⟨areaIndex (1,2,8),true,(283907/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[227, 7, 208],⟨areaIndex (1,3,4),true,(6869/20000)⟩⟩, .regular ⟨.polynomial 29,[218, 215, 15],⟨areaIndex (2,4,5),true,(75051/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(75051/200000)⟩, ⟨areaIndex (1,3,4),true,(6869/20000)⟩, ⟨areaIndex (1,2,8),true,(283907/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(365007/1000000)⟩, ⟨areaIndex (0,3,7),true,(152187/500000)⟩, ⟨areaIndex (0,2,8),true,(152187/500000)⟩,
   ⟨areaIndex (0,7,8),true,(59187/500000)⟩, ⟨areaIndex (2,8,9),true,(33973/250000)⟩, ⟨areaIndex (1,2,7),true,(97907/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(3149/20000)⟩, ⟨areaIndex (3,4,7),false,(247901/500000)⟩, ⟨areaIndex (2,3,7),true,(68933/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[218, 7, 205],⟨areaIndex (2,4,9),true,(80473/250000)⟩⟩, .regular ⟨.polynomial 31,[16, 206, 205],⟨areaIndex (4,5,9),true,(308413/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 216, 4, 218, 15],⟨areaIndex (1,2,7),true,(48981/500000)⟩⟩, .regular ⟨.polynomial 32,[252, 211, 244, 14, 15],⟨areaIndex (2,3,8),true,(125667/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 209, 231, 222, 25],⟨areaIndex (1,4,8),true,(78751/500000)⟩⟩, .regular ⟨.polynomial 38,[255, 227, 34, 23, 202],⟨areaIndex (0,2,5),true,(10131/100000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 218, 246, 228, 26],⟨areaIndex (0,3,5),true,(109037/1000000)⟩⟩, .regular ⟨.polynomial 8,[223, 236, 221, 238, 29, 237, 206],⟨areaIndex (5,7,8),true,(137237/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 224, 219, 26, 238, 8, 177],⟨areaIndex (1,4,7),true,(174669/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 239, 20],⟨areaIndex (1,2,3),true,(82207/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 1, 229],⟨areaIndex (1,2,4),true,(365631/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 237, 225],⟨areaIndex (1,2,8),true,(141981/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(141981/500000)⟩, ⟨areaIndex (1,2,4),true,(365631/1000000)⟩, ⟨areaIndex (1,2,3),true,(82207/250000)⟩,
   ⟨areaIndex (1,4,7),true,(174669/1000000)⟩, ⟨areaIndex (5,7,8),true,(137237/1000000)⟩, ⟨areaIndex (0,3,5),true,(109037/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(10131/100000)⟩, ⟨areaIndex (1,4,8),true,(78751/500000)⟩, ⟨areaIndex (2,3,8),true,(125667/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(48981/500000)⟩, ⟨areaIndex (4,5,9),true,(308413/1000000)⟩, ⟨areaIndex (2,4,9),true,(80473/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[8, 230, 222],⟨areaIndex (2,3,4),true,(311667/1000000)⟩⟩, .regular ⟨.polynomial 18,[229, 227, 5],⟨areaIndex (2,5,8),true,(323237/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,9),false,(124949/200000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (2,4,5),false,(169527/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14],⟨areaIndex (2,5,9),false,(691587/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(82207/250000)⟩⟩,
   .regular ⟨.polynomial 23,[18],⟨areaIndex (2,3,4),false,(124949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[220, 30, 23, 266, 259, 19, 231],⟨areaIndex (4,5,7),true,(189459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[221, 16, 261, 25, 260, 20, 232],⟨areaIndex (4,5,8),true,(15309/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[220, 32, 251, 18, 271, 15, 14],⟨areaIndex (0,5,7),true,(96377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[217, 227, 246, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(72617/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 239, 242, 224, 267, 16],⟨areaIndex (0,3,7),false,(76939/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(76939/125000)⟩, ⟨areaIndex (2,5,8),false,(72617/125000)⟩, ⟨areaIndex (0,5,7),true,(96377/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(15309/125000)⟩, ⟨areaIndex (4,5,7),true,(189459/1000000)⟩, ⟨areaIndex (2,3,4),false,(124949/200000)⟩,
   ⟨areaIndex (1,2,5),true,(82207/250000)⟩, ⟨areaIndex (2,5,9),false,(691587/1000000)⟩, ⟨areaIndex (2,4,5),false,(169527/250000)⟩,
   ⟨areaIndex (2,4,9),false,(124949/200000)⟩, ⟨areaIndex (2,5,8),true,(323237/1000000)⟩, ⟨areaIndex (2,3,4),true,(311667/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 240, 243, 11, 246],⟨areaIndex (2,3,7),true,(137923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 241, 244, 6, 193],⟨areaIndex (3,4,7),false,(495349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 231, 33, 244, 15, 253],⟨areaIndex (1,4,8),true,(157737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 19, 241, 243, 9, 15],⟨areaIndex (1,2,7),true,(98099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 234, 236, 238, 249, 27, 241],⟨areaIndex (2,8,9),true,(135973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[200, 233, 236, 238, 33, 7, 266],⟨areaIndex (0,7,8),true,(59193/500000)⟩⟩,
   .regular ⟨.polynomial 24,[277, 0, 244],⟨areaIndex (0,2,8),true,(152193/500000)⟩⟩, .regular ⟨.polynomial 25,[272, 1, 239],⟨areaIndex (0,3,7),true,(152193/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 23, 251],⟨areaIndex (1,2,4),true,(45721/125000)⟩⟩, .regular ⟨.polynomial 36,[5, 259, 247],⟨areaIndex (1,2,8),true,(284099/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[263, 7, 244],⟨areaIndex (1,3,4),true,(343737/1000000)⟩⟩, .regular ⟨.polynomial 29,[254, 251, 15],⟨areaIndex (2,4,5),true,(375459/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(375459/1000000)⟩, ⟨areaIndex (1,3,4),true,(343737/1000000)⟩, ⟨areaIndex (1,2,8),true,(284099/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(45721/125000)⟩, ⟨areaIndex (0,3,7),true,(152193/500000)⟩, ⟨areaIndex (0,2,8),true,(152193/500000)⟩,
   ⟨areaIndex (0,7,8),true,(59193/500000)⟩, ⟨areaIndex (2,8,9),true,(135973/1000000)⟩, ⟨areaIndex (1,2,7),true,(98099/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(157737/1000000)⟩, ⟨areaIndex (3,4,7),false,(495349/1000000)⟩, ⟨areaIndex (2,3,7),true,(137923/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[254, 7, 241],⟨areaIndex (2,4,9),true,(321973/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 242, 241],⟨areaIndex (4,5,9),true,(38559/125000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 252, 4, 254, 15],⟨areaIndex (1,2,7),true,(98121/1000000)⟩⟩, .regular ⟨.polynomial 32,[288, 247, 280, 14, 15],⟨areaIndex (2,3,8),true,(62849/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 245, 267, 258, 25],⟨areaIndex (1,4,8),true,(157757/1000000)⟩⟩, .regular ⟨.polynomial 38,[291, 263, 34, 23, 238],⟨areaIndex (0,2,5),true,(50709/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 254, 282, 264, 26],⟨areaIndex (0,3,5),true,(3409/31250)⟩⟩, .regular ⟨.polynomial 8,[259, 272, 257, 274, 29, 273, 242],⟨areaIndex (5,7,8),true,(68619/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 260, 255, 26, 274, 8, 213],⟨areaIndex (1,4,7),true,(174893/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 275, 20],⟨areaIndex (1,2,3),true,(82261/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 1, 265],⟨areaIndex (1,2,4),true,(183007/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 273, 261],⟨areaIndex (1,2,8),true,(284121/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(284121/1000000)⟩, ⟨areaIndex (1,2,4),true,(183007/500000)⟩, ⟨areaIndex (1,2,3),true,(82261/250000)⟩,
   ⟨areaIndex (1,4,7),true,(174893/1000000)⟩, ⟨areaIndex (5,7,8),true,(68619/500000)⟩, ⟨areaIndex (0,3,5),true,(3409/31250)⟩,
   ⟨areaIndex (0,2,5),true,(50709/500000)⟩, ⟨areaIndex (1,4,8),true,(157757/1000000)⟩, ⟨areaIndex (2,3,8),true,(62849/500000)⟩,
   ⟨areaIndex (1,2,7),true,(98121/1000000)⟩, ⟨areaIndex (4,5,9),true,(38559/125000)⟩, ⟨areaIndex (2,4,9),true,(321973/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[8, 266, 258],⟨areaIndex (2,3,4),true,(155849/500000)⟩⟩, .regular ⟨.polynomial 19,[13],⟨areaIndex (2,4,9),false,(624541/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13],⟨areaIndex (2,4,5),false,(678027/1000000)⟩⟩, .regular ⟨.polynomial 35,[13],⟨areaIndex (2,5,9),false,(86441/125000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(82261/250000)⟩⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (2,3,4),false,(624541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[255, 29, 22, 301, 294, 18, 266],⟨areaIndex (4,5,7),true,(47383/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[256, 15, 296, 24, 295, 19, 267],⟨areaIndex (4,5,8),true,(122493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[255, 31, 286, 17, 306, 14, 13],⟨areaIndex (0,5,7),true,(48201/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[252, 262, 281, 16, 4, 6, 5],⟨areaIndex (2,5,8),false,(290427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 274, 277, 259, 302, 15],⟨areaIndex (0,3,7),false,(615473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 275, 278, 10, 281],⟨areaIndex (2,3,7),true,(17243/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(17243/125000)⟩, ⟨areaIndex (0,3,7),false,(615473/1000000)⟩, ⟨areaIndex (2,5,8),false,(290427/500000)⟩,
   ⟨areaIndex (0,5,7),true,(48201/500000)⟩, ⟨areaIndex (4,5,8),true,(122493/1000000)⟩, ⟨areaIndex (4,5,7),true,(47383/250000)⟩,
   ⟨areaIndex (2,3,4),false,(624541/1000000)⟩, ⟨areaIndex (1,2,5),true,(82261/250000)⟩, ⟨areaIndex (2,5,9),false,(86441/125000)⟩,
   ⟨areaIndex (2,4,5),false,(678027/1000000)⟩, ⟨areaIndex (2,4,9),false,(624541/1000000)⟩, ⟨areaIndex (2,3,4),true,(155849/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 276, 279, 6, 228],⟨areaIndex (3,4,7),false,(247593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 266, 32, 279, 14, 288],⟨areaIndex (1,4,8),true,(78923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 18, 276, 278, 9, 14],⟨areaIndex (1,2,7),true,(98173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 269, 271, 273, 284, 26, 276],⟨areaIndex (2,8,9),true,(136003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[235, 268, 271, 273, 32, 7, 301],⟨areaIndex (0,7,8),true,(11839/100000)⟩⟩, .regular ⟨.polynomial 24,[312, 0, 279],⟨areaIndex (0,2,8),true,(30439/100000)⟩⟩,
   .regular ⟨.polynomial 25,[307, 1, 274],⟨areaIndex (0,3,7),true,(30439/100000)⟩⟩, .regular ⟨.polynomial 26,[4, 22, 286],⟨areaIndex (1,2,4),true,(183033/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 294, 282],⟨areaIndex (1,2,8),true,(284173/1000000)⟩⟩, .regular ⟨.polynomial 27,[298, 7, 279],⟨areaIndex (1,3,4),true,(171923/500000)⟩⟩,
   .regular ⟨.polynomial 29,[289, 286, 15],⟨areaIndex (2,4,5),true,(93883/250000)⟩⟩, .regular ⟨.polynomial 30,[289, 7, 276],⟨areaIndex (2,4,9),true,(322003/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(322003/1000000)⟩, ⟨areaIndex (2,4,5),true,(93883/250000)⟩, ⟨areaIndex (1,3,4),true,(171923/500000)⟩,
   ⟨areaIndex (1,2,8),true,(284173/1000000)⟩, ⟨areaIndex (1,2,4),true,(183033/500000)⟩, ⟨areaIndex (0,3,7),true,(30439/100000)⟩,
   ⟨areaIndex (0,2,8),true,(30439/100000)⟩, ⟨areaIndex (0,7,8),true,(11839/100000)⟩, ⟨areaIndex (2,8,9),true,(136003/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(98173/1000000)⟩, ⟨areaIndex (1,4,8),true,(78923/500000)⟩, ⟨areaIndex (3,4,7),false,(247593/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[16, 277, 276],⟨areaIndex (4,5,9),true,(308493/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 287, 4, 289, 15],⟨areaIndex (1,2,7),true,(98181/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[323, 282, 315, 14, 15],⟨areaIndex (2,3,8),true,(125709/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 280, 302, 293, 25],⟨areaIndex (1,4,8),true,(157853/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[326, 298, 33, 23, 273],⟨areaIndex (0,2,5),true,(101459/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 289, 317, 299, 26],⟨areaIndex (0,3,5),true,(109107/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 294, 289, 25, 308, 7, 247],⟨areaIndex (1,4,7),true,(87489/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 309, 19],⟨areaIndex (1,2,3),true,(2633/8000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 1, 299],⟨areaIndex (1,2,4),true,(366159/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 307, 295],⟨areaIndex (1,2,8),true,(284181/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 300, 292],⟨areaIndex (2,3,4),true,(311709/1000000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,9),false,(156117/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(156117/250000)⟩, ⟨areaIndex (2,3,4),true,(311709/1000000)⟩, ⟨areaIndex (1,2,8),true,(284181/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(366159/1000000)⟩, ⟨areaIndex (1,2,3),true,(2633/8000)⟩, ⟨areaIndex (1,4,7),true,(87489/500000)⟩,
   ⟨areaIndex (0,3,5),true,(109107/1000000)⟩, ⟨areaIndex (0,2,5),true,(101459/1000000)⟩, ⟨areaIndex (1,4,8),true,(157853/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(125709/1000000)⟩, ⟨areaIndex (1,2,7),true,(98181/1000000)⟩, ⟨areaIndex (4,5,9),true,(308493/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(677997/1000000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (2,5,9),false,(691507/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(2633/8000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,3,4),false,(156117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[289, 28, 21, 335, 328, 17, 300],⟨areaIndex (4,5,7),true,(189559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[290, 14, 330, 23, 329, 18, 301],⟨areaIndex (4,5,8),true,(122501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[289, 30, 320, 16, 340, 13, 12],⟨areaIndex (0,5,7),true,(24103/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[286, 296, 315, 15, 4, 6, 5],⟨areaIndex (2,5,8),false,(72603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 3, 308, 311, 293, 336, 14],⟨areaIndex (0,3,7),false,(307729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 309, 312, 10, 315],⟨areaIndex (2,3,7),true,(137951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 310, 313, 6, 262],⟨areaIndex (3,4,7),false,(495127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 300, 31, 313, 14, 322],⟨areaIndex (1,4,8),true,(78943/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(78943/500000)⟩, ⟨areaIndex (3,4,7),false,(495127/1000000)⟩, ⟨areaIndex (2,3,7),true,(137951/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(307729/500000)⟩, ⟨areaIndex (2,5,8),false,(72603/125000)⟩, ⟨areaIndex (0,5,7),true,(24103/250000)⟩,
   ⟨areaIndex (4,5,8),true,(122501/1000000)⟩, ⟨areaIndex (4,5,7),true,(189559/1000000)⟩, ⟨areaIndex (2,3,4),false,(156117/250000)⟩,
   ⟨areaIndex (1,2,5),true,(2633/8000)⟩, ⟨areaIndex (2,5,9),false,(691507/1000000)⟩, ⟨areaIndex (2,4,5),false,(677997/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 52, 310, 312, 9, 14],⟨areaIndex (1,2,7),true,(491/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 303, 305, 307, 318, 25, 310],⟨areaIndex (2,8,9),true,(136013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[269, 302, 305, 307, 31, 7, 335],⟨areaIndex (0,7,8),true,(14799/125000)⟩⟩, .regular ⟨.polynomial 24,[346, 0, 313],⟨areaIndex (0,2,8),true,(38049/125000)⟩⟩,
   .regular ⟨.polynomial 25,[341, 1, 308],⟨areaIndex (0,3,7),true,(38049/125000)⟩⟩, .regular ⟨.polynomial 26,[4, 22, 320],⟨areaIndex (1,2,4),true,(183089/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 328, 316],⟨areaIndex (1,2,8),true,(1421/5000)⟩⟩, .regular ⟨.polynomial 27,[332, 7, 313],⟨areaIndex (1,3,4),true,(171943/500000)⟩⟩,
   .regular ⟨.polynomial 29,[323, 320, 15],⟨areaIndex (2,4,5),true,(375559/1000000)⟩⟩, .regular ⟨.polynomial 30,[323, 7, 310],⟨areaIndex (2,4,9),true,(322013/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 311, 310],⟨areaIndex (4,5,9),true,(308501/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 321, 4, 323, 15],⟨areaIndex (1,2,7),true,(98203/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(98203/1000000)⟩, ⟨areaIndex (4,5,9),true,(308501/1000000)⟩, ⟨areaIndex (2,4,9),true,(322013/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(375559/1000000)⟩, ⟨areaIndex (1,3,4),true,(171943/500000)⟩, ⟨areaIndex (1,2,8),true,(1421/5000)⟩,
   ⟨areaIndex (1,2,4),true,(183089/500000)⟩, ⟨areaIndex (0,3,7),true,(38049/125000)⟩, ⟨areaIndex (0,2,8),true,(38049/125000)⟩,
   ⟨areaIndex (0,7,8),true,(14799/125000)⟩, ⟨areaIndex (2,8,9),true,(136013/1000000)⟩, ⟨areaIndex (1,2,7),true,(491/5000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[357, 316, 349, 14, 15],⟨areaIndex (2,3,8),true,(125713/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 314, 336, 327, 25],⟨areaIndex (1,4,8),true,(2467/15625)⟩⟩,
   .regular ⟨.polynomial 38,[360, 332, 32, 23, 307],⟨areaIndex (0,2,5),true,(50737/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 323, 351, 333, 26],⟨areaIndex (0,3,5),true,(54557/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 328, 323, 25, 342, 7, 281],⟨areaIndex (1,4,7),true,(17501/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 343, 19],⟨areaIndex (1,2,3),true,(164577/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 1, 333],⟨areaIndex (1,2,4),true,(366213/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 341, 329],⟨areaIndex (1,2,8),true,(284203/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 334, 326],⟨areaIndex (2,3,4),true,(311713/1000000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,9),false,(624441/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(677987/1000000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (2,5,9),false,(691499/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(691499/1000000)⟩, ⟨areaIndex (2,4,5),false,(677987/1000000)⟩, ⟨areaIndex (2,4,9),false,(624441/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(311713/1000000)⟩, ⟨areaIndex (1,2,8),true,(284203/1000000)⟩, ⟨areaIndex (1,2,4),true,(366213/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(164577/500000)⟩, ⟨areaIndex (1,4,7),true,(17501/100000)⟩, ⟨areaIndex (0,3,5),true,(54557/500000)⟩,
   ⟨areaIndex (0,2,5),true,(50737/500000)⟩, ⟨areaIndex (1,4,8),true,(2467/15625)⟩, ⟨areaIndex (2,3,8),true,(125713/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(164577/500000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,3,4),false,(624441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[323, 28, 21, 369, 362, 17, 334],⟨areaIndex (4,5,7),true,(2962/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[324, 14, 364, 23, 363, 18, 335],⟨areaIndex (4,5,8),true,(15313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[319, 329, 348, 14, 3, 5, 4],⟨areaIndex (2,5,8),false,(580813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[6, 2, 341, 344, 326, 369, 13],⟨areaIndex (0,3,7),false,(615453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 3, 342, 345, 9, 348],⟨areaIndex (2,3,7),true,(68977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 4, 343, 346, 5, 295],⟨areaIndex (3,4,7),false,(247553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[10, 333, 30, 346, 13, 355],⟨areaIndex (1,4,8),true,(1579/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 85, 343, 345, 8, 13],⟨areaIndex (1,2,7),true,(9821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 336, 338, 340, 351, 24, 343],⟨areaIndex (2,8,9),true,(136017/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 18, 350],⟨areaIndex (1,2,4),true,(18311/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(18311/50000)⟩, ⟨areaIndex (2,8,9),true,(136017/1000000)⟩, ⟨areaIndex (1,2,7),true,(9821/100000)⟩,
   ⟨areaIndex (1,4,8),true,(1579/10000)⟩, ⟨areaIndex (3,4,7),false,(247553/500000)⟩, ⟨areaIndex (2,3,7),true,(68977/500000)⟩,
   ⟨areaIndex (0,3,7),false,(615453/1000000)⟩, ⟨areaIndex (2,5,8),false,(580813/1000000)⟩, ⟨areaIndex (4,5,8),true,(15313/125000)⟩,
   ⟨areaIndex (4,5,7),true,(2962/15625)⟩, ⟨areaIndex (2,3,4),false,(624441/1000000)⟩, ⟨areaIndex (1,2,5),true,(164577/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[2, 358, 346],⟨areaIndex (1,2,8),true,(28421/100000)⟩⟩, .regular ⟨.polynomial 27,[362, 4, 343],⟨areaIndex (1,3,4),true,(3439/10000)⟩⟩,
   .regular ⟨.polynomial 29,[353, 350, 11],⟨areaIndex (2,4,5),true,(23473/62500)⟩⟩, .regular ⟨.polynomial 30,[353, 4, 340],⟨areaIndex (2,4,9),true,(322017/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 341, 340],⟨areaIndex (4,5,9),true,(38563/125000)⟩⟩, .regular ⟨.polynomial 37,[16, 351, 4, 353, 12],⟨areaIndex (1,2,7),true,(24553/250000)⟩⟩,
   .regular ⟨.polynomial 32,[387, 346, 379, 11, 12],⟨areaIndex (2,3,8),true,(25143/200000)⟩⟩, .regular ⟨.polynomial 4,[7, 344, 366, 357, 21],⟨areaIndex (1,4,8),true,(157901/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 356, 351, 19, 370, 5, 309],⟨areaIndex (1,4,7),true,(175021/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 371, 14],⟨areaIndex (1,2,3),true,(164583/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 1, 361],⟨areaIndex (1,2,4),true,(366233/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 369, 357],⟨areaIndex (1,2,8),true,(71053/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(71053/250000)⟩, ⟨areaIndex (1,2,4),true,(366233/1000000)⟩, ⟨areaIndex (1,2,3),true,(164583/500000)⟩,
   ⟨areaIndex (1,4,7),true,(175021/1000000)⟩, ⟨areaIndex (1,4,8),true,(157901/1000000)⟩, ⟨areaIndex (2,3,8),true,(25143/200000)⟩,
   ⟨areaIndex (1,2,7),true,(24553/250000)⟩, ⟨areaIndex (4,5,9),true,(38563/125000)⟩, ⟨areaIndex (2,4,9),true,(322017/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(23473/62500)⟩, ⟨areaIndex (1,3,4),true,(3439/10000)⟩, ⟨areaIndex (1,2,8),true,(28421/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 15,[5, 362, 354],⟨areaIndex (2,3,4),true,(62343/200000)⟩⟩, .regular ⟨.polynomial 19,[9],⟨areaIndex (2,4,5),false,(677983/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (2,5,9),false,(86437/125000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(164583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[343, 353, 372, 8, 0, 2, 1],⟨areaIndex (2,5,8),false,(580809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[0, 105, 363, 365, 1, 5],⟨areaIndex (1,2,7),true,(49107/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49107/500000)⟩, ⟨areaIndex (2,5,8),false,(580809/1000000)⟩, ⟨areaIndex (1,2,5),true,(164583/500000)⟩,
   ⟨areaIndex (2,5,9),false,(86437/125000)⟩, ⟨areaIndex (2,4,5),false,(677983/1000000)⟩, ⟨areaIndex (2,3,4),true,(62343/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(164583/500000)⟩,
   ⟨areaIndex (1,2,4),true,(366233/1000000)⟩, ⟨areaIndex (1,2,4),false,(1933/2500)⟩, ⟨areaIndex (1,2,7),true,(49107/500000)⟩,
   ⟨areaIndex (1,2,8),true,(71053/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(62343/200000)⟩, ⟨areaIndex (2,4,5),false,(677983/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmpmStage0
