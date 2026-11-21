module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(17069/25000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(186569/250000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,9),false,(41815510319/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,3,8),false,(162232369/200000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (41815510319/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (162232369/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (53040259221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 2 4 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 4 0 1 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 0 3 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 1 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 8 0 2 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,7,9)

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,7,9)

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

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation19 : Relation := .fan (0,2,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,2,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,7,8,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 8 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 7 1 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 8 0 2 3 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 9 0 2 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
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
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 3 0 5 7 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 7 0 3 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 8 0 3 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 5 1 2 4 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 8 0 1 3 4

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (3,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (4,5,9) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 8 0 1 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 7 2 3 5 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 8 2 4 5 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 3 0 7 8 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,3,5,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation70 : Relation := .fan (2,3,5) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 3 8 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 4 8 0 2 5 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 5 8 2 3 4 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 3 5 0 2 4 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 3 7 0 1 4 5

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 5 8 0 3 4 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def terms87 : SignedPoly := [((1),[(1,4,5),(4,5,7)]), ((-1023/1000),[(1,4,5)]), ((-1023/1000),[(1,5,7)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation88 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 7 2 3 4 5

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 1 3 0 2 4 5

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 2 7 0 3 4 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 3 4 2 5 7 9

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 3 7 0 2 4 5

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 4 5 0 2 3 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   clause87_holds S hs,
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[33, 23, 30, 25, 3],⟨areaIndex (3,5,9),true,(95673/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 26, 52, 35, 3],⟨areaIndex (0,3,4),true,(12133/62500)⟩⟩,
   .regular ⟨.polynomial 2,[43, 19, 40, 23, 2],⟨areaIndex (1,5,8),true,(112459/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 20, 32, 24, 3],⟨areaIndex (2,5,8),true,(7349/62500)⟩⟩,
   .regular ⟨.polynomial 4,[33, 44, 22, 51, 32, 45, 9],⟨areaIndex (2,5,7),true,(29417/250000)⟩⟩, .regular ⟨.polynomial 5,[40, 61, 53, 51, 62, 33, 6],⟨areaIndex (0,1,7),true,(6137/62500)⟩⟩,
   .regular ⟨.polynomial 6,[26, 62, 54, 40, 58, 34, 7],⟨areaIndex (0,3,7),true,(6137/62500)⟩⟩, .regular ⟨.polynomial 7,[48, 35, 29, 53, 47, 36, 10],⟨areaIndex (1,5,7),true,(5723/50000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 29, 59, 39, 63, 32, 10],⟨areaIndex (0,3,8),true,(26677/200000)⟩⟩, .regular ⟨.polynomial 9,[3, 2, 49],⟨areaIndex (0,1,3),true,(36173/125000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 58, 45],⟨areaIndex (0,1,9),true,(8881/31250)⟩⟩, .regular ⟨.polynomial 11,[65, 4, 43],⟨areaIndex (0,2,3),true,(8881/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(8881/31250)⟩, ⟨areaIndex (0,1,9),true,(8881/31250)⟩, ⟨areaIndex (0,1,3),true,(36173/125000)⟩,
   ⟨areaIndex (0,3,8),true,(26677/200000)⟩, ⟨areaIndex (1,5,7),true,(5723/50000)⟩, ⟨areaIndex (0,3,7),true,(6137/62500)⟩,
   ⟨areaIndex (0,1,7),true,(6137/62500)⟩, ⟨areaIndex (2,5,7),true,(29417/250000)⟩, ⟨areaIndex (2,5,8),true,(7349/62500)⟩,
   ⟨areaIndex (1,5,8),true,(112459/1000000)⟩, ⟨areaIndex (0,3,4),true,(12133/62500)⟩, ⟨areaIndex (3,5,9),true,(95673/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 9, 29],⟨areaIndex (1,4,5),true,(298459/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 39, 25],⟨areaIndex (2,5,9),true,(75917/250000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (0,1,3),false,(50367/62500)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (0,3,4),false,(88827/125000)⟩⟩,
   .regular ⟨.polynomial 15,[43],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 16,[33],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(174083/250000)⟩⟩, .regular ⟨.polynomial 17,[70],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[45],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 61, 14, 15, 74, 63, 51],⟨areaIndex (2,7,9),true,(3577/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[31, 0, 70, 76, 20, 56, 45],⟨areaIndex (3,4,7),true,(33651/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[32, 1, 71, 77, 14, 54, 42],⟨areaIndex (3,7,8),true,(24917/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24917/200000)⟩, ⟨areaIndex (3,4,7),true,(33651/250000)⟩, ⟨areaIndex (2,7,9),true,(3577/31250)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(174083/250000)⟩,
   ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(88827/125000)⟩,
   ⟨areaIndex (0,1,3),false,(50367/62500)⟩, ⟨areaIndex (2,5,9),true,(75917/250000)⟩, ⟨areaIndex (1,4,5),true,(298459/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[33, 2, 72, 78, 75, 53, 40],⟨areaIndex (4,5,7),true,(284091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[34, 3, 73, 79, 74, 21, 36],⟨areaIndex (5,7,8),true,(48147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[33, 43, 75, 76, 20, 63, 18],⟨areaIndex (1,7,8),true,(48097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[34, 44, 76, 77, 81, 55, 22],⟨areaIndex (2,7,8),true,(23989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[35, 45, 77, 78, 81, 55, 14],⟨areaIndex (2,8,9),true,(70489/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[33, 5, 2, 69, 71, 59, 0],⟨areaIndex (2,7,9),true,(114663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[33, 7, 58, 62, 75, 71, 17],⟨areaIndex (1,5,7),true,(166641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[32, 45, 1, 59, 91, 90, 20],⟨areaIndex (0,1,7),true,(31523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[33, 46, 2, 60, 88, 85],⟨areaIndex (0,2,7),true,(24023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[34, 47, 3, 61, 16, 14],⟨areaIndex (4,5,7),false,(118801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[16, 46, 4, 29, 68, 59, 57],⟨areaIndex (3,4,7),true,(146571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[35, 52, 56, 59, 25, 94, 93],⟨areaIndex (0,1,8),true,(1631/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(1631/12500)⟩, ⟨areaIndex (3,4,7),true,(146571/1000000)⟩, ⟨areaIndex (4,5,7),false,(118801/200000)⟩,
   ⟨areaIndex (0,2,7),true,(24023/250000)⟩, ⟨areaIndex (0,1,7),true,(31523/250000)⟩, ⟨areaIndex (1,5,7),true,(166641/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(114663/1000000)⟩, ⟨areaIndex (2,8,9),true,(70489/250000)⟩, ⟨areaIndex (2,7,8),true,(23989/250000)⟩,
   ⟨areaIndex (1,7,8),true,(48097/500000)⟩, ⟨areaIndex (5,7,8),true,(48147/500000)⟩, ⟨areaIndex (4,5,7),true,(284091/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[36, 53, 57, 60, 24, 92, 16],⟨areaIndex (0,2,8),true,(288689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[37, 54, 58, 61, 78, 24],⟨areaIndex (1,5,8),true,(115571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[38, 55, 59, 62, 41, 17],⟨areaIndex (2,3,8),false,(598821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 13, 54, 56, 62, 38, 59],⟨areaIndex (3,8,9),true,(46709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[21, 51, 53, 57, 41, 22],⟨areaIndex (2,8,9),false,(617767/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 34, 73],⟨areaIndex (0,2,3),true,(71821/250000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 90, 12],⟨areaIndex (0,2,9),true,(60751/200000)⟩⟩, .regular ⟨.polynomial 21,[79, 5, 60],⟨areaIndex (1,4,5),true,(301571/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 72, 9],⟨areaIndex (2,3,4),true,(332571/1000000)⟩⟩, .regular ⟨.polynomial 23,[77, 17, 21],⟨areaIndex (2,3,8),true,(313541/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 16, 3, 18, 5],⟨areaIndex (0,2,7),true,(25191/250000)⟩⟩, .regular ⟨.polynomial 1,[103, 72, 98, 2, 30],⟨areaIndex (0,3,4),true,(129047/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(129047/500000)⟩, ⟨areaIndex (0,2,7),true,(25191/250000)⟩, ⟨areaIndex (2,3,8),true,(313541/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(332571/1000000)⟩, ⟨areaIndex (1,4,5),true,(301571/1000000)⟩, ⟨areaIndex (0,2,9),true,(60751/200000)⟩,
   ⟨areaIndex (0,2,3),true,(71821/250000)⟩, ⟨areaIndex (2,8,9),false,(617767/1000000)⟩, ⟨areaIndex (3,8,9),true,(46709/500000)⟩,
   ⟨areaIndex (2,3,8),false,(598821/1000000)⟩, ⟨areaIndex (1,5,8),true,(115571/1000000)⟩, ⟨areaIndex (0,2,8),true,(288689/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[28, 73, 99, 81, 31],⟨areaIndex (0,3,5),true,(269859/1000000)⟩⟩, .regular ⟨.polynomial 2,[90, 66, 5, 70, 49],⟨areaIndex (1,5,8),true,(29017/250000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 99, 75, 13, 83, 100, 33],⟨areaIndex (0,3,8),true,(104287/500000)⟩⟩, .regular ⟨.polynomial 4,[80, 91, 26, 98, 79, 92, 56],⟨areaIndex (2,5,7),true,(7391/62500)⟩⟩,
   .regular ⟨.polynomial 6,[72, 108, 100, 7, 104, 80, 53],⟨areaIndex (0,3,7),true,(105639/1000000)⟩⟩, .regular ⟨.polynomial 27,[100, 28, 94, 81, 98, 18, 32],⟨areaIndex (1,4,7),true,(55141/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 71, 87, 104, 34, 78, 62],⟨areaIndex (2,4,8),true,(26011/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 72, 10, 104, 111, 76, 39],⟨areaIndex (2,5,8),true,(62443/500000)⟩⟩,
   .regular ⟨.polynomial 30,[89, 104, 7, 26, 36, 76, 66],⟨areaIndex (5,7,9),true,(27199/250000)⟩⟩, .regular ⟨.polynomial 31,[12, 0, 82, 27, 86, 77, 36],⟨areaIndex (4,7,9),true,(67721/500000)⟩⟩,
   .regular ⟨.polynomial 9,[26, 5, 98],⟨areaIndex (0,1,3),true,(324731/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 6, 91],⟨areaIndex (0,2,3),true,(299403/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(299403/1000000)⟩, ⟨areaIndex (0,1,3),true,(324731/1000000)⟩, ⟨areaIndex (4,7,9),true,(67721/500000)⟩,
   ⟨areaIndex (5,7,9),true,(27199/250000)⟩, ⟨areaIndex (2,5,8),true,(62443/500000)⟩, ⟨areaIndex (2,4,8),true,(26011/250000)⟩,
   ⟨areaIndex (1,4,7),true,(55141/500000)⟩, ⟨areaIndex (0,3,7),true,(105639/1000000)⟩, ⟨areaIndex (2,5,7),true,(7391/62500)⟩,
   ⟨areaIndex (0,3,8),true,(104287/500000)⟩, ⟨areaIndex (1,5,8),true,(29017/250000)⟩, ⟨areaIndex (0,3,5),true,(269859/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[13, 108, 30],⟨areaIndex (0,2,9),true,(308427/1000000)⟩⟩, .regular ⟨.polynomial 33,[101, 7, 26],⟨areaIndex (1,3,4),true,(349853/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[98, 12, 79],⟨areaIndex (1,4,5),true,(75517/250000)⟩⟩, .regular ⟨.polynomial 34,[32, 98, 6],⟨areaIndex (1,5,9),true,(368437/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 8, 81],⟨areaIndex (2,4,5),true,(32193/100000)⟩⟩, .regular ⟨.polynomial 36,[93, 35, 7],⟨areaIndex (2,4,9),true,(68621/200000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 36, 9],⟨areaIndex (2,5,9),true,(68343/200000)⟩⟩, .regular ⟨.polynomial 14,[19],⟨areaIndex (0,1,3),false,(370953/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9],⟨areaIndex (0,3,4),false,(675269/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(131379/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (4,5,9),false,(131657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[3, 111, 18, 39, 10, 113, 101],⟨areaIndex (2,7,9),true,(30001/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30001/250000)⟩, ⟨areaIndex (4,5,9),false,(131657/200000)⟩, ⟨areaIndex (2,4,5),false,(131379/200000)⟩,
   ⟨areaIndex (0,3,4),false,(675269/1000000)⟩, ⟨areaIndex (0,1,3),false,(370953/500000)⟩, ⟨areaIndex (2,5,9),true,(68343/200000)⟩,
   ⟨areaIndex (2,4,9),true,(68621/200000)⟩, ⟨areaIndex (2,4,5),true,(32193/100000)⟩, ⟨areaIndex (1,5,9),true,(368437/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(75517/250000)⟩, ⟨areaIndex (1,3,4),true,(349853/1000000)⟩, ⟨areaIndex (0,2,9),true,(308427/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[81, 0, 120, 25, 24, 27, 95],⟨areaIndex (3,4,7),true,(153651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[82, 1, 121, 26, 24, 106, 72],⟨areaIndex (3,5,7),true,(42259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[83, 2, 122, 27, 23, 28, 34],⟨areaIndex (3,7,8),true,(35707/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[84, 3, 123, 28, 125, 20, 88],⟨areaIndex (4,7,8),true,(94479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[85, 4, 124, 29, 125, 20, 87],⟨areaIndex (5,7,8),true,(12159/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[84, 94, 126, 127, 18, 15, 118],⟨areaIndex (1,3,8),true,(339679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[85, 95, 127, 128, 31, 106, 26],⟨areaIndex (2,7,8),true,(96957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[86, 96, 128, 129, 127, 21, 22],⟨areaIndex (7,8,9),true,(4999/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[85, 7, 26, 120, 122, 110, 14],⟨areaIndex (2,7,9),true,(121843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[84, 8, 109, 113, 61, 32, 132],⟨areaIndex (0,5,7),true,(8537/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[85, 9, 110, 114, 125, 4, 118],⟨areaIndex (1,7,8),true,(63421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[44, 8, 4, 115, 143, 24, 47],⟨areaIndex (0,1,7),true,(136341/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(136341/1000000)⟩, ⟨areaIndex (1,7,8),true,(63421/500000)⟩, ⟨areaIndex (0,5,7),true,(8537/31250)⟩,
   ⟨areaIndex (2,7,9),true,(121843/1000000)⟩, ⟨areaIndex (7,8,9),true,(4999/50000)⟩, ⟨areaIndex (2,7,8),true,(96957/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(339679/1000000)⟩, ⟨areaIndex (5,7,8),true,(12159/125000)⟩, ⟨areaIndex (4,7,8),true,(94479/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(35707/250000)⟩, ⟨areaIndex (3,5,7),true,(42259/250000)⟩, ⟨areaIndex (3,4,7),true,(153651/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 101, 28, 29, 85, 66],⟨areaIndex (2,8,9),false,(76131/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[86, 27, 4, 113, 130, 22, 21],⟨areaIndex (1,5,7),true,(2117/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[87, 28, 5, 114, 16, 15],⟨areaIndex (4,5,7),false,(538121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[69, 30, 6, 35, 42, 112, 110],⟨areaIndex (3,4,7),true,(80291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[3, 8, 7, 9, 51, 27],⟨areaIndex (0,2,7),true,(106853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[89, 106, 110, 113, 29, 145, 69],⟨areaIndex (0,2,8),true,(291121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 13, 14, 107, 141, 8],⟨areaIndex (0,5,8),true,(19529/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 14, 15, 108, 114, 90, 111],⟨areaIndex (3,8,9),true,(93469/1000000)⟩⟩,
   .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [33, 97] ⟨areaIndex (0,1,4),true,(3663/20000)⟩, .regular ⟨.polynomial 38,[9, 40, 133],⟨areaIndex (0,1,3),true,(16749/50000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 142, 129],⟨areaIndex (0,1,9),true,(322341/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 42, 127],⟨areaIndex (0,2,3),true,(76373/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(76373/250000)⟩, ⟨areaIndex (0,1,9),true,(322341/1000000)⟩, ⟨areaIndex (0,1,3),true,(16749/50000)⟩,
   ⟨areaIndex (0,1,4),true,(3663/20000)⟩, ⟨areaIndex (3,8,9),true,(93469/1000000)⟩, ⟨areaIndex (0,5,8),true,(19529/200000)⟩,
   ⟨areaIndex (0,2,8),true,(291121/1000000)⟩, ⟨areaIndex (0,2,7),true,(106853/1000000)⟩, ⟨areaIndex (3,4,7),true,(80291/500000)⟩,
   ⟨areaIndex (4,5,7),false,(538121/1000000)⟩, ⟨areaIndex (1,5,7),true,(2117/12500)⟩, ⟨areaIndex (2,8,9),false,(76131/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[7, 144, 15],⟨areaIndex (0,2,9),true,(10053/31250)⟩⟩, .regular ⟨.polynomial 40,[147, 6, 114],⟨areaIndex (0,4,5),true,(56729/200000)⟩⟩,
   .regular ⟨.polynomial 41,[138, 44, 10],⟨areaIndex (1,3,4),true,(45483/125000)⟩⟩, .regular ⟨.polynomial 42,[139, 13, 25],⟨areaIndex (1,3,5),true,(107849/250000)⟩⟩,
   .regular ⟨.polynomial 43,[140, 17, 25],⟨areaIndex (1,3,8),true,(36267/100000)⟩⟩, .regular ⟨.polynomial 22,[133, 129, 13],⟨areaIndex (2,3,4),true,(173291/500000)⟩⟩,
   .regular ⟨.polynomial 23,[134, 23, 27],⟨areaIndex (2,3,8),true,(66557/200000)⟩⟩, .regular ⟨.polynomial 44,[131, 22, 45],⟨areaIndex (2,4,9),true,(70057/200000)⟩⟩,
   .regular ⟨.polynomial 45,[52, 23, 47],⟨areaIndex (2,5,9),true,(69779/200000)⟩⟩, .regular ⟨.polynomial 24,[15, 24, 8, 26, 20],⟨areaIndex (0,2,7),true,(27363/250000)⟩⟩,
   .regular ⟨.polynomial 1,[162, 131, 8, 4, 36],⟨areaIndex (0,3,4),true,(145841/500000)⟩⟩, .regular ⟨.polynomial 46,[5, 124, 52, 132, 37],⟨areaIndex (3,4,8),true,(93257/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(93257/1000000)⟩, ⟨areaIndex (0,3,4),true,(145841/500000)⟩, ⟨areaIndex (0,2,7),true,(27363/250000)⟩,
   ⟨areaIndex (2,5,9),true,(69779/200000)⟩, ⟨areaIndex (2,4,9),true,(70057/200000)⟩, ⟨areaIndex (2,3,8),true,(66557/200000)⟩,
   ⟨areaIndex (2,3,4),true,(173291/500000)⟩, ⟨areaIndex (1,3,8),true,(36267/100000)⟩, ⟨areaIndex (1,3,5),true,(107849/250000)⟩,
   ⟨areaIndex (1,3,4),true,(45483/125000)⟩, ⟨areaIndex (0,4,5),true,(56729/200000)⟩, ⟨areaIndex (0,2,9),true,(10053/31250)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 47,[53, 124, 4, 125, 38],⟨areaIndex (4,8,9),true,(93781/1000000)⟩⟩, .regular ⟨.polynomial 25,[89, 134, 11, 142, 39],⟨areaIndex (0,3,5),true,(18697/62500)⟩⟩,
   .regular ⟨.polynomial 48,[90, 126, 12, 5, 40],⟨areaIndex (0,5,9),true,(5383/20000)⟩⟩, .regular ⟨.polynomial 49,[13, 34, 29, 128, 24],⟨areaIndex (0,5,8),true,(24621/250000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 0, 137, 22, 145, 162, 42],⟨areaIndex (0,3,8),true,(234839/1000000)⟩⟩, .regular ⟨.polynomial 50,[31, 152, 161, 13, 2, 153, 45],⟨areaIndex (5,7,9),true,(122059/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[139, 8, 16, 146, 4, 142, 45],⟨areaIndex (2,5,7),true,(62743/500000)⟩⟩, .regular ⟨.polynomial 52,[135, 25, 163, 12, 167, 36, 30],⟨areaIndex (0,3,7),true,(110073/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[162, 42, 144, 16, 160, 141, 95],⟨areaIndex (1,4,7),true,(22687/200000)⟩⟩, .regular ⟨.polynomial 28,[21, 134, 150, 167, 97, 9, 125],⟨areaIndex (2,4,8),true,(2121/20000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 135, 19, 6, 25, 139, 49],⟨areaIndex (1,5,8),true,(4977/40000)⟩⟩, .regular ⟨.polynomial 29,[23, 136, 17, 7, 175, 140, 50],⟨areaIndex (2,5,8),true,(5547/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5547/40000)⟩, ⟨areaIndex (1,5,8),true,(4977/40000)⟩, ⟨areaIndex (2,4,8),true,(2121/20000)⟩,
   ⟨areaIndex (1,4,7),true,(22687/200000)⟩, ⟨areaIndex (0,3,7),true,(110073/1000000)⟩, ⟨areaIndex (2,5,7),true,(62743/500000)⟩,
   ⟨areaIndex (5,7,9),true,(122059/1000000)⟩, ⟨areaIndex (0,3,8),true,(234839/1000000)⟩, ⟨areaIndex (0,5,8),true,(24621/250000)⟩,
   ⟨areaIndex (0,5,9),true,(5383/20000)⟩, ⟨areaIndex (0,3,5),true,(18697/62500)⟩, ⟨areaIndex (4,8,9),true,(93781/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[18, 6, 145, 39, 55, 140, 99],⟨areaIndex (4,7,9),true,(73673/500000)⟩⟩, .regular ⟨.polynomial 9,[37, 5, 161],⟨areaIndex (0,1,3),true,(169707/500000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 170, 41],⟨areaIndex (0,2,9),true,(64859/200000)⟩⟩, .regular ⟨.polynomial 55,[173, 11, 140],⟨areaIndex (0,4,5),true,(71121/250000)⟩⟩,
   .regular ⟨.polynomial 12,[160, 5, 141],⟨areaIndex (1,4,5),true,(12417/40000)⟩⟩, .regular ⟨.polynomial 34,[39, 160, 11],⟨areaIndex (1,5,9),true,(384419/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 6, 143],⟨areaIndex (2,4,5),true,(13509/40000)⟩⟩, .regular ⟨.polynomial 36,[155, 46, 6],⟨areaIndex (2,4,9),true,(362189/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 47, 14],⟨areaIndex (2,5,9),true,(92347/250000)⟩⟩, .regular ⟨.polynomial 56,[21, 150, 146],⟨areaIndex (3,4,5),true,(279257/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[147, 21, 141],⟨areaIndex (4,5,9),true,(279781/1000000)⟩⟩, .regular ⟨.polynomial 14,[24],⟨areaIndex (0,1,3),false,(354159/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(354159/500000)⟩, ⟨areaIndex (4,5,9),true,(279781/1000000)⟩, ⟨areaIndex (3,4,5),true,(279257/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(92347/250000)⟩, ⟨areaIndex (2,4,9),true,(362189/1000000)⟩, ⟨areaIndex (2,4,5),true,(13509/40000)⟩,
   ⟨areaIndex (1,5,9),true,(384419/1000000)⟩, ⟨areaIndex (1,4,5),true,(12417/40000)⟩, ⟨areaIndex (0,4,5),true,(71121/250000)⟩,
   ⟨areaIndex (0,2,9),true,(64859/200000)⟩, ⟨areaIndex (0,1,3),true,(169707/500000)⟩, ⟨areaIndex (4,7,9),true,(73673/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[10],⟨areaIndex (0,3,4),false,(330293/500000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,9),false,(26491/40000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,5),false,(637811/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,5,9),false,(720219/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7],⟨areaIndex (4,5,9),false,(157653/250000)⟩⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (0,2,5),true,(71121/250000)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,3,5),false,(720743/1000000)⟩⟩, .regular ⟨.polynomial 58,[12],⟨areaIndex (2,3,4),false,(26491/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 180, 24, 56, 17, 182, 170],⟨areaIndex (2,7,9),true,(15421/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[150, 0, 189, 35, 34, 39, 164],⟨areaIndex (3,4,7),true,(162299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[151, 1, 190, 36, 32, 175, 141],⟨areaIndex (3,5,7),true,(10943/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[152, 2, 191, 37, 30, 40, 51],⟨areaIndex (3,7,8),true,(150669/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(150669/1000000)⟩, ⟨areaIndex (3,5,7),true,(10943/62500)⟩, ⟨areaIndex (3,4,7),true,(162299/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(15421/125000)⟩, ⟨areaIndex (2,3,4),false,(26491/40000)⟩, ⟨areaIndex (2,3,5),false,(720743/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(71121/250000)⟩, ⟨areaIndex (4,5,9),false,(157653/250000)⟩, ⟨areaIndex (2,5,9),false,(720219/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(637811/1000000)⟩, ⟨areaIndex (2,4,9),false,(26491/40000)⟩, ⟨areaIndex (0,3,4),false,(330293/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[153, 3, 192, 38, 194, 26, 35],⟨areaIndex (4,7,8),true,(94871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[154, 4, 193, 39, 33, 25, 156],⟨areaIndex (5,7,8),true,(20019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[153, 163, 34, 196, 40, 174, 31],⟨areaIndex (2,7,8),true,(19773/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[154, 164, 35, 197, 195, 26, 33],⟨areaIndex (7,8,9),true,(5169/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[153, 6, 31, 188, 190, 178, 20],⟨areaIndex (2,7,9),true,(31011/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 7, 177, 181, 11, 39, 25],⟨areaIndex (0,5,7),true,(286543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 8, 178, 182, 193, 49, 186],⟨areaIndex (1,7,8),true,(32717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 168, 31, 33, 17, 15],⟨areaIndex (2,8,9),false,(120521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 169, 32, 34, 50, 22],⟨areaIndex (3,4,8),true,(12121/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[18, 170, 33, 35, 25, 22],⟨areaIndex (4,8,9),true,(9933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[20, 33, 5, 182, 214, 61, 59],⟨areaIndex (0,1,7),true,(14209/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[21, 34, 6, 183, 200, 30, 29],⟨areaIndex (1,5,7),true,(87323/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(87323/500000)⟩, ⟨areaIndex (0,1,7),true,(14209/100000)⟩, ⟨areaIndex (4,8,9),true,(9933/100000)⟩,
   ⟨areaIndex (3,4,8),true,(12121/125000)⟩, ⟨areaIndex (2,8,9),false,(120521/200000)⟩, ⟨areaIndex (1,7,8),true,(32717/250000)⟩,
   ⟨areaIndex (0,5,7),true,(286543/1000000)⟩, ⟨areaIndex (2,7,9),true,(31011/250000)⟩, ⟨areaIndex (7,8,9),true,(5169/50000)⟩,
   ⟨areaIndex (2,7,8),true,(19773/200000)⟩, ⟨areaIndex (5,7,8),true,(20019/200000)⟩, ⟨areaIndex (4,7,8),true,(94871/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[22, 35, 7, 184, 21, 19],⟨areaIndex (4,5,7),false,(517339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[21, 43, 8, 42, 55, 27, 180],⟨areaIndex (3,4,7),true,(84027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[6, 10, 9, 11, 68, 35],⟨areaIndex (0,2,7),true,(11313/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 13, 14, 176, 35, 9],⟨areaIndex (0,5,8),true,(13319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 14, 15, 177, 183, 159, 180],⟨areaIndex (3,8,9),true,(9349/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 172, 7, 178, 217, 23, 38],⟨areaIndex (0,2,8),true,(297717/1000000)⟩⟩,
   .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [40, 167] ⟨areaIndex (0,1,4),true,(23929/125000)⟩, .regular ⟨.polynomial 38,[8, 47, 203],⟨areaIndex (0,1,3),true,(345163/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 212, 199],⟨areaIndex (0,1,9),true,(32809/100000)⟩⟩, .regular ⟨.polynomial 19,[6, 49, 197],⟨areaIndex (0,2,3),true,(316203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 214, 17],⟨areaIndex (0,2,9),true,(165087/500000)⟩⟩, .regular ⟨.polynomial 40,[217, 7, 184],⟨areaIndex (0,4,5),true,(36569/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(36569/125000)⟩, ⟨areaIndex (0,2,9),true,(165087/500000)⟩, ⟨areaIndex (0,2,3),true,(316203/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(32809/100000)⟩, ⟨areaIndex (0,1,3),true,(345163/1000000)⟩, ⟨areaIndex (0,1,4),true,(23929/125000)⟩,
   ⟨areaIndex (0,2,8),true,(297717/1000000)⟩, ⟨areaIndex (3,8,9),true,(9349/100000)⟩, ⟨areaIndex (0,5,8),true,(13319/125000)⟩,
   ⟨areaIndex (0,2,7),true,(11313/100000)⟩, ⟨areaIndex (3,4,7),true,(84027/500000)⟩, ⟨areaIndex (4,5,7),false,(517339/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 41,[208, 51, 10],⟨areaIndex (1,3,4),true,(374489/1000000)⟩⟩, .regular ⟨.polynomial 42,[209, 13, 26],⟨areaIndex (1,3,5),true,(221367/500000)⟩⟩,
   .regular ⟨.polynomial 43,[210, 19, 26],⟨areaIndex (1,3,8),true,(374537/1000000)⟩⟩, .regular ⟨.polynomial 22,[203, 199, 13],⟨areaIndex (2,3,4),true,(177027/500000)⟩⟩,
   .regular ⟨.polynomial 23,[204, 25, 28],⟨areaIndex (2,3,8),true,(171267/500000)⟩⟩, .regular ⟨.polynomial 44,[201, 24, 52],⟨areaIndex (2,4,9),true,(36439/100000)⟩⟩,
   .regular ⟨.polynomial 45,[59, 25, 60],⟨areaIndex (2,5,9),true,(371589/1000000)⟩⟩, .regular ⟨.polynomial 59,[22, 196, 192],⟨areaIndex (3,4,5),true,(35371/125000)⟩⟩,
   .regular ⟨.polynomial 60,[193, 22, 187],⟨areaIndex (4,5,9),true,(28533/100000)⟩⟩, .regular ⟨.polynomial 61,[237, 3, 233, 219, 186],⟨areaIndex (1,2,4),true,(46821/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 29, 11, 31, 26],⟨areaIndex (0,2,7),true,(115453/1000000)⟩⟩, .regular ⟨.polynomial 0,[212, 202, 209, 3, 39],⟨areaIndex (3,5,9),true,(49243/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(49243/500000)⟩, ⟨areaIndex (0,2,7),true,(115453/1000000)⟩, ⟨areaIndex (1,2,4),true,(46821/500000)⟩,
   ⟨areaIndex (4,5,9),true,(28533/100000)⟩, ⟨areaIndex (3,4,5),true,(35371/125000)⟩, ⟨areaIndex (2,5,9),true,(371589/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(36439/100000)⟩, ⟨areaIndex (2,3,8),true,(171267/500000)⟩, ⟨areaIndex (2,3,4),true,(177027/500000)⟩,
   ⟨areaIndex (1,3,8),true,(374537/1000000)⟩, ⟨areaIndex (1,3,5),true,(221367/500000)⟩, ⟨areaIndex (1,3,4),true,(374489/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[236, 4, 12, 8, 45],⟨areaIndex (0,3,4),true,(310757/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 198, 63, 5, 46],⟨areaIndex (3,4,8),true,(49337/500000)⟩⟩,
   .regular ⟨.polynomial 47,[64, 5, 8, 199, 47],⟨areaIndex (4,8,9),true,(50287/500000)⟩⟩, .regular ⟨.polynomial 25,[45, 7, 15, 216, 48],⟨areaIndex (0,3,5),true,(159057/500000)⟩⟩,
   .regular ⟨.polynomial 48,[46, 7, 16, 9, 49],⟨areaIndex (0,5,9),true,(297707/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 39, 35, 202, 28],⟨areaIndex (0,5,8),true,(108113/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 0, 10, 24, 219, 236, 51],⟨areaIndex (0,3,8),true,(126551/500000)⟩⟩, .regular ⟨.polynomial 50,[37, 226, 235, 17, 2, 227, 55],⟨areaIndex (5,7,9),true,(134839/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 9, 20, 220, 4, 216, 55],⟨areaIndex (2,5,7),true,(135427/1000000)⟩⟩, .regular ⟨.polynomial 52,[209, 27, 237, 16, 241, 42, 37],⟨areaIndex (0,3,7),true,(114067/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 47, 218, 20, 234, 14, 51],⟨areaIndex (1,4,7),true,(29097/250000)⟩⟩, .regular ⟨.polynomial 62,[27, 208, 21, 241, 249, 9, 199],⟨areaIndex (1,4,8),true,(93679/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(93679/1000000)⟩, ⟨areaIndex (1,4,7),true,(29097/250000)⟩, ⟨areaIndex (0,3,7),true,(114067/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(135427/1000000)⟩, ⟨areaIndex (5,7,9),true,(134839/1000000)⟩, ⟨areaIndex (0,3,8),true,(126551/500000)⟩,
   ⟨areaIndex (0,5,8),true,(108113/1000000)⟩, ⟨areaIndex (0,5,9),true,(297707/1000000)⟩, ⟨areaIndex (0,3,5),true,(159057/500000)⟩,
   ⟨areaIndex (4,8,9),true,(50287/500000)⟩, ⟨areaIndex (3,4,8),true,(49337/500000)⟩, ⟨areaIndex (0,3,4),true,(310757/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[26, 209, 225, 242, 54, 10, 200],⟨areaIndex (2,4,8),true,(109513/1000000)⟩⟩, .regular ⟨.polynomial 54,[29, 210, 24, 7, 30, 214, 60],⟨areaIndex (1,5,8),true,(136833/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 211, 22, 8, 250, 215, 61],⟨areaIndex (2,5,8),true,(7477/50000)⟩⟩, .regular ⟨.polynomial 31,[23, 7, 19, 46, 68, 215, 56],⟨areaIndex (4,7,9),true,(31703/200000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 6, 236],⟨areaIndex (0,1,3),true,(349157/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 245, 48],⟨areaIndex (0,2,9),true,(332497/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[248, 12, 215],⟨areaIndex (0,4,5),true,(294113/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 5, 216],⟨areaIndex (1,4,5),true,(40439/125000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 235, 12],⟨areaIndex (1,5,9),true,(80497/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 6, 218],⟨areaIndex (2,4,5),true,(352053/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[230, 53, 6],⟨areaIndex (2,4,9),true,(375559/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 54, 15],⟨areaIndex (2,5,9),true,(39431/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(39431/100000)⟩, ⟨areaIndex (2,4,9),true,(375559/1000000)⟩, ⟨areaIndex (2,4,5),true,(352053/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(80497/200000)⟩, ⟨areaIndex (1,4,5),true,(40439/125000)⟩, ⟨areaIndex (0,4,5),true,(294113/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(332497/1000000)⟩, ⟨areaIndex (0,1,3),true,(349157/1000000)⟩, ⟨areaIndex (4,7,9),true,(31703/200000)⟩,
   ⟨areaIndex (2,5,8),true,(7477/50000)⟩, ⟨areaIndex (1,5,8),true,(136833/1000000)⟩, ⟨areaIndex (2,4,8),true,(109513/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 56,[22, 225, 221],⟨areaIndex (3,4,5),true,(142337/500000)⟩⟩, .regular ⟨.polynomial 57,[222, 22, 216],⟨areaIndex (4,5,9),true,(143287/500000)⟩⟩,
   .regular ⟨.polynomial 14,[25],⟨areaIndex (0,1,3),false,(689243/1000000)⟩⟩, .regular ⟨.polynomial 14,[10],⟨areaIndex (0,3,4),false,(650843/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,9),false,(647947/1000000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,5),false,(624441/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (2,5,9),false,(356713/500000)⟩⟩, .regular ⟨.polynomial 16,[7],⟨areaIndex (4,5,9),false,(60569/100000)⟩⟩,
   .regular ⟨.polynomial 17,[13],⟨areaIndex (0,2,5),true,(294113/1000000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,3,5),false,(357663/500000)⟩⟩,
   .regular ⟨.polynomial 58,[12],⟨areaIndex (2,3,4),false,(647947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 255, 25, 60, 17, 257, 245],⟨areaIndex (2,7,9),true,(25063/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(25063/200000)⟩, ⟨areaIndex (2,3,4),false,(647947/1000000)⟩, ⟨areaIndex (2,3,5),false,(357663/500000)⟩,
   ⟨areaIndex (0,2,5),true,(294113/1000000)⟩, ⟨areaIndex (4,5,9),false,(60569/100000)⟩, ⟨areaIndex (2,5,9),false,(356713/500000)⟩,
   ⟨areaIndex (2,4,5),false,(624441/1000000)⟩, ⟨areaIndex (2,4,9),false,(647947/1000000)⟩, ⟨areaIndex (0,3,4),false,(650843/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(689243/1000000)⟩, ⟨areaIndex (4,5,9),true,(143287/500000)⟩, ⟨areaIndex (3,4,5),true,(142337/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[225, 0, 264, 37, 32, 249, 36],⟨areaIndex (3,5,7),true,(181011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[226, 1, 265, 38, 30, 44, 56],⟨areaIndex (3,7,8),true,(38921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[227, 2, 266, 39, 268, 25, 35],⟨areaIndex (4,7,8),true,(12059/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[228, 3, 267, 40, 33, 24, 230],⟨areaIndex (5,7,8),true,(20661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[227, 237, 34, 270, 280, 42, 265],⟨areaIndex (1,2,8),true,(93089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[228, 238, 35, 271, 42, 249, 32],⟨areaIndex (2,7,8),true,(12597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[229, 239, 36, 272, 270, 26, 34],⟨areaIndex (7,8,9),true,(107143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[228, 65, 32, 263, 265, 253, 20],⟨areaIndex (2,7,9),true,(62793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 66, 252, 256, 11, 40, 25],⟨areaIndex (0,5,7),true,(297557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 67, 253, 257, 4, 54, 33],⟨areaIndex (1,7,8),true,(133569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 243, 31, 33, 17, 15],⟨areaIndex (2,8,9),false,(591493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 244, 32, 34, 55, 22],⟨areaIndex (3,4,8),true,(20531/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(20531/200000)⟩, ⟨areaIndex (2,8,9),false,(591493/1000000)⟩, ⟨areaIndex (1,7,8),true,(133569/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(297557/1000000)⟩, ⟨areaIndex (2,7,9),true,(62793/500000)⟩, ⟨areaIndex (7,8,9),true,(107143/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12597/125000)⟩, ⟨areaIndex (1,2,8),true,(93089/1000000)⟩, ⟨areaIndex (5,7,8),true,(20661/200000)⟩,
   ⟨areaIndex (4,7,8),true,(12059/125000)⟩, ⟨areaIndex (3,7,8),true,(38921/250000)⟩, ⟨areaIndex (3,5,7),true,(181011/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[18, 245, 33, 35, 25, 22],⟨areaIndex (4,8,9),true,(106191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[20, 33, 5, 257, 289, 66, 64],⟨areaIndex (0,1,7),true,(7291/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[21, 34, 6, 258, 275, 30, 29],⟨areaIndex (1,5,7),true,(91049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[22, 35, 7, 259, 21, 19],⟨areaIndex (4,5,7),false,(6259/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[21, 44, 8, 43, 60, 27, 255],⟨areaIndex (3,4,7),true,(2201/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[6, 10, 9, 11, 71, 35],⟨areaIndex (0,2,7),true,(5993/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[234, 251, 255, 6, 37, 71, 292],⟨areaIndex (0,1,8),true,(149697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 15, 16, 252, 36, 10],⟨areaIndex (0,5,8),true,(23189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 16, 17, 253, 259, 56, 256],⟨areaIndex (3,8,9),true,(11757/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 248, 8, 254, 293, 24, 39],⟨areaIndex (0,2,8),true,(19137/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[26, 249, 9, 255, 23, 24, 268],⟨areaIndex (2,3,8),false,(580867/1000000)⟩⟩, .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [42, 244] ⟨areaIndex (0,1,4),true,(196927/1000000)⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(196927/1000000)⟩, ⟨areaIndex (2,3,8),false,(580867/1000000)⟩, ⟨areaIndex (0,2,8),true,(19137/62500)⟩,
   ⟨areaIndex (3,8,9),true,(11757/125000)⟩, ⟨areaIndex (0,5,8),true,(23189/200000)⟩, ⟨areaIndex (0,1,8),true,(149697/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5993/50000)⟩, ⟨areaIndex (3,4,7),true,(2201/12500)⟩, ⟨areaIndex (4,5,7),false,(6259/12500)⟩,
   ⟨areaIndex (1,5,7),true,(91049/500000)⟩, ⟨areaIndex (0,1,7),true,(7291/50000)⟩, ⟨areaIndex (4,8,9),true,(106191/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[10, 50, 280],⟨areaIndex (0,1,3),true,(352887/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 51, 273],⟨areaIndex (0,2,3),true,(326927/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 290, 18],⟨areaIndex (0,2,9),true,(169223/500000)⟩⟩, .regular ⟨.polynomial 40,[293, 7, 260],⟨areaIndex (0,4,5),true,(60389/200000)⟩⟩,
   .regular ⟨.polynomial 41,[284, 53, 11],⟨areaIndex (1,3,4),true,(96367/250000)⟩⟩, .regular ⟨.polynomial 42,[285, 14, 28],⟨areaIndex (1,3,5),true,(456109/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[286, 20, 28],⟨areaIndex (1,3,8),true,(382253/1000000)⟩⟩, .regular ⟨.polynomial 22,[279, 275, 14],⟨areaIndex (2,3,4),true,(2263/6250)⟩⟩,
   .regular ⟨.polynomial 23,[280, 26, 30],⟨areaIndex (2,3,8),true,(17473/50000)⟩⟩, .regular ⟨.polynomial 44,[277, 25, 53],⟨areaIndex (2,4,9),true,(377101/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[61, 26, 62],⟨areaIndex (2,5,9),true,(98963/250000)⟩⟩, .regular ⟨.polynomial 59,[23, 272, 268],⟨areaIndex (3,4,5),true,(57731/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(57731/200000)⟩, ⟨areaIndex (2,5,9),true,(98963/250000)⟩, ⟨areaIndex (2,4,9),true,(377101/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(17473/50000)⟩, ⟨areaIndex (2,3,4),true,(2263/6250)⟩, ⟨areaIndex (1,3,8),true,(382253/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(456109/1000000)⟩, ⟨areaIndex (1,3,4),true,(96367/250000)⟩, ⟨areaIndex (0,4,5),true,(60389/200000)⟩,
   ⟨areaIndex (0,2,9),true,(169223/500000)⟩, ⟨areaIndex (0,2,3),true,(326927/1000000)⟩, ⟨areaIndex (0,1,3),true,(352887/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[269, 23, 263],⟨areaIndex (4,5,9),true,(292191/1000000)⟩⟩, .regular ⟨.polynomial 61,[313, 3, 309, 295, 262],⟨areaIndex (1,2,4),true,(19069/200000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 30, 11, 32, 27],⟨areaIndex (0,2,7),true,(122673/1000000)⟩⟩, .regular ⟨.polynomial 0,[288, 278, 285, 3, 40],⟨areaIndex (3,5,9),true,(2537/25000)⟩⟩,
   .regular ⟨.polynomial 1,[312, 4, 12, 8, 46],⟨areaIndex (0,3,4),true,(329663/1000000)⟩⟩, .regular ⟨.polynomial 63,[313, 4, 13, 7, 47],⟨areaIndex (0,4,9),true,(16941/50000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 275, 65, 6, 48],⟨areaIndex (3,4,8),true,(104549/1000000)⟩⟩, .regular ⟨.polynomial 47,[66, 6, 9, 276, 49],⟨areaIndex (4,8,9),true,(53703/500000)⟩⟩,
   .regular ⟨.polynomial 25,[47, 8, 16, 293, 50],⟨areaIndex (0,3,5),true,(338261/1000000)⟩⟩, .regular ⟨.polynomial 48,[48, 8, 17, 10, 51],⟨areaIndex (0,5,9),true,(164517/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 42, 37, 279, 30],⟨areaIndex (0,5,8),true,(117561/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 286, 5, 293, 54],⟨areaIndex (0,3,9),true,(12151/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(12151/125000)⟩, ⟨areaIndex (0,5,8),true,(117561/1000000)⟩, ⟨areaIndex (0,5,9),true,(164517/500000)⟩,
   ⟨areaIndex (0,3,5),true,(338261/1000000)⟩, ⟨areaIndex (4,8,9),true,(53703/500000)⟩, ⟨areaIndex (3,4,8),true,(104549/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(16941/50000)⟩, ⟨areaIndex (0,3,4),true,(329663/1000000)⟩, ⟨areaIndex (3,5,9),true,(2537/25000)⟩,
   ⟨areaIndex (0,2,7),true,(122673/1000000)⟩, ⟨areaIndex (1,2,4),true,(19069/200000)⟩, ⟨areaIndex (4,5,9),true,(292191/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[285, 9, 69, 74, 15, 39, 50],⟨areaIndex (0,7,8),true,(4629/25000)⟩⟩, .regular ⟨.polynomial 26,[17, 2, 13, 27, 298, 315, 55],⟨areaIndex (0,3,8),true,(136009/500000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 28, 15, 316, 16, 3, 56],⟨areaIndex (0,8,9),true,(10929/40000)⟩⟩, .regular ⟨.polynomial 50,[42, 306, 315, 21, 5, 307, 60],⟨areaIndex (5,7,9),true,(146089/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[3, 307, 1, 308, 316, 21, 61],⟨areaIndex (7,8,9),true,(113427/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 14, 25, 301, 8, 297, 61],⟨areaIndex (2,5,7),true,(72943/500000)⟩⟩,
   .regular ⟨.polynomial 52,[290, 32, 318, 21, 6, 48, 43],⟨areaIndex (0,3,7),true,(119649/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 54, 299, 25, 315, 19, 57],⟨areaIndex (1,4,7),true,(60477/500000)⟩⟩,
   .regular ⟨.polynomial 62,[31, 289, 26, 322, 330, 13, 280],⟨areaIndex (1,4,8),true,(9653/100000)⟩⟩, .regular ⟨.polynomial 28,[31, 290, 306, 323, 60, 14, 281],⟨areaIndex (2,4,8),true,(113689/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 291, 29, 11, 34, 295, 66],⟨areaIndex (1,5,8),true,(14819/100000)⟩⟩, .regular ⟨.polynomial 29,[33, 292, 27, 12, 331, 296, 67],⟨areaIndex (2,5,8),true,(1599/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1599/10000)⟩, ⟨areaIndex (1,5,8),true,(14819/100000)⟩, ⟨areaIndex (2,4,8),true,(113689/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(9653/100000)⟩, ⟨areaIndex (1,4,7),true,(60477/500000)⟩, ⟨areaIndex (0,3,7),true,(119649/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(72943/500000)⟩, ⟨areaIndex (7,8,9),true,(113427/1000000)⟩, ⟨areaIndex (5,7,9),true,(146089/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(10929/40000)⟩, ⟨areaIndex (0,3,8),true,(136009/500000)⟩, ⟨areaIndex (0,7,8),true,(4629/25000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[28, 8, 24, 52, 74, 296, 62],⟨areaIndex (4,7,9),true,(85197/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 6, 317],⟨areaIndex (0,1,3),true,(358469/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 326, 54],⟨areaIndex (0,2,9),true,(341259/1000000)⟩⟩, .regular ⟨.polynomial 55,[329, 16, 296],⟨areaIndex (0,4,5),true,(303561/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 5, 297],⟨areaIndex (1,4,5),true,(8443/25000)⟩⟩, .regular ⟨.polynomial 34,[50, 316, 13],⟨areaIndex (1,5,9),true,(421187/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[314, 12, 65],⟨areaIndex (2,3,5),true,(419897/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 7, 300],⟨areaIndex (2,4,5),true,(366589/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[312, 60, 7],⟨areaIndex (2,4,9),true,(19449/50000)⟩⟩, .regular ⟨.polynomial 13,[15, 61, 17],⟨areaIndex (2,5,9),true,(417561/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 307, 303],⟨areaIndex (3,4,5),true,(290549/1000000)⟩⟩, .regular ⟨.polynomial 57,[304, 27, 298],⟨areaIndex (4,5,9),true,(146703/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(146703/500000)⟩, ⟨areaIndex (3,4,5),true,(290549/1000000)⟩, ⟨areaIndex (2,5,9),true,(417561/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(19449/50000)⟩, ⟨areaIndex (2,4,5),true,(366589/1000000)⟩, ⟨areaIndex (2,3,5),true,(419897/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(421187/1000000)⟩, ⟨areaIndex (1,4,5),true,(8443/25000)⟩, ⟨areaIndex (0,4,5),true,(303561/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(341259/1000000)⟩, ⟨areaIndex (0,1,3),true,(358469/1000000)⟩, ⟨areaIndex (4,7,9),true,(85197/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 14,[31],⟨areaIndex (0,1,3),false,(670337/1000000)⟩⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (0,3,4),false,(641531/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[50],⟨areaIndex (1,3,4),false,(803073/1000000)⟩⟩, .regular ⟨.polynomial 15,[7],⟨areaIndex (2,4,9),false,(633411/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (2,4,5),false,(30551/50000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(353297/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8],⟨areaIndex (4,5,9),false,(582439/1000000)⟩⟩, .regular ⟨.polynomial 17,[15],⟨areaIndex (0,2,5),true,(303561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,3,5),false,(709451/1000000)⟩⟩, .regular ⟨.polynomial 58,[13],⟨areaIndex (2,3,4),false,(633411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 338, 27, 68, 19, 340, 328],⟨areaIndex (2,7,9),true,(63721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[308, 0, 347, 44, 38, 16, 43],⟨areaIndex (3,5,7),true,(18763/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(18763/100000)⟩, ⟨areaIndex (2,7,9),true,(63721/500000)⟩, ⟨areaIndex (2,3,4),false,(633411/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(709451/1000000)⟩, ⟨areaIndex (0,2,5),true,(303561/1000000)⟩, ⟨areaIndex (4,5,9),false,(582439/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(353297/500000)⟩, ⟨areaIndex (2,4,5),false,(30551/50000)⟩, ⟨areaIndex (2,4,9),false,(633411/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(803073/1000000)⟩, ⟨areaIndex (0,3,4),false,(641531/1000000)⟩, ⟨areaIndex (0,1,3),false,(670337/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[309, 1, 348, 45, 34, 51, 63],⟨areaIndex (3,7,8),true,(160961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[310, 2, 349, 46, 351, 27, 41],⟨areaIndex (4,7,8),true,(49159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[311, 3, 350, 47, 39, 26, 313],⟨areaIndex (5,7,8),true,(4259/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[310, 320, 40, 353, 363, 49, 348],⟨areaIndex (1,2,8),true,(18671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[311, 321, 41, 354, 49, 332, 34],⟨areaIndex (2,7,8),true,(20579/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[312, 322, 42, 355, 26, 20, 19],⟨areaIndex (2,8,9),true,(178817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 73, 334, 338, 10, 45, 26],⟨areaIndex (0,5,7),true,(61731/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 74, 335, 339, 3, 60, 34],⟨areaIndex (1,7,8),true,(68119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[69, 7, 3, 340, 368, 30, 73],⟨areaIndex (0,1,7),true,(74551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 326, 33, 35, 17, 15],⟨areaIndex (2,8,9),false,(72487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 327, 34, 36, 62, 23],⟨areaIndex (3,4,8),true,(109171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[18, 328, 35, 37, 26, 23],⟨areaIndex (4,8,9),true,(28449/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(28449/250000)⟩, ⟨areaIndex (3,4,8),true,(109171/1000000)⟩, ⟨areaIndex (2,8,9),false,(72487/125000)⟩,
   ⟨areaIndex (0,1,7),true,(74551/500000)⟩, ⟨areaIndex (1,7,8),true,(68119/500000)⟩, ⟨areaIndex (0,5,7),true,(61731/200000)⟩,
   ⟨areaIndex (2,8,9),true,(178817/500000)⟩, ⟨areaIndex (2,7,8),true,(20579/200000)⟩, ⟨areaIndex (1,2,8),true,(18671/200000)⟩,
   ⟨areaIndex (5,7,8),true,(4259/40000)⟩, ⟨areaIndex (4,7,8),true,(49159/500000)⟩, ⟨areaIndex (3,7,8),true,(160961/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[20, 35, 13, 340, 357, 31, 30],⟨areaIndex (1,5,7),true,(190423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[21, 36, 14, 341, 20, 18],⟨areaIndex (4,5,7),false,(483887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[22, 37, 15, 342, 20, 26],⟨areaIndex (5,7,9),false,(8033/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[21, 47, 16, 45, 67, 28, 338],⟨areaIndex (3,4,7),true,(92131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[6, 47, 17, 11, 78, 37],⟨areaIndex (0,2,7),true,(63921/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 14, 15, 334, 37, 10],⟨areaIndex (0,5,8),true,(126117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[4, 15, 16, 335, 25, 346],⟨areaIndex (2,4,8),false,(341263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 16, 17, 336, 342, 63, 339],⟨areaIndex (3,8,9),true,(47361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 331, 8, 337, 376, 24, 41],⟨areaIndex (0,2,8),true,(62901/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[26, 332, 9, 338, 23, 24, 351],⟨areaIndex (2,3,8),false,(28459/50000)⟩⟩,
   .support 37 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [44, 31] ⟨areaIndex (0,1,4),true,(101413/500000)⟩, .regular ⟨.polynomial 38,[14, 52, 363],⟨areaIndex (0,1,3),true,(361751/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(361751/1000000)⟩, ⟨areaIndex (0,1,4),true,(101413/500000)⟩, ⟨areaIndex (2,3,8),false,(28459/50000)⟩,
   ⟨areaIndex (0,2,8),true,(62901/200000)⟩, ⟨areaIndex (3,8,9),true,(47361/500000)⟩, ⟨areaIndex (2,4,8),false,(341263/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(126117/1000000)⟩, ⟨areaIndex (0,2,7),true,(63921/500000)⟩, ⟨areaIndex (3,4,7),true,(92131/500000)⟩,
   ⟨areaIndex (5,7,9),false,(8033/20000)⟩, ⟨areaIndex (4,5,7),false,(483887/1000000)⟩, ⟨areaIndex (1,5,7),true,(190423/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 19,[7, 53, 356],⟨areaIndex (0,2,3),true,(340491/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 373, 26],⟨areaIndex (0,2,9),true,(87071/250000)⟩⟩,
   .regular ⟨.polynomial 40,[376, 8, 343],⟨areaIndex (0,4,5),true,(312117/1000000)⟩⟩, .regular ⟨.polynomial 41,[367, 55, 11],⟨areaIndex (1,3,4),true,(49777/125000)⟩⟩,
   .regular ⟨.polynomial 42,[368, 15, 28],⟨areaIndex (1,3,5),true,(471053/1000000)⟩⟩, .regular ⟨.polynomial 22,[361, 357, 13],⟨areaIndex (2,3,4),true,(185131/500000)⟩⟩,
   .regular ⟨.polynomial 70,[362, 60, 30],⟨areaIndex (2,3,5),true,(106629/250000)⟩⟩, .regular ⟨.polynomial 23,[363, 26, 30],⟨areaIndex (2,3,8),true,(44607/125000)⟩⟩,
   .regular ⟨.polynomial 44,[360, 33, 55],⟨areaIndex (2,4,9),true,(97709/250000)⟩⟩, .regular ⟨.polynomial 45,[63, 34, 65],⟨areaIndex (2,5,9),true,(419417/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 355, 351],⟨areaIndex (3,4,5),true,(295171/1000000)⟩⟩, .regular ⟨.polynomial 60,[352, 23, 346],⟨areaIndex (4,5,9),true,(74949/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(74949/250000)⟩, ⟨areaIndex (3,4,5),true,(295171/1000000)⟩, ⟨areaIndex (2,5,9),true,(419417/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(97709/250000)⟩, ⟨areaIndex (2,3,8),true,(44607/125000)⟩, ⟨areaIndex (2,3,5),true,(106629/250000)⟩,
   ⟨areaIndex (2,3,4),true,(185131/500000)⟩, ⟨areaIndex (1,3,5),true,(471053/1000000)⟩, ⟨areaIndex (1,3,4),true,(49777/125000)⟩,
   ⟨areaIndex (0,4,5),true,(312117/1000000)⟩, ⟨areaIndex (0,2,9),true,(87071/250000)⟩, ⟨areaIndex (0,2,3),true,(340491/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 71,[396, 2, 40, 378, 345],⟨areaIndex (1,2,5),true,(96883/1000000)⟩⟩, .regular ⟨.polynomial 72,[41, 4, 11, 53, 43],⟨areaIndex (0,2,4),true,(348601/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[1, 5, 380, 54, 44],⟨areaIndex (1,2,4),true,(50919/500000)⟩⟩, .regular ⟨.polynomial 0,[8, 362, 369, 4, 41],⟨areaIndex (3,5,9),true,(105961/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 5, 13, 10, 47],⟨areaIndex (0,3,4),true,(11173/31250)⟩⟩, .regular ⟨.polynomial 46,[11, 358, 67, 6, 48],⟨areaIndex (3,4,8),true,(27819/250000)⟩⟩,
   .regular ⟨.polynomial 47,[68, 6, 9, 359, 49],⟨areaIndex (4,8,9),true,(28817/250000)⟩⟩, .regular ⟨.polynomial 25,[47, 8, 16, 12, 50],⟨areaIndex (0,3,5),true,(364513/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 8, 17, 10, 51],⟨areaIndex (0,5,9),true,(72637/200000)⟩⟩, .regular ⟨.polynomial 74,[38, 46, 393, 75, 30],⟨areaIndex (0,2,7),true,(65857/500000)⟩⟩,
   .regular ⟨.polynomial 75,[25, 363, 396, 70, 27],⟨areaIndex (0,5,8),true,(129283/1000000)⟩⟩, .regular ⟨.polynomial 76,[2, 367, 395, 7, 32],⟨areaIndex (0,3,9),true,(27157/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(27157/250000)⟩, ⟨areaIndex (0,5,8),true,(129283/1000000)⟩, ⟨areaIndex (0,2,7),true,(65857/500000)⟩,
   ⟨areaIndex (0,5,9),true,(72637/200000)⟩, ⟨areaIndex (0,3,5),true,(364513/1000000)⟩, ⟨areaIndex (4,8,9),true,(28817/250000)⟩,
   ⟨areaIndex (3,4,8),true,(27819/250000)⟩, ⟨areaIndex (0,3,4),true,(11173/31250)⟩, ⟨areaIndex (3,5,9),true,(105961/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(50919/500000)⟩, ⟨areaIndex (0,2,4),true,(348601/1000000)⟩, ⟨areaIndex (1,2,5),true,(96883/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[18, 1, 13, 27, 17, 398, 55],⟨areaIndex (0,3,8),true,(29519/100000)⟩⟩, .regular ⟨.polynomial 50,[42, 388, 397, 20, 4, 389, 60],⟨areaIndex (5,7,9),true,(991/6250)⟩⟩,
   .regular ⟨.polynomial 77,[30, 394, 44, 390, 380, 42, 28],⟨areaIndex (1,7,9),true,(24043/250000)⟩⟩, .regular ⟨.polynomial 51,[16, 5, 24, 383, 7, 379, 61],⟨areaIndex (2,5,7),true,(15869/100000)⟩⟩,
   .regular ⟨.polynomial 52,[372, 31, 400, 20, 4, 47, 42],⟨areaIndex (0,3,7),true,(126943/1000000)⟩⟩, .regular ⟨.polynomial 53,[14, 53, 381, 24, 397, 18, 56],⟨areaIndex (1,4,7),true,(1019/8000)⟩⟩,
   .regular ⟨.polynomial 62,[30, 371, 25, 404, 412, 12, 362],⟨areaIndex (1,4,8),true,(24939/250000)⟩⟩, .regular ⟨.polynomial 78,[59, 12, 21, 405, 29, 372, 361],⟨areaIndex (2,4,8),true,(967/8000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 373, 28, 9, 33, 377, 66],⟨areaIndex (1,5,8),true,(162093/1000000)⟩⟩, .regular ⟨.polynomial 29,[32, 374, 27, 10, 19, 378, 67],⟨areaIndex (2,5,8),true,(17451/100000)⟩⟩,
   .regular ⟨.polynomial 79,[381, 0, 25, 379, 388, 375, 60],⟨areaIndex (5,8,9),true,(96661/1000000)⟩⟩, .regular ⟨.polynomial 31,[29, 9, 24, 60, 75, 379, 62],⟨areaIndex (4,7,9),true,(18383/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(18383/100000)⟩, ⟨areaIndex (5,8,9),true,(96661/1000000)⟩, ⟨areaIndex (2,5,8),true,(17451/100000)⟩,
   ⟨areaIndex (1,5,8),true,(162093/1000000)⟩, ⟨areaIndex (2,4,8),true,(967/8000)⟩, ⟨areaIndex (1,4,8),true,(24939/250000)⟩,
   ⟨areaIndex (1,4,7),true,(1019/8000)⟩, ⟨areaIndex (0,3,7),true,(126943/1000000)⟩, ⟨areaIndex (2,5,7),true,(15869/100000)⟩,
   ⟨areaIndex (1,7,9),true,(24043/250000)⟩, ⟨areaIndex (5,7,9),true,(991/6250)⟩, ⟨areaIndex (0,3,8),true,(29519/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[51, 7, 400],⟨areaIndex (0,1,3),true,(73809/200000)⟩⟩, .regular ⟨.polynomial 32,[15, 409, 62],⟨areaIndex (0,2,9),true,(88039/250000)⟩⟩,
   .regular ⟨.polynomial 55,[412, 15, 379],⟨areaIndex (0,4,5),true,(315283/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 6, 380],⟨areaIndex (1,4,5),true,(354849/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[51, 13, 14],⟨areaIndex (1,5,9),true,(89031/200000)⟩⟩, .regular ⟨.polynomial 68,[397, 13, 65],⟨areaIndex (2,3,5),true,(10983/25000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 8, 383],⟨areaIndex (2,4,5),true,(77677/200000)⟩⟩, .regular ⟨.polynomial 36,[395, 68, 7],⟨areaIndex (2,4,9),true,(25267/62500)⟩⟩,
   .regular ⟨.polynomial 13,[16, 69, 18],⟨areaIndex (2,5,9),true,(111173/250000)⟩⟩, .regular ⟨.polynomial 56,[27, 390, 386],⟨areaIndex (3,4,5),true,(74319/250000)⟩⟩,
   .regular ⟨.polynomial 57,[387, 27, 11],⟨areaIndex (4,5,9),true,(304929/1000000)⟩⟩, .regular ⟨.polynomial 14,[30],⟨areaIndex (0,1,3),false,(20077/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(20077/31250)⟩, ⟨areaIndex (4,5,9),true,(304929/1000000)⟩, ⟨areaIndex (3,4,5),true,(74319/250000)⟩,
   ⟨areaIndex (2,5,9),true,(111173/250000)⟩, ⟨areaIndex (2,4,9),true,(25267/62500)⟩, ⟨areaIndex (2,4,5),true,(77677/200000)⟩,
   ⟨areaIndex (2,3,5),true,(10983/25000)⟩, ⟨areaIndex (1,5,9),true,(89031/200000)⟩, ⟨areaIndex (1,4,5),true,(354849/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(315283/1000000)⟩, ⟨areaIndex (0,2,9),true,(88039/250000)⟩, ⟨areaIndex (0,1,3),true,(73809/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[11],⟨areaIndex (0,3,4),false,(126191/200000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,9),false,(122323/200000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,5),false,(37233/62500)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,5,9),false,(695071/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7],⟨areaIndex (4,5,9),false,(138827/250000)⟩⟩, .regular ⟨.polynomial 17,[14],⟨areaIndex (0,2,5),true,(315283/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,3,5),false,(175681/250000)⟩⟩, .regular ⟨.polynomial 58,[12],⟨areaIndex (2,3,4),false,(122323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 420, 27, 71, 2, 43, 1],⟨areaIndex (2,5,7),false,(39737/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 421, 28, 72, 19, 423, 411],⟨areaIndex (2,7,9),true,(65257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[391, 0, 430, 36, 38, 16, 42],⟨areaIndex (3,5,7),true,(24907/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[392, 1, 431, 37, 34, 51, 63],⟨areaIndex (3,7,8),true,(167549/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(167549/1000000)⟩, ⟨areaIndex (3,5,7),true,(24907/125000)⟩, ⟨areaIndex (2,7,9),true,(65257/500000)⟩,
   ⟨areaIndex (2,5,7),false,(39737/100000)⟩, ⟨areaIndex (2,3,4),false,(122323/200000)⟩, ⟨areaIndex (2,3,5),false,(175681/250000)⟩,
   ⟨areaIndex (0,2,5),true,(315283/1000000)⟩, ⟨areaIndex (4,5,9),false,(138827/250000)⟩, ⟨areaIndex (2,5,9),false,(695071/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(37233/62500)⟩, ⟨areaIndex (2,4,9),false,(122323/200000)⟩, ⟨areaIndex (0,3,4),false,(126191/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[393, 2, 432, 38, 434, 28, 41],⟨areaIndex (4,7,8),true,(100961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[394, 3, 433, 39, 38, 27, 26],⟨areaIndex (5,7,8),true,(28307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[393, 403, 39, 436, 40, 414, 34],⟨areaIndex (2,7,8),true,(105513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[394, 404, 40, 437, 39, 410, 47],⟨areaIndex (3,8,9),true,(48213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 72, 416, 420, 10, 44, 25],⟨areaIndex (0,5,7),true,(20173/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 6, 37, 421, 449, 28, 447],⟨areaIndex (0,1,7),true,(19417/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[68, 6, 3, 422, 11, 411],⟨areaIndex (3,5,7),false,(11061/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 408, 33, 35, 17, 15],⟨areaIndex (2,8,9),false,(140529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 409, 34, 36, 62, 22],⟨areaIndex (3,4,8),true,(2953/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[18, 410, 35, 37, 25, 22],⟨areaIndex (4,8,9),true,(62491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[20, 34, 12, 422, 57, 30, 29],⟨areaIndex (1,5,7),true,(204887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[21, 35, 13, 423, 20, 18],⟨areaIndex (4,5,7),false,(462459/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(462459/1000000)⟩, ⟨areaIndex (1,5,7),true,(204887/1000000)⟩, ⟨areaIndex (4,8,9),true,(62491/500000)⟩,
   ⟨areaIndex (3,4,8),true,(2953/25000)⟩, ⟨areaIndex (2,8,9),false,(140529/250000)⟩, ⟨areaIndex (3,5,7),false,(11061/25000)⟩,
   ⟨areaIndex (0,1,7),true,(19417/125000)⟩, ⟨areaIndex (0,5,7),true,(20173/62500)⟩, ⟨areaIndex (3,8,9),true,(48213/500000)⟩,
   ⟨areaIndex (2,7,8),true,(105513/1000000)⟩, ⟨areaIndex (5,7,8),true,(28307/250000)⟩, ⟨areaIndex (4,7,8),true,(100961/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[22, 36, 14, 424, 20, 25],⟨areaIndex (5,7,9),false,(375989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[21, 47, 15, 45, 19, 35],⟨areaIndex (0,2,7),true,(349/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[22, 48, 16, 46, 68, 28, 421],⟨areaIndex (3,4,7),true,(97303/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 13, 14, 416, 36, 10],⟨areaIndex (0,5,8),true,(142101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[4, 14, 15, 417, 25, 428],⟨areaIndex (2,4,8),false,(311369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 42, 7, 418, 63, 23, 39],⟨areaIndex (0,2,8),true,(327257/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 49, 442],⟨areaIndex (0,1,3),true,(375279/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 50, 435],⟨areaIndex (0,2,3),true,(359543/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 452, 22],⟨areaIndex (0,2,9),true,(181557/500000)⟩⟩, .regular ⟨.polynomial 40,[455, 5, 422],⟨areaIndex (0,4,5),true,(328101/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[446, 52, 7],⟨areaIndex (1,3,4),true,(414981/1000000)⟩⟩, .regular ⟨.polynomial 42,[447, 12, 24],⟨areaIndex (1,3,5),true,(497143/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(497143/1000000)⟩, ⟨areaIndex (1,3,4),true,(414981/1000000)⟩, ⟨areaIndex (0,4,5),true,(328101/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(181557/500000)⟩, ⟨areaIndex (0,2,3),true,(359543/1000000)⟩, ⟨areaIndex (0,1,3),true,(375279/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(327257/1000000)⟩, ⟨areaIndex (2,4,8),false,(311369/1000000)⟩, ⟨areaIndex (0,5,8),true,(142101/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(97303/500000)⟩, ⟨areaIndex (0,2,7),true,(349/2500)⟩, ⟨areaIndex (5,7,9),false,(375989/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[440, 436, 9],⟨areaIndex (2,3,4),true,(190303/500000)⟩⟩, .regular ⟨.polynomial 70,[441, 57, 26],⟨areaIndex (2,3,5),true,(225473/500000)⟩⟩,
   .regular ⟨.polynomial 23,[442, 23, 26],⟨areaIndex (2,3,8),true,(183031/500000)⟩⟩, .regular ⟨.polynomial 44,[439, 29, 51],⟨areaIndex (2,4,9),true,(25459/62500)⟩⟩,
   .regular ⟨.polynomial 45,[60, 30, 62],⟨areaIndex (2,5,9),true,(111941/250000)⟩⟩, .regular ⟨.polynomial 59,[20, 434, 430],⟨areaIndex (3,4,5),true,(7603/25000)⟩⟩,
   .regular ⟨.polynomial 60,[431, 20, 55],⟨areaIndex (4,5,9),true,(314643/1000000)⟩⟩, .regular ⟨.polynomial 71,[475, 2, 37, 457, 424],⟨areaIndex (1,2,5),true,(25563/250000)⟩⟩,
   .regular ⟨.polynomial 72,[38, 4, 11, 49, 40],⟨areaIndex (0,2,4),true,(387667/1000000)⟩⟩, .regular ⟨.polynomial 80,[1, 445, 461, 50, 36],⟨areaIndex (1,2,4),true,(28707/250000)⟩⟩,
   .regular ⟨.polynomial 81,[45, 39, 14, 4, 9],⟨areaIndex (0,3,5),false,(877661/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 442, 449, 5, 39],⟨areaIndex (3,5,9),true,(28703/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(28703/250000)⟩, ⟨areaIndex (0,3,5),false,(877661/1000000)⟩, ⟨areaIndex (1,2,4),true,(28707/250000)⟩,
   ⟨areaIndex (0,2,4),true,(387667/1000000)⟩, ⟨areaIndex (1,2,5),true,(25563/250000)⟩, ⟨areaIndex (4,5,9),true,(314643/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(7603/25000)⟩, ⟨areaIndex (2,5,9),true,(111941/250000)⟩, ⟨areaIndex (2,4,9),true,(25459/62500)⟩,
   ⟨areaIndex (2,3,8),true,(183031/500000)⟩, ⟨areaIndex (2,3,5),true,(225473/500000)⟩, ⟨areaIndex (2,3,4),true,(190303/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 1,[3, 6, 14, 11, 45],⟨areaIndex (0,3,4),true,(16301/40000)⟩⟩, .regular ⟨.polynomial 1,[48, 46, 4, 7, 12],⟨areaIndex (0,4,5),false,(135563/200000)⟩⟩,
   .regular ⟨.polynomial 82,[5, 29, 472, 13, 49],⟨areaIndex (2,4,8),true,(64337/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 440, 0, 9, 48],⟨areaIndex (3,4,8),true,(25021/200000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 9, 12, 441, 49],⟨areaIndex (4,8,9),true,(4111/31250)⟩⟩, .regular ⟨.polynomial 25,[47, 11, 19, 15, 50],⟨areaIndex (0,3,5),true,(409313/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 11, 20, 13, 51],⟨areaIndex (0,5,9),true,(41313/100000)⟩⟩, .regular ⟨.polynomial 74,[38, 45, 475, 75, 30],⟨areaIndex (0,2,7),true,(151291/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 445, 478, 70, 27],⟨areaIndex (0,5,8),true,(37467/250000)⟩⟩, .regular ⟨.polynomial 76,[2, 449, 477, 9, 32],⟨areaIndex (0,3,9),true,(26117/200000)⟩⟩,
   .regular ⟨.polynomial 83,[460, 15, 17, 453, 56],⟨areaIndex (3,5,9),true,(14491/125000)⟩⟩, .regular ⟨.polynomial 26,[22, 2, 17, 29, 21, 481, 56],⟨areaIndex (0,3,8),true,(83303/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(83303/250000)⟩, ⟨areaIndex (3,5,9),true,(14491/125000)⟩, ⟨areaIndex (0,3,9),true,(26117/200000)⟩,
   ⟨areaIndex (0,5,8),true,(37467/250000)⟩, ⟨areaIndex (0,2,7),true,(151291/1000000)⟩, ⟨areaIndex (0,5,9),true,(41313/100000)⟩,
   ⟨areaIndex (0,3,5),true,(409313/1000000)⟩, ⟨areaIndex (4,8,9),true,(4111/31250)⟩, ⟨areaIndex (3,4,8),true,(25021/200000)⟩,
   ⟨areaIndex (2,4,8),true,(64337/500000)⟩, ⟨areaIndex (0,4,5),false,(135563/200000)⟩, ⟨areaIndex (0,3,4),true,(16301/40000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 50,[43, 471, 480, 24, 5, 472, 60],⟨areaIndex (5,7,9),true,(178489/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 5, 27, 465, 7, 461, 60],⟨areaIndex (2,5,7),true,(181613/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[454, 32, 482, 23, 4, 47, 42],⟨areaIndex (0,3,7),true,(69609/500000)⟩⟩, .regular ⟨.polynomial 84,[18, 4, 23, 9, 30, 21, 56],⟨areaIndex (0,4,9),true,(458363/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 53, 464, 28, 480, 22, 57],⟨areaIndex (1,4,7),true,(693/5000)⟩⟩, .regular ⟨.polynomial 85,[73, 2, 31, 477, 495, 38, 46],⟨areaIndex (0,1,4),true,(27691/125000)⟩⟩,
   .regular ⟨.polynomial 62,[35, 455, 30, 488, 496, 14, 19],⟨areaIndex (1,4,8),true,(105701/1000000)⟩⟩, .regular ⟨.polynomial 78,[61, 14, 26, 489, 34, 456, 445],⟨areaIndex (2,4,8),true,(66403/500000)⟩⟩,
   .regular ⟨.polynomial 54,[37, 457, 33, 11, 2, 461, 67],⟨areaIndex (1,5,8),true,(37307/200000)⟩⟩, .regular ⟨.polynomial 29,[37, 458, 32, 12, 24, 462, 68],⟨areaIndex (2,5,8),true,(200539/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[465, 13, 6, 463, 12, 459, 69],⟨areaIndex (5,8,9),true,(54449/500000)⟩⟩, .regular ⟨.polynomial 31,[34, 10, 29, 61, 76, 463, 64],⟨areaIndex (4,7,9),true,(102277/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(102277/500000)⟩, ⟨areaIndex (5,8,9),true,(54449/500000)⟩, ⟨areaIndex (2,5,8),true,(200539/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(37307/200000)⟩, ⟨areaIndex (2,4,8),true,(66403/500000)⟩, ⟨areaIndex (1,4,8),true,(105701/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(27691/125000)⟩, ⟨areaIndex (1,4,7),true,(693/5000)⟩, ⟨areaIndex (0,4,9),true,(458363/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(69609/500000)⟩, ⟨areaIndex (2,5,7),true,(181613/1000000)⟩, ⟨areaIndex (5,7,9),true,(178489/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 9,[54, 9, 484],⟨areaIndex (0,1,3),true,(193777/500000)⟩⟩, .regular ⟨.polynomial 11,[17, 10, 477],⟨areaIndex (0,2,3),true,(383509/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 494, 64],⟨areaIndex (0,2,9),true,(74961/200000)⟩⟩, .regular ⟨.polynomial 55,[497, 18, 464],⟨areaIndex (0,4,5),true,(83967/250000)⟩⟩,
   .regular ⟨.polynomial 33,[488, 11, 49],⟨areaIndex (1,3,4),true,(213103/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 8, 466],⟨areaIndex (1,4,5),true,(96309/250000)⟩⟩,
   .regular ⟨.polynomial 68,[482, 16, 67],⟨areaIndex (2,3,5),true,(473869/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 9, 468],⟨areaIndex (2,4,5),true,(85269/200000)⟩⟩,
   .regular ⟨.polynomial 36,[480, 70, 8],⟨areaIndex (2,4,9),true,(107017/250000)⟩⟩, .regular ⟨.polynomial 13,[19, 71, 20],⟨areaIndex (2,5,9),true,(61327/125000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 475, 471],⟨areaIndex (3,4,5),true,(62221/200000)⟩⟩, .regular ⟨.polynomial 57,[472, 30, 12],⟨areaIndex (4,5,9),true,(6669/20000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(6669/20000)⟩, ⟨areaIndex (3,4,5),true,(62221/200000)⟩, ⟨areaIndex (2,5,9),true,(61327/125000)⟩,
   ⟨areaIndex (2,4,9),true,(107017/250000)⟩, ⟨areaIndex (2,4,5),true,(85269/200000)⟩, ⟨areaIndex (2,3,5),true,(473869/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(96309/250000)⟩, ⟨areaIndex (1,3,4),true,(213103/500000)⟩, ⟨areaIndex (0,4,5),true,(83967/250000)⟩,
   ⟨areaIndex (0,2,9),true,(74961/200000)⟩, ⟨areaIndex (0,2,3),true,(383509/1000000)⟩, ⟨areaIndex (0,1,3),true,(193777/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 14,[35],⟨areaIndex (0,1,3),false,(23699/40000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (0,3,4),false,(306223/500000)⟩⟩,
   .regular ⟨.polynomial 69,[9],⟨areaIndex (0,1,4),false,(286897/500000)⟩⟩, .regular ⟨.polynomial 15,[7],⟨areaIndex (2,4,9),false,(114731/200000)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (2,4,5),false,(142983/250000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(13331/20000)⟩⟩,
   .regular ⟨.polynomial 16,[8],⟨areaIndex (4,5,9),false,(63673/125000)⟩⟩, .support 87 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [13, 67] ⟨areaIndex (1,5,7),true,(42217/200000)⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (0,2,5),true,(83967/250000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (2,3,5),false,(137779/200000)⟩⟩,
   .regular ⟨.polynomial 58,[14],⟨areaIndex (2,3,4),false,(114731/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 507, 32, 77, 8, 9],⟨areaIndex (0,4,7),false,(507229/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(507229/1000000)⟩, ⟨areaIndex (2,3,4),false,(114731/200000)⟩, ⟨areaIndex (2,3,5),false,(137779/200000)⟩,
   ⟨areaIndex (0,2,5),true,(83967/250000)⟩, ⟨areaIndex (1,5,7),true,(42217/200000)⟩, ⟨areaIndex (4,5,9),false,(63673/125000)⟩,
   ⟨areaIndex (2,5,9),false,(13331/20000)⟩, ⟨areaIndex (2,4,5),false,(142983/250000)⟩, ⟨areaIndex (2,4,9),false,(114731/200000)⟩,
   ⟨areaIndex (0,1,4),false,(286897/500000)⟩, ⟨areaIndex (0,3,4),false,(306223/500000)⟩, ⟨areaIndex (0,1,3),false,(23699/40000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[11, 508, 33, 78, 21, 510, 498],⟨areaIndex (2,7,9),true,(68617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[478, 0, 517, 41, 43, 18, 38],⟨areaIndex (3,5,7),true,(221909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[479, 1, 518, 42, 38, 59, 82],⟨areaIndex (3,7,8),true,(179381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[480, 2, 519, 43, 23, 19, 15],⟨areaIndex (4,5,7),true,(43297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[481, 3, 520, 44, 522, 32, 47],⟨areaIndex (4,7,8),true,(53369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[482, 4, 521, 45, 44, 31, 30],⟨areaIndex (5,7,8),true,(129279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[52, 491, 45, 524, 84, 37, 10],⟨areaIndex (1,7,8),true,(150841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[53, 492, 46, 525, 29, 66, 24],⟨areaIndex (2,3,8),true,(1969/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[54, 493, 47, 526, 48, 504, 42],⟨areaIndex (2,7,8),true,(28289/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 494, 48, 527, 47, 500, 46],⟨areaIndex (3,8,9),true,(50651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 44, 510, 538, 33, 536],⟨areaIndex (0,1,7),true,(170653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 9, 45, 511, 13],⟨areaIndex (3,5,7),false,(207141/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(207141/500000)⟩, ⟨areaIndex (0,1,7),true,(170653/1000000)⟩, ⟨areaIndex (3,8,9),true,(50651/500000)⟩,
   ⟨areaIndex (2,7,8),true,(28289/250000)⟩, ⟨areaIndex (2,3,8),true,(1969/5000)⟩, ⟨areaIndex (1,7,8),true,(150841/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(129279/1000000)⟩, ⟨areaIndex (4,7,8),true,(53369/500000)⟩, ⟨areaIndex (4,5,7),true,(43297/125000)⟩,
   ⟨areaIndex (3,7,8),true,(179381/1000000)⟩, ⟨areaIndex (3,5,7),true,(221909/1000000)⟩, ⟨areaIndex (2,7,9),true,(68617/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[19, 497, 38, 40, 71, 25],⟨areaIndex (3,4,8),true,(134129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[20, 498, 39, 41, 28, 25],⟨areaIndex (4,8,9),true,(29407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[22, 38, 13, 510, 17, 34, 55],⟨areaIndex (0,5,7),true,(348393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[23, 39, 14, 511, 22, 20],⟨areaIndex (4,5,7),false,(424971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[24, 40, 15, 512, 22, 28],⟨areaIndex (5,7,9),false,(319263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[23, 52, 16, 51, 20, 38],⟨areaIndex (0,2,7),true,(21409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[24, 53, 17, 52, 77, 31, 509],⟨areaIndex (3,4,7),true,(5373/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 13, 14, 504, 39, 4],⟨areaIndex (0,5,8),true,(35683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[4, 14, 15, 505, 27, 516],⟨areaIndex (2,4,8),false,(126217/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 46, 7, 506, 72, 24, 42],⟨areaIndex (0,2,8),true,(7081/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[27, 47, 8, 507, 23, 24, 520],⟨areaIndex (2,3,8),false,(260753/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[28, 48, 9, 508, 31, 29],⟨areaIndex (2,8,9),false,(524997/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(524997/1000000)⟩, ⟨areaIndex (2,3,8),false,(260753/500000)⟩, ⟨areaIndex (0,2,8),true,(7081/20000)⟩,
   ⟨areaIndex (2,4,8),false,(126217/500000)⟩, ⟨areaIndex (0,5,8),true,(35683/200000)⟩, ⟨areaIndex (3,4,7),true,(5373/25000)⟩,
   ⟨areaIndex (0,2,7),true,(21409/125000)⟩, ⟨areaIndex (5,7,9),false,(319263/1000000)⟩, ⟨areaIndex (4,5,7),false,(424971/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(348393/1000000)⟩, ⟨areaIndex (4,8,9),true,(29407/200000)⟩, ⟨areaIndex (3,4,8),true,(134129/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[13, 57, 532],⟨areaIndex (0,1,3),true,(402871/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 58, 525],⟨areaIndex (0,2,3),true,(40349/100000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 542, 25],⟨areaIndex (0,2,9),true,(200753/500000)⟩⟩, .regular ⟨.polynomial 40,[545, 7, 512],⟨areaIndex (0,4,5),true,(72883/200000)⟩⟩,
   .regular ⟨.polynomial 41,[536, 59, 9],⟨areaIndex (1,3,4),true,(11163/25000)⟩⟩, .regular ⟨.polynomial 43,[537, 22, 26],⟨areaIndex (1,3,8),true,(211611/500000)⟩⟩,
   .regular ⟨.polynomial 22,[530, 526, 11],⟨areaIndex (2,3,4),true,(10023/25000)⟩⟩, .regular ⟨.polynomial 70,[531, 65, 29],⟨areaIndex (2,3,5),true,(248261/500000)⟩⟩,
   .regular ⟨.polynomial 44,[528, 31, 56],⟨areaIndex (2,4,9),true,(108697/250000)⟩⟩, .regular ⟨.polynomial 45,[67, 32, 68],⟨areaIndex (2,5,9),true,(62167/125000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 523, 519],⟨areaIndex (3,4,5),true,(320129/1000000)⟩⟩, .regular ⟨.polynomial 60,[520, 21, 60],⟨areaIndex (4,5,9),true,(348933/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(348933/1000000)⟩, ⟨areaIndex (3,4,5),true,(320129/1000000)⟩, ⟨areaIndex (2,5,9),true,(62167/125000)⟩,
   ⟨areaIndex (2,4,9),true,(108697/250000)⟩, ⟨areaIndex (2,3,5),true,(248261/500000)⟩, ⟨areaIndex (2,3,4),true,(10023/25000)⟩,
   ⟨areaIndex (1,3,8),true,(211611/500000)⟩, ⟨areaIndex (1,3,4),true,(11163/25000)⟩, ⟨areaIndex (0,4,5),true,(72883/200000)⟩,
   ⟨areaIndex (0,2,9),true,(200753/500000)⟩, ⟨areaIndex (0,2,3),true,(40349/100000)⟩, ⟨areaIndex (0,1,3),true,(402871/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 72,[39, 3, 9, 52, 42],⟨areaIndex (0,2,4),true,(4759/10000)⟩⟩, .regular ⟨.polynomial 24,[15, 36, 10, 28, 13],⟨areaIndex (0,2,7),true,(179087/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[48, 40, 12, 3, 7],⟨areaIndex (0,3,5),false,(11409/15625)⟩⟩, .regular ⟨.polynomial 88,[13, 29, 75, 537, 16],⟨areaIndex (0,3,9),true,(137799/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[82, 531, 0, 5, 50],⟨areaIndex (3,5,9),true,(67091/500000)⟩⟩, .regular ⟨.polynomial 90,[556, 31, 11, 539, 18],⟨areaIndex (1,3,9),true,(46769/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 7, 14, 11, 52],⟨areaIndex (2,4,5),true,(487309/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 50, 15, 12, 8],⟨areaIndex (0,2,4),false,(318897/500000)⟩⟩,
   .regular ⟨.polynomial 1,[54, 51, 16, 13, 7],⟨areaIndex (3,4,5),false,(53629/125000)⟩⟩, .regular ⟨.polynomial 1,[55, 52, 8, 10, 14],⟨areaIndex (0,4,5),false,(98737/200000)⟩⟩,
   .regular ⟨.polynomial 91,[9, 531, 564, 3, 0],⟨areaIndex (2,4,8),true,(22681/125000)⟩⟩, .regular ⟨.polynomial 63,[10, 11, 19, 14, 54],⟨areaIndex (0,4,9),true,(4539/8000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(4539/8000)⟩, ⟨areaIndex (2,4,8),true,(22681/125000)⟩, ⟨areaIndex (0,4,5),false,(98737/200000)⟩,
   ⟨areaIndex (3,4,5),false,(53629/125000)⟩, ⟨areaIndex (0,2,4),false,(318897/500000)⟩, ⟨areaIndex (2,4,5),true,(487309/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(46769/500000)⟩, ⟨areaIndex (3,5,9),true,(67091/500000)⟩, ⟨areaIndex (0,3,9),true,(137799/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(11409/15625)⟩, ⟨areaIndex (0,2,7),true,(179087/1000000)⟩, ⟨areaIndex (0,2,4),true,(4759/10000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 92,[20, 539, 0, 13, 58],⟨areaIndex (4,5,9),true,(175953/500000)⟩⟩, .regular ⟨.polynomial 46,[18, 534, 2, 14, 56],⟨areaIndex (3,4,8),true,(83377/500000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 15, 22, 18, 57],⟨areaIndex (0,3,5),true,(252181/500000)⟩⟩, .regular ⟨.polynomial 48,[54, 2, 23, 17, 58],⟨areaIndex (0,5,9),true,(261771/500000)⟩⟩,
   .regular ⟨.polynomial 3,[20, 537, 9, 541, 7],⟨areaIndex (2,5,8),true,(106631/500000)⟩⟩, .regular ⟨.polynomial 93,[15, 49, 38, 549, 53],⟨areaIndex (2,5,7),true,(46543/250000)⟩⟩,
   .regular ⟨.polynomial 74,[39, 53, 570, 0, 37],⟨areaIndex (0,2,7),true,(101993/500000)⟩⟩, .regular ⟨.polynomial 94,[88, 51, 40, 36, 55],⟨areaIndex (3,5,7),true,(3792/15625)⟩⟩,
   .regular ⟨.polynomial 95,[41, 544, 572, 0, 39],⟨areaIndex (0,3,7),true,(172179/1000000)⟩⟩, .regular ⟨.polynomial 75,[35, 542, 575, 4, 36],⟨areaIndex (0,5,8),true,(41801/200000)⟩⟩,
   .regular ⟨.polynomial 76,[6, 546, 574, 17, 41],⟨areaIndex (0,3,9),true,(23949/125000)⟩⟩, .regular ⟨.polynomial 96,[28, 44, 24, 4, 16, 2, 59],⟨areaIndex (2,3,5),true,(569533/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(569533/1000000)⟩, ⟨areaIndex (0,3,9),true,(23949/125000)⟩, ⟨areaIndex (0,5,8),true,(41801/200000)⟩,
   ⟨areaIndex (0,3,7),true,(172179/1000000)⟩, ⟨areaIndex (3,5,7),true,(3792/15625)⟩, ⟨areaIndex (0,2,7),true,(101993/500000)⟩,
   ⟨areaIndex (2,5,7),true,(46543/250000)⟩, ⟨areaIndex (2,5,8),true,(106631/500000)⟩, ⟨areaIndex (0,5,9),true,(261771/500000)⟩,
   ⟨areaIndex (0,3,5),true,(252181/500000)⟩, ⟨areaIndex (3,4,8),true,(83377/500000)⟩, ⟨areaIndex (4,5,9),true,(175953/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 26,[29, 2, 25, 38, 0, 578, 67],⟨areaIndex (0,3,8),true,(218647/500000)⟩⟩, .regular ⟨.polynomial 97,[18, 36, 33, 576, 64, 32, 17],⟨areaIndex (1,3,5),true,(596093/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[47, 20, 578, 0, 10, 570, 73],⟨areaIndex (5,7,9),true,(923/4000)⟩⟩, .regular ⟨.polynomial 51,[28, 8, 35, 563, 12, 559, 73],⟨areaIndex (2,5,7),true,(59637/250000)⟩⟩,
   .regular ⟨.polynomial 98,[14, 9, 582, 564, 3, 560, 74],⟨areaIndex (2,7,8),true,(27213/200000)⟩⟩, .regular ⟨.polynomial 52,[553, 43, 581, 57, 6, 0, 41],⟨areaIndex (0,3,7),true,(45533/250000)⟩⟩,
   .regular ⟨.polynomial 99,[2, 557, 3, 35, 65, 31, 72],⟨areaIndex (3,4,7),true,(118993/500000)⟩⟩, .regular ⟨.polynomial 100,[24, 1, 39, 567, 70, 0, 55],⟨areaIndex (0,2,4),true,(488983/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[568, 40, 2, 25, 13, 33, 52],⟨areaIndex (0,2,3),true,(221129/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 554, 9, 587, 72, 19, 30],⟨areaIndex (2,4,8),true,(51393/250000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 555, 39, 12, 2, 559, 80],⟨areaIndex (2,5,8),true,(69557/250000)⟩⟩, .regular ⟨.polynomial 35,[1, 0, 556],⟨areaIndex (2,4,5),true,(721/1250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(721/1250)⟩, ⟨areaIndex (2,5,8),true,(69557/250000)⟩, ⟨areaIndex (2,4,8),true,(51393/250000)⟩,
   ⟨areaIndex (0,2,3),true,(221129/500000)⟩, ⟨areaIndex (0,2,4),true,(488983/1000000)⟩, ⟨areaIndex (3,4,7),true,(118993/500000)⟩,
   ⟨areaIndex (0,3,7),true,(45533/250000)⟩, ⟨areaIndex (2,7,8),true,(27213/200000)⟩, ⟨areaIndex (2,5,7),true,(59637/250000)⟩,
   ⟨areaIndex (5,7,9),true,(923/4000)⟩, ⟨areaIndex (1,3,5),true,(596093/1000000)⟩, ⟨areaIndex (0,3,8),true,(218647/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 79)
    (index := areaIndex (2,4,5)) (low := (721/1250))
    (high := (142983/250000)) hb45
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmpStage0
