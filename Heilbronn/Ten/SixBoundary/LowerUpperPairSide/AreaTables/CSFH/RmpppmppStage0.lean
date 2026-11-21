module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmppStage0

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(56600917/62500000)⟩, ⟨areaIndex (2,4,9),false,(41815510319/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,5,9),false,(48659132091/50000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (56600917/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48659132091/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407671031323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 1 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 1 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 1 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,1,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (4,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 1 9 0 2 5 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 0 3 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 0 3 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 7 1 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 9 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,2,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,3,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,2,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,3,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,4,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 8 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,4,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 1 3 0 2 5 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hbox hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 32, 27],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[34, 30, 33, 31, 5],⟨areaIndex (2,5,7),true,(138699/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 27, 50, 36, 4],⟨areaIndex (0,3,4),true,(61787/500000)⟩⟩, .regular ⟨.polynomial 3,[45, 24, 40, 1, 6],⟨areaIndex (1,5,7),true,(126583/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 18, 0, 24, 3],⟨areaIndex (1,5,8),true,(97913/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 51, 30, 61, 42, 52, 11],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 42, 24, 50, 35, 43, 14],⟨areaIndex (2,5,7),true,(148769/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 61, 52, 50, 62, 36, 8],⟨areaIndex (0,1,7),true,(6137/62500)⟩⟩,
   .regular ⟨.polynomial 8,[27, 62, 53, 42, 57, 37, 9],⟨areaIndex (0,3,7),true,(6137/62500)⟩⟩, .regular ⟨.polynomial 9,[46, 38, 30, 52, 45, 39, 13],⟨areaIndex (1,5,7),true,(7079/40000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 30, 57, 43, 62, 35, 20],⟨areaIndex (2,4,8),true,(118493/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 32, 40, 48, 52, 36, 14],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (2,4,8),true,(118493/1000000)⟩, ⟨areaIndex (1,5,7),true,(7079/40000)⟩,
   ⟨areaIndex (0,3,7),true,(6137/62500)⟩, ⟨areaIndex (0,1,7),true,(6137/62500)⟩, ⟨areaIndex (2,5,7),true,(148769/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (1,5,8),true,(97913/1000000)⟩, ⟨areaIndex (1,5,7),true,(126583/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(61787/500000)⟩, ⟨areaIndex (2,5,7),true,(138699/1000000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[71, 29, 49, 59, 69, 35, 22],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 58, 63, 48, 70, 32, 26],⟨areaIndex (5,7,9),true,(12159/100000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 5, 50],⟨areaIndex (0,1,3),true,(36173/125000)⟩⟩, .regular ⟨.polynomial 15,[7, 60, 50],⟨areaIndex (0,1,9),true,(8881/31250)⟩⟩,
   .regular ⟨.polynomial 16,[10, 62, 36],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 17,[53, 5, 41],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 13, 35],⟨areaIndex (1,4,5),true,(4743/15625)⟩⟩, .regular ⟨.polynomial 19,[12, 45, 5],⟨areaIndex (2,5,9),true,(363359/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 20, 46],⟨areaIndex (5,7,9),false,(331923/500000)⟩⟩, .regular ⟨.polynomial 20,[49],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [40, 1] ⟨areaIndex (4,5,9),true,(97951/1000000)⟩, .regular ⟨.polynomial 22,[71],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(97951/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (5,7,9),false,(331923/500000)⟩, ⟨areaIndex (2,5,9),true,(363359/1000000)⟩, ⟨areaIndex (1,4,5),true,(4743/15625)⟩,
   ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,1,9),true,(8881/31250)⟩,
   ⟨areaIndex (0,1,3),true,(36173/125000)⟩, ⟨areaIndex (5,7,9),true,(12159/100000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[38, 61, 16, 17, 76, 64, 56],⟨areaIndex (2,7,9),true,(22843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[37, 0, 71, 79, 23, 60, 48],⟨areaIndex (3,4,7),true,(30739/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[38, 1, 72, 80, 74, 16, 42],⟨areaIndex (4,7,8),true,(3013/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[37, 45, 74, 75, 13, 10, 65],⟨areaIndex (1,3,8),true,(337353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[38, 46, 75, 76, 20, 2, 50],⟨areaIndex (3,7,8),true,(122831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[37, 51, 20, 66, 69, 61, 10],⟨areaIndex (2,7,9),true,(14799/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 48, 26, 18, 72, 60, 24],⟨areaIndex (2,7,8),true,(801/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[36, 5, 61, 64, 8, 15, 80],⟨areaIndex (0,5,7),true,(281669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[37, 6, 62, 65, 75, 70, 14],⟨areaIndex (1,5,7),true,(204337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[38, 7, 63, 66, 74, 5, 21],⟨areaIndex (1,7,8),true,(129217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[39, 8, 64, 67, 10, 60],⟨areaIndex (3,5,7),false,(322689/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(322689/500000)⟩, ⟨areaIndex (1,7,8),true,(129217/1000000)⟩, ⟨areaIndex (1,5,7),true,(204337/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(281669/1000000)⟩, ⟨areaIndex (2,7,8),true,(801/8000)⟩, ⟨areaIndex (2,7,9),true,(14799/125000)⟩,
   ⟨areaIndex (3,7,8),true,(122831/1000000)⟩, ⟨areaIndex (1,3,8),true,(337353/1000000)⟩, ⟨areaIndex (4,7,8),true,(3013/31250)⟩,
   ⟨areaIndex (3,4,7),true,(30739/250000)⟩, ⟨areaIndex (2,7,9),true,(22843/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[37, 52, 5, 65, 96, 94, 20],⟨areaIndex (0,1,7),true,(3947/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[38, 53, 6, 66, 91, 88],⟨areaIndex (0,2,7),true,(24489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[39, 54, 7, 67, 38, 15],⟨areaIndex (5,7,9),false,(120429/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 53, 9, 59, 72, 32],⟨areaIndex (2,5,8),true,(30361/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 54],⟨areaIndex (1,3,5),true,(729067/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 55],⟨areaIndex (2,3,5),true,(27999/40000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 33, 78],⟨areaIndex (0,1,3),true,(39687/125000)⟩⟩, .regular ⟨.polynomial 27,[6, 88, 78],⟨areaIndex (0,1,9),true,(19519/62500)⟩⟩,
   .regular ⟨.polynomial 28,[6, 35, 76],⟨areaIndex (0,2,3),true,(72287/250000)⟩⟩, .regular ⟨.polynomial 29,[77, 74, 18],⟨areaIndex (2,3,4),true,(77239/250000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 6, 63],⟨areaIndex (2,4,5),true,(332937/1000000)⟩⟩, .regular ⟨.polynomial 31,[67, 17, 61],⟨areaIndex (3,5,7),true,(308831/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308831/1000000)⟩, ⟨areaIndex (2,4,5),true,(332937/1000000)⟩, ⟨areaIndex (2,3,4),true,(77239/250000)⟩,
   ⟨areaIndex (0,2,3),true,(72287/250000)⟩, ⟨areaIndex (0,1,9),true,(19519/62500)⟩, ⟨areaIndex (0,1,3),true,(39687/125000)⟩,
   ⟨areaIndex (2,3,5),true,(27999/40000)⟩, ⟨areaIndex (1,3,5),true,(729067/1000000)⟩, ⟨areaIndex (2,5,8),true,(30361/250000)⟩,
   ⟨areaIndex (5,7,9),false,(120429/200000)⟩, ⟨areaIndex (0,2,7),true,(24489/250000)⟩, ⟨areaIndex (0,1,7),true,(3947/31250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[65, 20, 62],⟨areaIndex (4,5,7),true,(17651/62500)⟩⟩, .regular ⟨.polynomial 33,[109, 7, 25, 93, 61],⟨areaIndex (1,2,5),true,(25849/250000)⟩⟩,
   .regular ⟨.polynomial 34,[94, 2, 86, 8, 57],⟨areaIndex (2,3,7),true,(379/4000)⟩⟩, .regular ⟨.polynomial 2,[105, 76, 99, 5, 29],⟨areaIndex (0,3,4),true,(2542/15625)⟩⟩,
   .regular ⟨.polynomial 35,[28, 77, 100, 10, 30],⟨areaIndex (0,3,5),true,(306851/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 67, 19, 73, 17],⟨areaIndex (1,5,8),true,(26901/200000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 68, 47, 74, 18],⟨areaIndex (2,5,8),true,(24461/200000)⟩⟩, .regular ⟨.polynomial 6,[8, 91, 6, 99, 84, 14, 63],⟨areaIndex (2,5,7),true,(77523/500000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 91, 0, 12, 23, 95, 61],⟨areaIndex (0,2,7),true,(51667/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 2, 80, 33, 104, 15, 35],⟨areaIndex (0,3,8),true,(9617/62500)⟩⟩,
   .regular ⟨.polynomial 39,[77, 34, 103, 16, 107, 2, 58],⟨areaIndex (0,3,7),true,(23291/200000)⟩⟩, .regular ⟨.polynomial 40,[103, 10, 18, 88, 9, 32, 34],⟨areaIndex (1,4,7),true,(117729/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(117729/1000000)⟩, ⟨areaIndex (0,3,7),true,(23291/200000)⟩, ⟨areaIndex (0,3,8),true,(9617/62500)⟩,
   ⟨areaIndex (0,2,7),true,(51667/500000)⟩, ⟨areaIndex (2,5,7),true,(77523/500000)⟩, ⟨areaIndex (2,5,8),true,(24461/200000)⟩,
   ⟨areaIndex (1,5,8),true,(26901/200000)⟩, ⟨areaIndex (0,3,5),true,(306851/1000000)⟩, ⟨areaIndex (0,3,4),true,(2542/15625)⟩,
   ⟨areaIndex (2,3,7),true,(379/4000)⟩, ⟨areaIndex (1,2,5),true,(25849/250000)⟩, ⟨areaIndex (4,5,7),true,(17651/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[17, 77, 19, 107, 117, 83, 70],⟨areaIndex (1,4,8),true,(30103/250000)⟩⟩, .regular ⟨.polynomial 41,[16, 78, 19, 108, 37, 84, 71],⟨areaIndex (2,4,8),true,(33499/250000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 107, 9, 31, 38, 81, 74],⟨areaIndex (5,7,9),true,(72327/500000)⟩⟩, .regular ⟨.polynomial 43,[17, 0, 88, 32, 16, 82, 38],⟨areaIndex (4,7,9),true,(95551/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 5, 100],⟨areaIndex (0,1,3),true,(335759/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 110, 34],⟨areaIndex (0,2,9),true,(157363/500000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 112, 86],⟨areaIndex (0,3,5),true,(10621/31250)⟩⟩, .regular ⟨.polynomial 17,[103, 7, 40],⟨areaIndex (1,3,4),true,(66737/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 14, 85],⟨areaIndex (1,4,5),true,(347917/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 98, 42],⟨areaIndex (2,3,4),true,(155353/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 15, 87],⟨areaIndex (2,4,5),true,(349301/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 40, 8],⟨areaIndex (2,5,9),true,(104523/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(104523/250000)⟩, ⟨areaIndex (2,4,5),true,(349301/1000000)⟩, ⟨areaIndex (2,3,4),true,(155353/500000)⟩,
   ⟨areaIndex (1,4,5),true,(347917/1000000)⟩, ⟨areaIndex (1,3,4),true,(66737/200000)⟩, ⟨areaIndex (0,3,5),true,(10621/31250)⟩,
   ⟨areaIndex (0,2,9),true,(157363/500000)⟩, ⟨areaIndex (0,1,3),true,(335759/1000000)⟩, ⟨areaIndex (4,7,9),true,(95551/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(72327/500000)⟩, ⟨areaIndex (2,4,8),true,(33499/250000)⟩, ⟨areaIndex (1,4,8),true,(30103/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(650699/1000000)⟩⟩, .regular ⟨.polynomial 47,[50],⟨areaIndex (2,5,9),false,(902049/1000000)⟩⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [25, 35] ⟨areaIndex (4,5,9),true,(116183/1000000)⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(12001/40000)⟩⟩,
   .regular ⟨.polynomial 48,[6],⟨areaIndex (2,4,5),false,(344647/500000)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (2,3,4),false,(650699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[89, 47, 123, 21, 26, 8, 100],⟨areaIndex (3,4,7),true,(67031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[90, 48, 124, 22, 126, 17, 94],⟨areaIndex (4,7,8),true,(98493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[90, 100, 126, 22, 140, 124, 30],⟨areaIndex (1,2,8),true,(94817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[90, 98, 127, 128, 16, 13, 40],⟨areaIndex (1,3,8),true,(381323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[91, 99, 128, 129, 25, 111, 26],⟨areaIndex (2,7,8),true,(4067/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[92, 100, 129, 130, 24, 4, 35],⟨areaIndex (3,7,8),true,(141623/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(141623/1000000)⟩, ⟨areaIndex (2,7,8),true,(4067/40000)⟩, ⟨areaIndex (1,3,8),true,(381323/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94817/1000000)⟩, ⟨areaIndex (4,7,8),true,(98493/1000000)⟩, ⟨areaIndex (3,4,7),true,(67031/500000)⟩,
   ⟨areaIndex (2,3,4),false,(650699/1000000)⟩, ⟨areaIndex (2,4,5),false,(344647/500000)⟩, ⟨areaIndex (3,4,5),false,(12001/40000)⟩,
   ⟨areaIndex (4,5,9),true,(116183/1000000)⟩, ⟨areaIndex (2,5,9),false,(902049/1000000)⟩, ⟨areaIndex (2,4,9),false,(650699/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[91, 36, 50, 120, 123, 115, 12],⟨areaIndex (2,7,9),true,(123533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 6, 114, 34, 61, 18, 133],⟨areaIndex (0,5,7),true,(2877/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 7, 115, 35, 36, 45, 17],⟨areaIndex (1,5,7),true,(28553/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 8, 116, 36, 6, 5, 26],⟨areaIndex (1,7,8),true,(34873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 9, 117, 37, 63, 113],⟨areaIndex (3,5,7),false,(157939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 10, 118, 38, 12, 13],⟨areaIndex (4,5,7),false,(533289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[65, 42, 34, 39, 150, 25, 147],⟨areaIndex (0,1,7),true,(67249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[18, 27, 6, 120, 145, 25],⟨areaIndex (0,2,7),true,(108467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[19, 28, 7, 121, 18, 17],⟨areaIndex (5,7,9),false,(289909/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 107, 9, 113, 137, 43, 134],⟨areaIndex (1,2,8),true,(9533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 108, 10, 114, 53, 7],⟨areaIndex (1,5,8),true,(140951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 109, 11, 115, 53, 39],⟨areaIndex (2,5,8),true,(62933/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(62933/500000)⟩, ⟨areaIndex (1,5,8),true,(140951/1000000)⟩, ⟨areaIndex (1,2,8),true,(9533/100000)⟩,
   ⟨areaIndex (5,7,9),false,(289909/500000)⟩, ⟨areaIndex (0,2,7),true,(108467/1000000)⟩, ⟨areaIndex (0,1,7),true,(67249/500000)⟩,
   ⟨areaIndex (4,5,7),false,(533289/1000000)⟩, ⟨areaIndex (3,5,7),false,(157939/250000)⟩, ⟨areaIndex (1,7,8),true,(34873/250000)⟩,
   ⟨areaIndex (1,5,7),true,(28553/125000)⟩, ⟨areaIndex (0,5,7),true,(2877/10000)⟩, ⟨areaIndex (2,7,9),true,(123533/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 110, 16, 113, 150, 72, 4],⟨areaIndex (0,2,8),true,(179363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 111, 17, 114, 145, 11],⟨areaIndex (0,5,8),true,(49413/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 112],⟨areaIndex (1,3,5),true,(369671/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 113],⟨areaIndex (2,3,5),true,(28061/40000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 41, 136],⟨areaIndex (0,1,3),true,(343953/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 42, 50],⟨areaIndex (0,2,3),true,(39959/125000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 147, 17],⟨areaIndex (0,2,9),true,(13/40)⟩⟩, .regular ⟨.polynomial 50,[45, 5, 123],⟨areaIndex (0,3,5),true,(172849/500000)⟩⟩,
   .regular ⟨.polynomial 51,[151, 6, 121],⟨areaIndex (0,4,5),true,(142413/500000)⟩⟩, .regular ⟨.polynomial 52,[141, 45, 26],⟨areaIndex (1,3,4),true,(344791/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 11, 123],⟨areaIndex (1,4,5),true,(354363/1000000)⟩⟩, .regular ⟨.polynomial 29,[56, 136, 28],⟨areaIndex (2,3,4),true,(80453/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(80453/250000)⟩, ⟨areaIndex (1,4,5),true,(354363/1000000)⟩, ⟨areaIndex (1,3,4),true,(344791/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(142413/500000)⟩, ⟨areaIndex (0,3,5),true,(172849/500000)⟩, ⟨areaIndex (0,2,9),true,(13/40)⟩,
   ⟨areaIndex (0,2,3),true,(39959/125000)⟩, ⟨areaIndex (0,1,3),true,(343953/1000000)⟩, ⟨areaIndex (2,3,5),true,(28061/40000)⟩,
   ⟨areaIndex (1,3,5),true,(369671/500000)⟩, ⟨areaIndex (0,5,8),true,(49413/500000)⟩, ⟨areaIndex (0,2,8),true,(179363/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[46, 12, 125],⟨areaIndex (2,4,5),true,(176431/500000)⟩⟩, .regular ⟨.polynomial 31,[129, 25, 123],⟨areaIndex (3,5,7),true,(327623/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[127, 30, 124],⟨areaIndex (4,5,7),true,(284493/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 4, 168, 5, 118],⟨areaIndex (0,1,4),true,(77739/500000)⟩⟩,
   .regular ⟨.polynomial 33,[172, 12, 88, 156, 124],⟨areaIndex (1,2,5),true,(2589/25000)⟩⟩, .regular ⟨.polynomial 55,[167, 28, 10, 142, 40],⟨areaIndex (0,2,7),true,(21987/200000)⟩⟩,
   .regular ⟨.polynomial 34,[158, 4, 150, 14, 121],⟨areaIndex (2,3,7),true,(4833/50000)⟩⟩, .regular ⟨.polynomial 2,[169, 140, 10, 7, 38],⟨areaIndex (0,3,4),true,(35619/200000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 130, 30, 133, 26],⟨areaIndex (0,5,8),true,(49921/500000)⟩⟩, .regular ⟨.polynomial 4,[18, 131, 30, 137, 28],⟨areaIndex (1,5,8),true,(142463/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 132, 62, 138, 29],⟨areaIndex (2,5,8),true,(63047/500000)⟩⟩, .regular ⟨.polynomial 57,[11, 2, 144, 22, 19, 166, 42],⟨areaIndex (0,3,8),true,(165463/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(165463/1000000)⟩, ⟨areaIndex (2,5,8),true,(63047/500000)⟩, ⟨areaIndex (1,5,8),true,(142463/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49921/500000)⟩, ⟨areaIndex (0,3,4),true,(35619/200000)⟩, ⟨areaIndex (2,3,7),true,(4833/50000)⟩,
   ⟨areaIndex (0,2,7),true,(21987/200000)⟩, ⟨areaIndex (1,2,5),true,(2589/25000)⟩, ⟨areaIndex (0,1,4),true,(77739/500000)⟩,
   ⟨areaIndex (4,5,7),true,(284493/1000000)⟩, ⟨areaIndex (3,5,7),true,(327623/1000000)⟩, ⟨areaIndex (2,4,5),true,(176431/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[11, 156, 9, 164, 149, 21, 128],⟨areaIndex (2,5,7),true,(9923/62500)⟩⟩, .regular ⟨.polynomial 39,[140, 97, 166, 21, 170, 0, 47],⟨areaIndex (0,3,7),true,(117459/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[166, 11, 23, 151, 9, 43, 97],⟨areaIndex (1,4,7),true,(60143/500000)⟩⟩, .regular ⟨.polynomial 12,[22, 140, 24, 170, 180, 146, 133],⟨areaIndex (1,4,8),true,(124293/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 141, 24, 171, 100, 147, 134],⟨areaIndex (2,4,8),true,(27477/200000)⟩⟩, .regular ⟨.polynomial 42,[25, 170, 21, 40, 101, 144, 137],⟨areaIndex (5,7,9),true,(152059/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 0, 151, 41, 17, 145, 101],⟨areaIndex (4,7,9),true,(102799/1000000)⟩⟩, .regular ⟨.polynomial 14,[36, 5, 163],⟨areaIndex (0,1,3),true,(344957/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 173, 43],⟨areaIndex (0,2,9),true,(81617/250000)⟩⟩, .regular ⟨.polynomial 16,[9, 12, 149],⟨areaIndex (0,3,5),true,(71661/200000)⟩⟩,
   .regular ⟨.polynomial 58,[177, 13, 147],⟨areaIndex (0,4,5),true,(142921/500000)⟩⟩, .regular ⟨.polynomial 17,[167, 8, 52],⟨areaIndex (1,3,4),true,(86837/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(86837/250000)⟩, ⟨areaIndex (0,4,5),true,(142921/500000)⟩, ⟨areaIndex (0,3,5),true,(71661/200000)⟩,
   ⟨areaIndex (0,2,9),true,(81617/250000)⟩, ⟨areaIndex (0,1,3),true,(344957/1000000)⟩, ⟨areaIndex (4,7,9),true,(102799/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(152059/1000000)⟩, ⟨areaIndex (2,4,8),true,(27477/200000)⟩, ⟨areaIndex (1,4,8),true,(124293/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(60143/500000)⟩, ⟨areaIndex (0,3,7),true,(117459/1000000)⟩, ⟨areaIndex (2,5,7),true,(9923/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[8, 14, 149],⟨areaIndex (1,4,5),true,(89939/250000)⟩⟩, .regular ⟨.polynomial 45,[18, 162, 54],⟨areaIndex (2,3,4),true,(161861/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 15, 151],⟨areaIndex (2,4,5),true,(356479/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 50, 9],⟨areaIndex (2,5,9),true,(10859/25000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(643521/1000000)⟩⟩, .regular ⟨.polynomial 47,[62],⟨areaIndex (2,5,9),false,(883817/1000000)⟩⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(123247/1000000)⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(142921/500000)⟩⟩,
   .regular ⟨.polynomial 23,[40],⟨areaIndex (3,4,5),false,(11939/40000)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (2,4,5),false,(338139/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (2,3,4),false,(643521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[154, 58, 188, 29, 27, 9, 165],⟨areaIndex (3,4,7),true,(27813/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(27813/200000)⟩, ⟨areaIndex (2,3,4),false,(643521/1000000)⟩, ⟨areaIndex (2,4,5),false,(338139/500000)⟩,
   ⟨areaIndex (3,4,5),false,(11939/40000)⟩, ⟨areaIndex (0,2,5),true,(142921/500000)⟩, ⟨areaIndex (4,5,9),true,(123247/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(883817/1000000)⟩, ⟨areaIndex (2,4,9),false,(643521/1000000)⟩, ⟨areaIndex (2,5,9),true,(10859/25000)⟩,
   ⟨areaIndex (2,4,5),true,(356479/1000000)⟩, ⟨areaIndex (2,3,4),true,(161861/500000)⟩, ⟨areaIndex (1,4,5),true,(89939/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[155, 59, 189, 30, 191, 19, 159],⟨areaIndex (4,7,8),true,(98947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[154, 162, 28, 192, 17, 13, 46],⟨areaIndex (1,3,8),true,(78507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[155, 163, 29, 193, 32, 175, 25],⟨areaIndex (2,7,8),true,(1608/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[156, 164, 30, 194, 25, 3, 37],⟨areaIndex (3,7,8),true,(145429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[155, 38, 61, 184, 187, 179, 12],⟨areaIndex (2,7,9),true,(125061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 5, 178, 34, 209, 21, 37],⟨areaIndex (0,1,7),true,(34699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 6, 179, 35, 10, 20, 19],⟨areaIndex (0,5,7),true,(148157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 7, 180, 36, 38, 52, 18],⟨areaIndex (1,5,7),true,(233923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 8, 181, 37, 58, 6, 28],⟨areaIndex (1,7,8),true,(142631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 9, 182, 38, 128, 178],⟨areaIndex (3,5,7),false,(312859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 10, 183, 39, 12, 13],⟨areaIndex (4,5,7),false,(520099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[18, 28, 6, 184, 209, 26],⟨areaIndex (0,2,7),true,(112167/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(112167/1000000)⟩, ⟨areaIndex (4,5,7),false,(520099/1000000)⟩, ⟨areaIndex (3,5,7),false,(312859/500000)⟩,
   ⟨areaIndex (1,7,8),true,(142631/1000000)⟩, ⟨areaIndex (1,5,7),true,(233923/1000000)⟩, ⟨areaIndex (0,5,7),true,(148157/500000)⟩,
   ⟨areaIndex (0,1,7),true,(34699/250000)⟩, ⟨areaIndex (2,7,9),true,(125061/1000000)⟩, ⟨areaIndex (3,7,8),true,(145429/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(1608/15625)⟩, ⟨areaIndex (1,3,8),true,(78507/200000)⟩, ⟨areaIndex (4,7,8),true,(98947/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[19, 29, 7, 185, 18, 17],⟨areaIndex (5,7,9),false,(560379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 171, 9, 177, 201, 44, 198],⟨areaIndex (1,2,8),true,(47727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 172, 10, 178, 59, 6],⟨areaIndex (1,5,8),true,(28931/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 173, 11, 179, 59, 38],⟨areaIndex (2,5,8),true,(15983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 174, 15, 177, 214, 20, 4],⟨areaIndex (0,2,8),true,(92473/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 175, 16, 178, 30, 10],⟨areaIndex (0,5,8),true,(3253/31250)⟩⟩,
   .regular ⟨.polynomial 24,[9, 176],⟨areaIndex (1,3,5),true,(742481/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 177],⟨areaIndex (2,3,5),true,(351381/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 42, 200],⟨areaIndex (0,1,3),true,(69851/200000)⟩⟩, .regular ⟨.polynomial 28,[9, 43, 50],⟨areaIndex (0,2,3),true,(163143/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 211, 17],⟨areaIndex (0,2,9),true,(82557/250000)⟩⟩, .regular ⟨.polynomial 50,[47, 5, 187],⟨areaIndex (0,3,5),true,(362559/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(362559/1000000)⟩, ⟨areaIndex (0,2,9),true,(82557/250000)⟩, ⟨areaIndex (0,2,3),true,(163143/500000)⟩,
   ⟨areaIndex (0,1,3),true,(69851/200000)⟩, ⟨areaIndex (2,3,5),true,(351381/500000)⟩, ⟨areaIndex (1,3,5),true,(742481/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3253/31250)⟩, ⟨areaIndex (0,2,8),true,(92473/500000)⟩, ⟨areaIndex (2,5,8),true,(15983/125000)⟩,
   ⟨areaIndex (1,5,8),true,(28931/200000)⟩, ⟨areaIndex (1,2,8),true,(47727/500000)⟩, ⟨areaIndex (5,7,9),false,(560379/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[215, 6, 185],⟨areaIndex (0,4,5),true,(18131/62500)⟩⟩, .regular ⟨.polynomial 52,[205, 46, 25],⟨areaIndex (1,3,4),true,(352351/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[46, 11, 187],⟨areaIndex (1,4,5),true,(90487/250000)⟩⟩, .regular ⟨.polynomial 29,[56, 200, 27],⟨areaIndex (2,3,4),true,(13149/40000)⟩⟩,
   .regular ⟨.polynomial 30,[47, 12, 189],⟨areaIndex (2,4,5),true,(358249/1000000)⟩⟩, .regular ⟨.polynomial 31,[193, 25, 187],⟨areaIndex (3,5,7),true,(331429/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[191, 29, 188],⟨areaIndex (4,5,7),true,(284947/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 4, 232, 5, 182],⟨areaIndex (0,1,4),true,(160761/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[236, 12, 36, 220, 188],⟨areaIndex (1,2,5),true,(104413/1000000)⟩⟩, .regular ⟨.polynomial 55,[231, 28, 10, 206, 40],⟨areaIndex (0,2,7),true,(112711/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[222, 4, 214, 14, 185],⟨areaIndex (2,3,7),true,(48567/500000)⟩⟩, .regular ⟨.polynomial 2,[233, 204, 10, 7, 37],⟨areaIndex (0,3,4),true,(46749/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(46749/250000)⟩, ⟨areaIndex (2,3,7),true,(48567/500000)⟩, ⟨areaIndex (0,2,7),true,(112711/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(104413/1000000)⟩, ⟨areaIndex (0,1,4),true,(160761/1000000)⟩, ⟨areaIndex (4,5,7),true,(284947/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(331429/1000000)⟩, ⟨areaIndex (2,4,5),true,(358249/1000000)⟩, ⟨areaIndex (2,3,4),true,(13149/40000)⟩,
   ⟨areaIndex (1,4,5),true,(90487/250000)⟩, ⟨areaIndex (1,3,4),true,(352351/1000000)⟩, ⟨areaIndex (0,4,5),true,(18131/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 56,[11, 194, 29, 197, 25],⟨areaIndex (0,5,8),true,(104857/1000000)⟩⟩, .regular ⟨.polynomial 4,[18, 195, 29, 201, 27],⟨areaIndex (1,5,8),true,(72561/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 196, 61, 202, 28],⟨areaIndex (2,5,8),true,(8003/62500)⟩⟩, .regular ⟨.polynomial 57,[11, 2, 208, 22, 19, 230, 41],⟨areaIndex (0,3,8),true,(43261/250000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 220, 9, 228, 213, 21, 192],⟨areaIndex (2,5,7),true,(39951/250000)⟩⟩, .regular ⟨.polynomial 39,[204, 45, 230, 21, 234, 0, 47],⟨areaIndex (0,3,7),true,(120841/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[230, 11, 23, 215, 9, 42, 161],⟨areaIndex (1,4,7),true,(121357/1000000)⟩⟩, .regular ⟨.polynomial 12,[22, 204, 24, 234, 244, 210, 197],⟨areaIndex (1,4,8),true,(25037/200000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 205, 24, 235, 48, 211, 198],⟨areaIndex (2,4,8),true,(69469/500000)⟩⟩, .regular ⟨.polynomial 42,[25, 234, 21, 40, 49, 208, 201],⟨areaIndex (5,7,9),true,(155907/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 0, 215, 41, 17, 209, 165],⟨areaIndex (4,7,9),true,(53031/500000)⟩⟩, .regular ⟨.polynomial 14,[41, 5, 227],⟨areaIndex (0,1,3),true,(352637/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(352637/1000000)⟩, ⟨areaIndex (4,7,9),true,(53031/500000)⟩, ⟨areaIndex (5,7,9),true,(155907/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(69469/500000)⟩, ⟨areaIndex (1,4,8),true,(25037/200000)⟩, ⟨areaIndex (1,4,7),true,(121357/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(120841/1000000)⟩, ⟨areaIndex (2,5,7),true,(39951/250000)⟩, ⟨areaIndex (0,3,8),true,(43261/250000)⟩,
   ⟨areaIndex (2,5,8),true,(8003/62500)⟩, ⟨areaIndex (1,5,8),true,(72561/500000)⟩, ⟨areaIndex (0,5,8),true,(104857/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 59,[14, 6, 13],⟨areaIndex (0,2,3),true,(165343/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 238, 44],⟨areaIndex (0,2,9),true,(82693/250000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 13, 214],⟨areaIndex (0,3,5),true,(370901/1000000)⟩⟩, .regular ⟨.polynomial 58,[242, 14, 212],⟨areaIndex (0,4,5),true,(290857/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[232, 9, 52],⟨areaIndex (1,3,4),true,(176711/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 15, 214],⟨areaIndex (1,4,5),true,(363307/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 227, 54],⟨areaIndex (2,3,4),true,(329199/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 16, 216],⟨areaIndex (2,4,5),true,(179993/500000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 51, 10],⟨areaIndex (2,5,9),true,(110193/250000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(320007/500000)⟩⟩,
   .regular ⟨.polynomial 47,[63],⟨areaIndex (2,5,9),false,(876753/1000000)⟩⟩, .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [28, 46] ⟨areaIndex (4,5,9),true,(64429/500000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(64429/500000)⟩, ⟨areaIndex (2,5,9),false,(876753/1000000)⟩, ⟨areaIndex (2,4,9),false,(320007/500000)⟩,
   ⟨areaIndex (2,5,9),true,(110193/250000)⟩, ⟨areaIndex (2,4,5),true,(179993/500000)⟩, ⟨areaIndex (2,3,4),true,(329199/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(363307/1000000)⟩, ⟨areaIndex (1,3,4),true,(176711/500000)⟩, ⟨areaIndex (0,4,5),true,(290857/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(370901/1000000)⟩, ⟨areaIndex (0,2,9),true,(82693/250000)⟩, ⟨areaIndex (0,2,3),true,(165343/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(290857/1000000)⟩⟩, .regular ⟨.polynomial 23,[41],⟨areaIndex (3,4,5),false,(148619/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (2,4,5),false,(670801/1000000)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (2,3,4),false,(320007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[220, 29, 22, 30, 255, 19, 231],⟨areaIndex (4,7,8),true,(12413/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[220, 60, 254, 31, 29, 10, 231],⟨areaIndex (3,4,7),true,(14159/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[219, 227, 29, 257, 18, 13, 47],⟨areaIndex (1,3,8),true,(399469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[220, 228, 30, 258, 33, 240, 26],⟨areaIndex (2,7,8),true,(103369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[221, 229, 31, 259, 26, 2, 38],⟨areaIndex (3,7,8),true,(74443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[220, 39, 61, 249, 252, 244, 12],⟨areaIndex (2,7,9),true,(125663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 243, 35, 274, 22, 38],⟨areaIndex (0,1,7),true,(141011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 244, 36, 10, 20, 19],⟨areaIndex (0,5,7),true,(37811/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(37811/125000)⟩, ⟨areaIndex (0,1,7),true,(141011/1000000)⟩, ⟨areaIndex (2,7,9),true,(125663/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(74443/500000)⟩, ⟨areaIndex (2,7,8),true,(103369/1000000)⟩, ⟨areaIndex (1,3,8),true,(399469/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14159/100000)⟩, ⟨areaIndex (4,7,8),true,(12413/125000)⟩, ⟨areaIndex (2,3,4),false,(320007/500000)⟩,
   ⟨areaIndex (2,4,5),false,(670801/1000000)⟩, ⟨areaIndex (3,4,5),false,(148619/500000)⟩, ⟨areaIndex (0,2,5),true,(290857/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 245, 37, 39, 53, 18],⟨areaIndex (1,5,7),true,(118211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 7, 246, 38, 59, 6, 29],⟨areaIndex (1,7,8),true,(72071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 247, 39, 193, 243],⟨areaIndex (3,5,7),false,(155859/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 248, 40, 12, 13],⟨areaIndex (4,5,7),false,(514713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[18, 29, 6, 249, 274, 26],⟨areaIndex (0,2,7),true,(56861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[19, 30, 7, 250, 18, 17],⟨areaIndex (5,7,9),false,(551907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 236, 9, 242, 29, 17, 1],⟨areaIndex (0,2,8),true,(188389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 237, 10, 243, 267, 46, 264],⟨areaIndex (1,2,8),true,(3829/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 238, 11, 244, 61, 7],⟨areaIndex (1,5,8),true,(73013/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 239, 12, 245, 61, 40],⟨areaIndex (2,5,8),true,(128671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 240, 17, 243, 30, 10],⟨areaIndex (0,5,8),true,(107207/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 241],⟨areaIndex (1,3,5),true,(92999/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(92999/125000)⟩, ⟨areaIndex (0,5,8),true,(107207/1000000)⟩, ⟨areaIndex (2,5,8),true,(128671/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(73013/500000)⟩, ⟨areaIndex (1,2,8),true,(3829/40000)⟩, ⟨areaIndex (0,2,8),true,(188389/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(551907/1000000)⟩, ⟨areaIndex (0,2,7),true,(56861/500000)⟩, ⟨areaIndex (4,5,7),false,(514713/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(155859/250000)⟩, ⟨areaIndex (1,7,8),true,(72071/500000)⟩, ⟨areaIndex (1,5,7),true,(118211/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[16, 242],⟨areaIndex (2,3,5),true,(703219/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 43, 265],⟨areaIndex (0,1,3),true,(88713/250000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 44, 51],⟨areaIndex (0,2,3),true,(331697/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 276, 17],⟨areaIndex (0,2,9),true,(66477/200000)⟩⟩,
   .regular ⟨.polynomial 50,[48, 5, 252],⟨areaIndex (0,3,5),true,(373251/1000000)⟩⟩, .regular ⟨.polynomial 51,[280, 6, 250],⟨areaIndex (0,4,5),true,(293207/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[270, 47, 24],⟨areaIndex (1,3,4),true,(355947/1000000)⟩⟩, .regular ⟨.polynomial 53,[47, 10, 252],⟨areaIndex (1,4,5),true,(364211/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[57, 265, 26],⟨areaIndex (2,3,4),true,(82931/250000)⟩⟩, .regular ⟨.polynomial 30,[48, 11, 254],⟨areaIndex (2,4,5),true,(360609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[258, 25, 252],⟨areaIndex (3,5,7),true,(167443/500000)⟩⟩, .regular ⟨.polynomial 32,[256, 30, 253],⟨areaIndex (4,5,7),true,(35663/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(35663/125000)⟩, ⟨areaIndex (3,5,7),true,(167443/500000)⟩, ⟨areaIndex (2,4,5),true,(360609/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(82931/250000)⟩, ⟨areaIndex (1,4,5),true,(364211/1000000)⟩, ⟨areaIndex (1,3,4),true,(355947/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(293207/1000000)⟩, ⟨areaIndex (0,3,5),true,(373251/1000000)⟩, ⟨areaIndex (0,2,9),true,(66477/200000)⟩,
   ⟨areaIndex (0,2,3),true,(331697/1000000)⟩, ⟨areaIndex (0,1,3),true,(88713/250000)⟩, ⟨areaIndex (2,3,5),true,(703219/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 54,[10, 4, 297, 5, 247],⟨areaIndex (0,1,4),true,(32791/200000)⟩⟩, .regular ⟨.polynomial 33,[301, 12, 36, 285, 253],⟨areaIndex (1,2,5),true,(104991/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[296, 28, 10, 271, 40],⟨areaIndex (0,2,7),true,(28489/250000)⟩⟩, .regular ⟨.polynomial 34,[287, 4, 279, 14, 250],⟨areaIndex (2,3,7),true,(48751/500000)⟩⟩,
   .regular ⟨.polynomial 2,[298, 269, 10, 7, 37],⟨areaIndex (0,3,4),true,(95679/500000)⟩⟩, .regular ⟨.polynomial 56,[11, 259, 29, 262, 25],⟨areaIndex (0,5,8),true,(6727/62500)⟩⟩,
   .regular ⟨.polynomial 4,[18, 260, 29, 266, 27],⟨areaIndex (1,5,8),true,(146251/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 261, 62, 267, 28],⟨areaIndex (2,5,8),true,(128739/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 2, 273, 25, 19, 295, 41],⟨areaIndex (0,3,8),true,(88419/500000)⟩⟩, .regular ⟨.polynomial 6,[11, 285, 9, 293, 278, 21, 257],⟨areaIndex (2,5,7),true,(160291/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[269, 45, 295, 21, 299, 0, 47],⟨areaIndex (0,3,7),true,(122447/1000000)⟩⟩, .regular ⟨.polynomial 40,[295, 11, 23, 280, 9, 41, 226],⟨areaIndex (1,4,7),true,(121929/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(121929/1000000)⟩, ⟨areaIndex (0,3,7),true,(122447/1000000)⟩, ⟨areaIndex (2,5,7),true,(160291/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(88419/500000)⟩, ⟨areaIndex (2,5,8),true,(128739/1000000)⟩, ⟨areaIndex (1,5,8),true,(146251/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6727/62500)⟩, ⟨areaIndex (0,3,4),true,(95679/500000)⟩, ⟨areaIndex (2,3,7),true,(48751/500000)⟩,
   ⟨areaIndex (0,2,7),true,(28489/250000)⟩, ⟨areaIndex (1,2,5),true,(104991/1000000)⟩, ⟨areaIndex (0,1,4),true,(32791/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[22, 269, 24, 299, 309, 275, 262],⟨areaIndex (1,4,8),true,(7871/62500)⟩⟩, .regular ⟨.polynomial 41,[22, 270, 24, 300, 48, 276, 263],⟨areaIndex (2,4,8),true,(17511/125000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 299, 21, 40, 49, 273, 266],⟨areaIndex (5,7,9),true,(158259/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 0, 280, 41, 17, 274, 230],⟨areaIndex (4,7,9),true,(107741/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 5, 292],⟨areaIndex (0,1,3),true,(178229/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 6, 13],⟨areaIndex (0,2,3),true,(66781/200000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 303, 44],⟨areaIndex (0,2,9),true,(332619/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 13, 279],⟨areaIndex (0,3,5),true,(37747/100000)⟩⟩,
   .regular ⟨.polynomial 58,[307, 14, 277],⟨areaIndex (0,4,5),true,(4588/15625)⟩⟩, .regular ⟨.polynomial 17,[297, 9, 51],⟨areaIndex (1,3,4),true,(356519/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 15, 279],⟨areaIndex (1,4,5),true,(365187/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 292, 53],⟨areaIndex (2,3,4),true,(83023/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(83023/250000)⟩, ⟨areaIndex (1,4,5),true,(365187/1000000)⟩, ⟨areaIndex (1,3,4),true,(356519/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(4588/15625)⟩, ⟨areaIndex (0,3,5),true,(37747/100000)⟩, ⟨areaIndex (0,2,9),true,(332619/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(66781/200000)⟩, ⟨areaIndex (0,1,3),true,(178229/500000)⟩, ⟨areaIndex (4,7,9),true,(107741/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(158259/1000000)⟩, ⟨areaIndex (2,4,8),true,(17511/125000)⟩, ⟨areaIndex (1,4,8),true,(7871/62500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[10, 16, 281],⟨areaIndex (2,4,5),true,(361827/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 51, 10],⟨areaIndex (2,5,9),true,(444213/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(638173/1000000)⟩⟩, .regular ⟨.polynomial 47,[63],⟨areaIndex (2,5,9),false,(435571/500000)⟩⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [28, 46] ⟨areaIndex (4,5,9),true,(65691/500000)⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(4588/15625)⟩⟩,
   .regular ⟨.polynomial 23,[41],⟨areaIndex (3,4,5),false,(296781/1000000)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (2,4,5),false,(166977/250000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (2,3,4),false,(638173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[285, 29, 22, 30, 320, 19, 296],⟨areaIndex (4,7,8),true,(24887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[285, 60, 319, 31, 29, 10, 296],⟨areaIndex (3,4,7),true,(142849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[284, 292, 29, 322, 18, 13, 47],⟨areaIndex (1,3,8),true,(100729/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(100729/250000)⟩, ⟨areaIndex (3,4,7),true,(142849/1000000)⟩, ⟨areaIndex (4,7,8),true,(24887/250000)⟩,
   ⟨areaIndex (2,3,4),false,(638173/1000000)⟩, ⟨areaIndex (2,4,5),false,(166977/250000)⟩, ⟨areaIndex (3,4,5),false,(296781/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4588/15625)⟩, ⟨areaIndex (4,5,9),true,(65691/500000)⟩, ⟨areaIndex (2,5,9),false,(435571/500000)⟩,
   ⟨areaIndex (2,4,9),false,(638173/1000000)⟩, ⟨areaIndex (2,5,9),true,(444213/1000000)⟩, ⟨areaIndex (2,4,5),true,(361827/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[285, 293, 30, 323, 33, 305, 26],⟨areaIndex (2,7,8),true,(103577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[286, 294, 31, 324, 26, 2, 38],⟨areaIndex (3,7,8),true,(150739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[285, 39, 61, 314, 317, 309, 12],⟨areaIndex (2,7,9),true,(125987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 308, 35, 339, 22, 38],⟨areaIndex (0,1,7),true,(71117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 309, 36, 10, 20, 19],⟨areaIndex (0,5,7),true,(305849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 310, 37, 39, 53, 18],⟨areaIndex (1,5,7),true,(47573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 7, 311, 38, 58, 6, 29],⟨areaIndex (1,7,8),true,(145107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 312, 39, 258, 308],⟨areaIndex (3,5,7),false,(311021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 313, 40, 12, 13],⟨areaIndex (4,5,7),false,(25589/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[18, 29, 6, 314, 339, 26],⟨areaIndex (0,2,7),true,(114489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[19, 30, 7, 315, 18, 17],⟨areaIndex (5,7,9),false,(136569/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 301, 9, 307, 29, 17, 1],⟨areaIndex (0,2,8),true,(11919/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(11919/62500)⟩, ⟨areaIndex (5,7,9),false,(136569/250000)⟩, ⟨areaIndex (0,2,7),true,(114489/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(25589/50000)⟩, ⟨areaIndex (3,5,7),false,(311021/500000)⟩, ⟨areaIndex (1,7,8),true,(145107/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(47573/200000)⟩, ⟨areaIndex (0,5,7),true,(305849/1000000)⟩, ⟨areaIndex (0,1,7),true,(71117/500000)⟩,
   ⟨areaIndex (2,7,9),true,(125987/1000000)⟩, ⟨areaIndex (3,7,8),true,(150739/1000000)⟩, ⟨areaIndex (2,7,8),true,(103577/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 302, 10, 308, 332, 46, 329],⟨areaIndex (1,2,8),true,(19181/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 303, 11, 309, 61, 7],⟨areaIndex (1,5,8),true,(29359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 304, 12, 310, 61, 40],⟨areaIndex (2,5,8),true,(129101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 305, 17, 308, 30, 10],⟨areaIndex (0,5,8),true,(13617/125000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 306],⟨areaIndex (1,3,5),true,(744957/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 307],⟨areaIndex (2,3,5),true,(703427/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 43, 330],⟨areaIndex (0,1,3),true,(357681/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 44, 51],⟨areaIndex (0,2,3),true,(167219/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 341, 17],⟨areaIndex (0,2,9),true,(83369/250000)⟩⟩, .regular ⟨.polynomial 50,[48, 5, 317],⟨areaIndex (0,3,5),true,(189387/500000)⟩⟩,
   .regular ⟨.polynomial 51,[345, 6, 315],⟨areaIndex (0,4,5),true,(36867/125000)⟩⟩, .regular ⟨.polynomial 52,[335, 47, 24],⟨areaIndex (1,3,4),true,(178889/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(178889/500000)⟩, ⟨areaIndex (0,4,5),true,(36867/125000)⟩, ⟨areaIndex (0,3,5),true,(189387/500000)⟩,
   ⟨areaIndex (0,2,9),true,(83369/250000)⟩, ⟨areaIndex (0,2,3),true,(167219/500000)⟩, ⟨areaIndex (0,1,3),true,(357681/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703427/1000000)⟩, ⟨areaIndex (1,3,5),true,(744957/1000000)⟩, ⟨areaIndex (0,5,8),true,(13617/125000)⟩,
   ⟨areaIndex (2,5,8),true,(129101/1000000)⟩, ⟨areaIndex (1,5,8),true,(29359/200000)⟩, ⟨areaIndex (1,2,8),true,(19181/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[47, 10, 317],⟨areaIndex (1,4,5),true,(365731/1000000)⟩⟩, .regular ⟨.polynomial 29,[57, 330, 26],⟨areaIndex (2,3,4),true,(333351/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[48, 11, 319],⟨areaIndex (2,4,5),true,(362189/1000000)⟩⟩, .regular ⟨.polynomial 31,[323, 25, 317],⟨areaIndex (3,5,7),true,(336739/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[321, 30, 318],⟨areaIndex (4,5,7),true,(71387/250000)⟩⟩, .regular ⟨.polynomial 54,[10, 4, 362, 5, 312],⟨areaIndex (0,1,4),true,(165717/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[366, 12, 36, 350, 318],⟨areaIndex (1,2,5),true,(52653/500000)⟩⟩, .regular ⟨.polynomial 55,[361, 28, 10, 336, 40],⟨areaIndex (0,2,7),true,(57307/500000)⟩⟩,
   .regular ⟨.polynomial 34,[352, 4, 344, 14, 315],⟨areaIndex (2,3,7),true,(19539/200000)⟩⟩, .regular ⟨.polynomial 2,[363, 334, 10, 7, 37],⟨areaIndex (0,3,4),true,(48441/250000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 324, 29, 327, 25],⟨areaIndex (0,5,8),true,(109173/1000000)⟩⟩, .regular ⟨.polynomial 4,[18, 325, 29, 331, 27],⟨areaIndex (1,5,8),true,(146939/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(146939/1000000)⟩, ⟨areaIndex (0,5,8),true,(109173/1000000)⟩, ⟨areaIndex (0,3,4),true,(48441/250000)⟩,
   ⟨areaIndex (2,3,7),true,(19539/200000)⟩, ⟨areaIndex (0,2,7),true,(57307/500000)⟩, ⟨areaIndex (1,2,5),true,(52653/500000)⟩,
   ⟨areaIndex (0,1,4),true,(165717/1000000)⟩, ⟨areaIndex (4,5,7),true,(71387/250000)⟩, ⟨areaIndex (3,5,7),true,(336739/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(362189/1000000)⟩, ⟨areaIndex (2,3,4),true,(333351/1000000)⟩, ⟨areaIndex (1,4,5),true,(365731/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[18, 326, 62, 332, 28],⟨areaIndex (2,5,8),true,(32283/250000)⟩⟩, .regular ⟨.polynomial 57,[11, 2, 338, 25, 19, 360, 41],⟨areaIndex (0,3,8),true,(178987/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 350, 9, 358, 343, 21, 322],⟨areaIndex (2,5,7),true,(160613/1000000)⟩⟩, .regular ⟨.polynomial 39,[334, 45, 360, 21, 364, 0, 47],⟨areaIndex (0,3,7),true,(30897/250000)⟩⟩,
   .regular ⟨.polynomial 40,[360, 11, 23, 345, 9, 41, 291],⟨areaIndex (1,4,7),true,(15281/125000)⟩⟩, .regular ⟨.polynomial 12,[22, 334, 24, 364, 374, 340, 327],⟨areaIndex (1,4,8),true,(126337/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 335, 24, 365, 48, 341, 328],⟨areaIndex (2,4,8),true,(140693/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 364, 21, 40, 49, 338, 331],⟨areaIndex (5,7,9),true,(159501/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 0, 345, 41, 17, 339, 295],⟨areaIndex (4,7,9),true,(108677/1000000)⟩⟩, .regular ⟨.polynomial 14,[41, 5, 357],⟨areaIndex (0,1,3),true,(179411/500000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 6, 13],⟨areaIndex (0,2,3),true,(335897/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 368, 44],⟨areaIndex (0,2,9),true,(333601/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(333601/1000000)⟩, ⟨areaIndex (0,2,3),true,(335897/1000000)⟩, ⟨areaIndex (0,1,3),true,(179411/500000)⟩,
   ⟨areaIndex (4,7,9),true,(108677/1000000)⟩, ⟨areaIndex (5,7,9),true,(159501/1000000)⟩, ⟨areaIndex (2,4,8),true,(140693/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(126337/1000000)⟩, ⟨areaIndex (1,4,7),true,(15281/125000)⟩, ⟨areaIndex (0,3,7),true,(30897/250000)⟩,
   ⟨areaIndex (2,5,7),true,(160613/1000000)⟩, ⟨areaIndex (0,3,8),true,(178987/1000000)⟩, ⟨areaIndex (2,5,8),true,(32283/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 16,[10, 13, 344],⟨areaIndex (0,3,5),true,(9529/25000)⟩⟩, .regular ⟨.polynomial 58,[372, 14, 342],⟨areaIndex (0,4,5),true,(295173/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[362, 9, 51],⟨areaIndex (1,3,4),true,(358097/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 15, 344],⟨areaIndex (1,4,5),true,(91569/250000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 357, 53],⟨areaIndex (2,3,4),true,(41693/125000)⟩⟩, .regular ⟨.polynomial 46,[10, 16, 346],⟨areaIndex (2,4,5),true,(14513/40000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 51, 10],⟨areaIndex (2,5,9),true,(446101/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(25487/40000)⟩⟩,
   .regular ⟨.polynomial 47,[63],⟨areaIndex (2,5,9),false,(434309/500000)⟩⟩, .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [28, 46] ⟨areaIndex (4,5,9),true,(133067/1000000)⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(295173/1000000)⟩⟩, .regular ⟨.polynomial 23,[41],⟨areaIndex (3,4,5),false,(296573/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(296573/1000000)⟩, ⟨areaIndex (0,2,5),true,(295173/1000000)⟩, ⟨areaIndex (4,5,9),true,(133067/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(434309/500000)⟩, ⟨areaIndex (2,4,9),false,(25487/40000)⟩, ⟨areaIndex (2,5,9),true,(446101/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(14513/40000)⟩, ⟨areaIndex (2,3,4),true,(41693/125000)⟩, ⟨areaIndex (1,4,5),true,(91569/250000)⟩,
   ⟨areaIndex (1,3,4),true,(358097/1000000)⟩, ⟨areaIndex (0,4,5),true,(295173/1000000)⟩, ⟨areaIndex (0,3,5),true,(9529/25000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[7],⟨areaIndex (2,4,5),false,(83307/125000)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (2,3,4),false,(25487/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[350, 29, 22, 30, 385, 19, 361],⟨areaIndex (4,7,8),true,(99693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[350, 60, 384, 31, 29, 10, 361],⟨areaIndex (3,4,7),true,(71763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[349, 357, 29, 387, 18, 13, 47],⟨areaIndex (1,3,8),true,(50569/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[350, 358, 30, 388, 33, 370, 26],⟨areaIndex (2,7,8),true,(51847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[351, 359, 31, 389, 26, 2, 38],⟨areaIndex (3,7,8),true,(151941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[350, 39, 61, 379, 382, 374, 12],⟨areaIndex (2,7,9),true,(31541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 373, 35, 404, 22, 38],⟨areaIndex (0,1,7),true,(142947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 374, 36, 10, 20, 19],⟨areaIndex (0,5,7),true,(307723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 375, 37, 39, 53, 18],⟨areaIndex (1,5,7),true,(5967/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 7, 376, 38, 58, 6, 29],⟨areaIndex (1,7,8),true,(7281/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(7281/50000)⟩, ⟨areaIndex (1,5,7),true,(5967/25000)⟩, ⟨areaIndex (0,5,7),true,(307723/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(142947/1000000)⟩, ⟨areaIndex (2,7,9),true,(31541/250000)⟩, ⟨areaIndex (3,7,8),true,(151941/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(51847/500000)⟩, ⟨areaIndex (1,3,8),true,(50569/125000)⟩, ⟨areaIndex (3,4,7),true,(71763/500000)⟩,
   ⟨areaIndex (4,7,8),true,(99693/1000000)⟩, ⟨areaIndex (2,3,4),false,(25487/40000)⟩, ⟨areaIndex (2,4,5),false,(83307/125000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 377, 39, 323, 373],⟨areaIndex (3,5,7),false,(155323/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 378, 40, 12, 13],⟨areaIndex (4,5,7),false,(102057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[18, 29, 6, 379, 404, 26],⟨areaIndex (0,2,7),true,(14363/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[19, 30, 7, 380, 18, 17],⟨areaIndex (5,7,9),false,(543499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 366, 9, 372, 29, 17, 1],⟨areaIndex (0,2,8),true,(192069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 367, 10, 373, 397, 46, 394],⟨areaIndex (1,2,8),true,(96009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 368, 11, 374, 61, 7],⟨areaIndex (1,5,8),true,(73619/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 369, 12, 375, 61, 40],⟨areaIndex (2,5,8),true,(16167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 370, 17, 373, 30, 10],⟨areaIndex (0,5,8),true,(54939/500000)⟩⟩, .regular ⟨.polynomial 24,[9, 371],⟨areaIndex (1,3,5),true,(74547/100000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 372],⟨areaIndex (2,3,5),true,(87943/125000)⟩⟩, .regular ⟨.polynomial 26,[14, 43, 395],⟨areaIndex (0,1,3),true,(71907/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(71907/200000)⟩, ⟨areaIndex (2,3,5),true,(87943/125000)⟩, ⟨areaIndex (1,3,5),true,(74547/100000)⟩,
   ⟨areaIndex (0,5,8),true,(54939/500000)⟩, ⟨areaIndex (2,5,8),true,(16167/125000)⟩, ⟨areaIndex (1,5,8),true,(73619/500000)⟩,
   ⟨areaIndex (1,2,8),true,(96009/1000000)⟩, ⟨areaIndex (0,2,8),true,(192069/1000000)⟩, ⟨areaIndex (5,7,9),false,(543499/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(14363/125000)⟩, ⟨areaIndex (4,5,7),false,(102057/200000)⟩, ⟨areaIndex (3,5,7),false,(155323/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 28,[9, 44, 51],⟨areaIndex (0,2,3),true,(336187/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 406, 17],⟨areaIndex (0,2,9),true,(83517/250000)⟩⟩,
   .regular ⟨.polynomial 50,[48, 5, 382],⟨areaIndex (0,3,5),true,(76373/200000)⟩⟩, .regular ⟨.polynomial 51,[410, 6, 380],⟨areaIndex (0,4,5),true,(147939/500000)⟩⟩,
   .regular ⟨.polynomial 52,[400, 47, 24],⟨areaIndex (1,3,4),true,(179387/500000)⟩⟩, .regular ⟨.polynomial 53,[47, 10, 382],⟨areaIndex (1,4,5),true,(14663/40000)⟩⟩,
   .regular ⟨.polynomial 29,[57, 395, 26],⟨areaIndex (2,3,4),true,(334221/1000000)⟩⟩, .regular ⟨.polynomial 30,[48, 11, 384],⟨areaIndex (2,4,5),true,(363029/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[388, 25, 382],⟨areaIndex (3,5,7),true,(337941/1000000)⟩⟩, .regular ⟨.polynomial 32,[386, 30, 383],⟨areaIndex (4,5,7),true,(285693/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 4, 427, 5, 377],⟨areaIndex (0,1,4),true,(83401/500000)⟩⟩, .regular ⟨.polynomial 33,[431, 12, 36, 415, 383],⟨areaIndex (1,2,5),true,(52741/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(52741/500000)⟩, ⟨areaIndex (0,1,4),true,(83401/500000)⟩, ⟨areaIndex (4,5,7),true,(285693/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(337941/1000000)⟩, ⟨areaIndex (2,4,5),true,(363029/1000000)⟩, ⟨areaIndex (2,3,4),true,(334221/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(14663/40000)⟩, ⟨areaIndex (1,3,4),true,(179387/500000)⟩, ⟨areaIndex (0,4,5),true,(147939/500000)⟩,
   ⟨areaIndex (0,3,5),true,(76373/200000)⟩, ⟨areaIndex (0,2,9),true,(83517/250000)⟩, ⟨areaIndex (0,2,3),true,(336187/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 55,[426, 28, 10, 401, 40],⟨areaIndex (0,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.polynomial 34,[417, 4, 409, 14, 380],⟨areaIndex (2,3,7),true,(97819/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[428, 399, 10, 7, 37],⟨areaIndex (0,3,4),true,(195043/1000000)⟩⟩, .regular ⟨.polynomial 56,[11, 389, 29, 392, 25],⟨areaIndex (0,5,8),true,(55003/500000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 390, 29, 396, 27],⟨areaIndex (1,5,8),true,(29463/200000)⟩⟩, .regular ⟨.polynomial 36,[18, 391, 62, 397, 28],⟨areaIndex (2,5,8),true,(129353/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 2, 403, 25, 19, 425, 41],⟨areaIndex (0,3,8),true,(11259/62500)⟩⟩, .regular ⟨.polynomial 6,[11, 415, 9, 423, 408, 21, 387],⟨areaIndex (2,5,7),true,(80393/500000)⟩⟩,
   .regular ⟨.polynomial 39,[399, 45, 425, 21, 429, 0, 47],⟨areaIndex (0,3,7),true,(7759/62500)⟩⟩, .regular ⟨.polynomial 40,[425, 11, 23, 410, 9, 41, 356],⟨areaIndex (1,4,7),true,(61211/500000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 399, 24, 429, 439, 405, 392],⟨areaIndex (1,4,8),true,(126587/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 400, 24, 430, 48, 406, 393],⟨areaIndex (2,4,8),true,(141053/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(141053/1000000)⟩, ⟨areaIndex (1,4,8),true,(126587/1000000)⟩, ⟨areaIndex (1,4,7),true,(61211/500000)⟩,
   ⟨areaIndex (0,3,7),true,(7759/62500)⟩, ⟨areaIndex (2,5,7),true,(80393/500000)⟩, ⟨areaIndex (0,3,8),true,(11259/62500)⟩,
   ⟨areaIndex (2,5,8),true,(129353/1000000)⟩, ⟨areaIndex (1,5,8),true,(29463/200000)⟩, ⟨areaIndex (0,5,8),true,(55003/500000)⟩,
   ⟨areaIndex (0,3,4),true,(195043/1000000)⟩, ⟨areaIndex (2,3,7),true,(97819/1000000)⟩, ⟨areaIndex (0,2,7),true,(114973/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 42,[25, 429, 21, 40, 49, 403, 396],⟨areaIndex (5,7,9),true,(40049/250000)⟩⟩, .regular ⟨.polynomial 43,[18, 0, 410, 41, 17, 404, 360],⟨areaIndex (4,7,9),true,(10919/100000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 5, 422],⟨areaIndex (0,1,3),true,(360091/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 6, 13],⟨areaIndex (0,2,3),true,(42117/125000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 433, 44],⟨areaIndex (0,2,9),true,(334137/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 13, 409],⟨areaIndex (0,3,5),true,(7663/20000)⟩⟩,
   .regular ⟨.polynomial 58,[437, 14, 407],⟨areaIndex (0,4,5),true,(148003/500000)⟩⟩, .regular ⟨.polynomial 17,[427, 9, 51],⟨areaIndex (1,3,4),true,(89737/250000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 15, 409],⟨areaIndex (1,4,5),true,(183451/500000)⟩⟩, .regular ⟨.polynomial 45,[19, 422, 53],⟨areaIndex (2,3,4),true,(66869/200000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 16, 411],⟨areaIndex (2,4,5),true,(181703/500000)⟩⟩, .regular ⟨.polynomial 19,[15, 51, 10],⟨areaIndex (2,5,9),true,(223573/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(223573/500000)⟩, ⟨areaIndex (2,4,5),true,(181703/500000)⟩, ⟨areaIndex (2,3,4),true,(66869/200000)⟩,
   ⟨areaIndex (1,4,5),true,(183451/500000)⟩, ⟨areaIndex (1,3,4),true,(89737/250000)⟩, ⟨areaIndex (0,4,5),true,(148003/500000)⟩,
   ⟨areaIndex (0,3,5),true,(7663/20000)⟩, ⟨areaIndex (0,2,9),true,(334137/1000000)⟩, ⟨areaIndex (0,2,3),true,(42117/125000)⟩,
   ⟨areaIndex (0,1,3),true,(360091/1000000)⟩, ⟨areaIndex (4,7,9),true,(10919/100000)⟩, ⟨areaIndex (5,7,9),true,(40049/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(318297/500000)⟩⟩, .regular ⟨.polynomial 47,[63],⟨areaIndex (2,5,9),false,(866933/1000000)⟩⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [28, 46] ⟨areaIndex (4,5,9),true,(13391/100000)⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(148003/500000)⟩⟩,
   .regular ⟨.polynomial 23,[41],⟨areaIndex (3,4,5),false,(37057/125000)⟩⟩, .regular ⟨.polynomial 48,[7],⟨areaIndex (2,4,5),false,(133131/200000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (2,3,4),false,(318297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[415, 29, 22, 30, 450, 19, 426],⟨areaIndex (4,7,8),true,(49887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[415, 60, 449, 31, 29, 10, 426],⟨areaIndex (3,4,7),true,(35973/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[414, 422, 29, 452, 18, 13, 47],⟨areaIndex (1,3,8),true,(405413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[415, 423, 30, 453, 33, 435, 26],⟨areaIndex (2,7,8),true,(51879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[416, 424, 31, 454, 26, 2, 38],⟨areaIndex (3,7,8),true,(152569/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(152569/1000000)⟩, ⟨areaIndex (2,7,8),true,(51879/500000)⟩, ⟨areaIndex (1,3,8),true,(405413/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35973/250000)⟩, ⟨areaIndex (4,7,8),true,(49887/500000)⟩, ⟨areaIndex (2,3,4),false,(318297/500000)⟩,
   ⟨areaIndex (2,4,5),false,(133131/200000)⟩, ⟨areaIndex (3,4,5),false,(37057/125000)⟩, ⟨areaIndex (0,2,5),true,(148003/500000)⟩,
   ⟨areaIndex (4,5,9),true,(13391/100000)⟩, ⟨areaIndex (2,5,9),false,(866933/1000000)⟩, ⟨areaIndex (2,4,9),false,(318297/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[415, 39, 61, 444, 447, 439, 12],⟨areaIndex (2,7,9),true,(63131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 438, 35, 469, 22, 38],⟨areaIndex (0,1,7),true,(143359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 439, 36, 10, 20, 19],⟨areaIndex (0,5,7),true,(4824/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 440, 37, 39, 53, 18],⟨areaIndex (1,5,7),true,(239147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 7, 441, 38, 58, 6, 29],⟨areaIndex (1,7,8),true,(36477/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 442, 39, 388, 438],⟨areaIndex (3,5,7),false,(620837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 443, 40, 12, 13],⟨areaIndex (4,5,7),false,(101887/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[18, 29, 6, 444, 469, 26],⟨areaIndex (0,2,7),true,(115139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[19, 30, 7, 445, 18, 17],⟨areaIndex (5,7,9),false,(33861/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 431, 9, 437, 29, 17, 1],⟨areaIndex (0,2,8),true,(192811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 432, 10, 438, 462, 46, 459],⟨areaIndex (1,2,8),true,(96067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 433, 11, 439, 61, 7],⟨areaIndex (1,5,8),true,(147493/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(147493/1000000)⟩, ⟨areaIndex (1,2,8),true,(96067/1000000)⟩, ⟨areaIndex (0,2,8),true,(192811/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(33861/62500)⟩, ⟨areaIndex (0,2,7),true,(115139/1000000)⟩, ⟨areaIndex (4,5,7),false,(101887/200000)⟩,
   ⟨areaIndex (3,5,7),false,(620837/1000000)⟩, ⟨areaIndex (1,7,8),true,(36477/250000)⟩, ⟨areaIndex (1,5,7),true,(239147/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(4824/15625)⟩, ⟨areaIndex (0,1,7),true,(143359/1000000)⟩, ⟨areaIndex (2,7,9),true,(63131/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 434, 12, 440, 61, 40],⟨areaIndex (2,5,8),true,(64737/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 435, 17, 438, 30, 10],⟨areaIndex (0,5,8),true,(55199/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 436],⟨areaIndex (1,3,5),true,(372879/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 437],⟨areaIndex (2,3,5),true,(87951/125000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 43, 460],⟨areaIndex (0,1,3),true,(360503/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 44, 51],⟨areaIndex (0,2,3),true,(168551/500000)⟩⟩,
   .regular ⟨.polynomial 50,[47, 4, 446],⟨areaIndex (0,3,5),true,(191771/500000)⟩⟩, .regular ⟨.polynomial 51,[474, 5, 444],⟨areaIndex (0,4,5),true,(148199/500000)⟩⟩,
   .regular ⟨.polynomial 52,[464, 46, 23],⟨areaIndex (1,3,4),true,(179657/500000)⟩⟩, .regular ⟨.polynomial 53,[46, 9, 446],⟨areaIndex (1,4,5),true,(9177/25000)⟩⟩,
   .regular ⟨.polynomial 29,[56, 459, 25],⟨areaIndex (2,3,4),true,(334711/1000000)⟩⟩, .regular ⟨.polynomial 30,[47, 10, 448],⟨areaIndex (2,4,5),true,(363527/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(363527/1000000)⟩, ⟨areaIndex (2,3,4),true,(334711/1000000)⟩, ⟨areaIndex (1,4,5),true,(9177/25000)⟩,
   ⟨areaIndex (1,3,4),true,(179657/500000)⟩, ⟨areaIndex (0,4,5),true,(148199/500000)⟩, ⟨areaIndex (0,3,5),true,(191771/500000)⟩,
   ⟨areaIndex (0,2,3),true,(168551/500000)⟩, ⟨areaIndex (0,1,3),true,(360503/1000000)⟩, ⟨areaIndex (2,3,5),true,(87951/125000)⟩,
   ⟨areaIndex (1,3,5),true,(372879/500000)⟩, ⟨areaIndex (0,5,8),true,(55199/500000)⟩, ⟨areaIndex (2,5,8),true,(64737/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 31,[452, 24, 446],⟨areaIndex (3,5,7),true,(338569/1000000)⟩⟩, .regular ⟨.polynomial 32,[450, 29, 447],⟨areaIndex (4,5,7),true,(142887/500000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 4, 491, 5, 441],⟨areaIndex (0,1,4),true,(33479/200000)⟩⟩, .regular ⟨.polynomial 33,[495, 11, 35, 479, 447],⟨areaIndex (1,2,5),true,(13197/125000)⟩⟩,
   .regular ⟨.polynomial 34,[480, 3, 472, 12, 443],⟨areaIndex (2,3,7),true,(24471/250000)⟩⟩, .regular ⟨.polynomial 2,[491, 462, 9, 6, 35],⟨areaIndex (0,3,4),true,(195757/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 452, 27, 455, 23],⟨areaIndex (0,5,8),true,(11047/100000)⟩⟩, .regular ⟨.polynomial 4,[16, 453, 27, 459, 25],⟨areaIndex (1,5,8),true,(9221/62500)⟩⟩,
   .regular ⟨.polynomial 36,[16, 454, 60, 460, 26],⟨areaIndex (2,5,8),true,(32371/250000)⟩⟩, .regular ⟨.polynomial 57,[10, 2, 466, 23, 17, 488, 39],⟨areaIndex (0,3,8),true,(45197/250000)⟩⟩,
   .regular ⟨.polynomial 60,[42, 478, 62, 17, 31, 486, 449],⟨areaIndex (0,2,7),true,(57669/500000)⟩⟩, .regular ⟨.polynomial 6,[11, 479, 9, 487, 472, 20, 451],⟨areaIndex (2,5,7),true,(80443/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(80443/500000)⟩, ⟨areaIndex (0,2,7),true,(57669/500000)⟩, ⟨areaIndex (0,3,8),true,(45197/250000)⟩,
   ⟨areaIndex (2,5,8),true,(32371/250000)⟩, ⟨areaIndex (1,5,8),true,(9221/62500)⟩, ⟨areaIndex (0,5,8),true,(11047/100000)⟩,
   ⟨areaIndex (0,3,4),true,(195757/1000000)⟩, ⟨areaIndex (2,3,7),true,(24471/250000)⟩, ⟨areaIndex (1,2,5),true,(13197/125000)⟩,
   ⟨areaIndex (0,1,4),true,(33479/200000)⟩, ⟨areaIndex (4,5,7),true,(142887/500000)⟩, ⟨areaIndex (3,5,7),true,(338569/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 39,[463, 44, 489, 20, 493, 0, 46],⟨areaIndex (0,3,7),true,(31123/250000)⟩⟩, .regular ⟨.polynomial 40,[489, 11, 22, 474, 9, 40, 420],⟨areaIndex (1,4,7),true,(61259/500000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 463, 23, 493, 503, 469, 456],⟨areaIndex (1,4,8),true,(396/3125)⟩⟩, .regular ⟨.polynomial 41,[21, 464, 23, 494, 47, 470, 457],⟨areaIndex (2,4,8),true,(35311/250000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 493, 21, 39, 48, 467, 460],⟨areaIndex (5,7,9),true,(160573/1000000)⟩⟩, .regular ⟨.polynomial 14,[39, 4, 485],⟨areaIndex (0,1,3),true,(360851/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 5, 13],⟨areaIndex (0,2,3),true,(168857/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 12, 471],⟨areaIndex (0,3,5),true,(192129/500000)⟩⟩,
   .regular ⟨.polynomial 58,[499, 13, 469],⟨areaIndex (0,4,5),true,(29647/100000)⟩⟩, .regular ⟨.polynomial 17,[489, 7, 48],⟨areaIndex (1,3,4),true,(35941/100000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 14, 471],⟨areaIndex (1,4,5),true,(45907/125000)⟩⟩, .regular ⟨.polynomial 45,[18, 484, 50],⟨areaIndex (2,3,4),true,(41847/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(41847/125000)⟩, ⟨areaIndex (1,4,5),true,(45907/125000)⟩, ⟨areaIndex (1,3,4),true,(35941/100000)⟩,
   ⟨areaIndex (0,4,5),true,(29647/100000)⟩, ⟨areaIndex (0,3,5),true,(192129/500000)⟩, ⟨areaIndex (0,2,3),true,(168857/500000)⟩,
   ⟨areaIndex (0,1,3),true,(360851/1000000)⟩, ⟨areaIndex (5,7,9),true,(160573/1000000)⟩, ⟨areaIndex (2,4,8),true,(35311/250000)⟩,
   ⟨areaIndex (1,4,8),true,(396/3125)⟩, ⟨areaIndex (1,4,7),true,(61259/500000)⟩, ⟨areaIndex (0,3,7),true,(31123/250000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 46,[8, 15, 473],⟨areaIndex (2,4,5),true,(22733/62500)⟩⟩, .regular ⟨.polynomial 19,[13, 48, 8],⟨areaIndex (2,5,9),true,(447721/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[59],⟨areaIndex (2,5,9),false,(86609/100000)⟩⟩, .support 21 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [25, 42] ⟨areaIndex (4,5,9),true,(134429/1000000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(29647/100000)⟩⟩, .regular ⟨.polynomial 23,[37],⟨areaIndex (3,4,5),false,(37049/125000)⟩⟩,
   .regular ⟨.polynomial 48,[6],⟨areaIndex (2,4,5),false,(83153/125000)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (2,3,4),false,(39767/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[476, 27, 19, 21, 511, 16, 487],⟨areaIndex (4,7,8),true,(4991/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[476, 56, 510, 22, 27, 9, 487],⟨areaIndex (3,4,7),true,(72047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[475, 483, 27, 513, 16, 12, 43],⟨areaIndex (1,3,8),true,(40589/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[476, 484, 28, 514, 24, 496, 23],⟨areaIndex (2,7,8),true,(51907/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(51907/500000)⟩, ⟨areaIndex (1,3,8),true,(40589/100000)⟩, ⟨areaIndex (3,4,7),true,(72047/500000)⟩,
   ⟨areaIndex (4,7,8),true,(4991/50000)⟩, ⟨areaIndex (2,3,4),false,(39767/62500)⟩, ⟨areaIndex (2,4,5),false,(83153/125000)⟩,
   ⟨areaIndex (3,4,5),false,(37049/125000)⟩, ⟨areaIndex (0,2,5),true,(29647/100000)⟩, ⟨areaIndex (4,5,9),true,(134429/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(86609/100000)⟩, ⟨areaIndex (2,5,9),true,(447721/1000000)⟩, ⟨areaIndex (2,4,5),true,(22733/62500)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[477, 485, 29, 515, 23, 2, 35],⟨areaIndex (3,7,8),true,(152941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[476, 36, 57, 505, 508, 500, 11],⟨areaIndex (2,7,9),true,(31579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 499, 33, 530, 20, 35],⟨areaIndex (0,1,7),true,(28719/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 500, 34, 10, 19, 18],⟨areaIndex (0,5,7),true,(309301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 501, 35, 36, 49, 17],⟨areaIndex (1,5,7),true,(59851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 7, 502, 36, 54, 6, 26],⟨areaIndex (1,7,8),true,(146067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 503, 37, 449, 499],⟨areaIndex (3,5,7),false,(62059/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 9, 504, 38, 12, 13],⟨areaIndex (4,5,7),false,(508977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 490, 7, 496, 25, 15, 33],⟨areaIndex (0,2,8),true,(193301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 491, 8, 497, 521, 41, 518],⟨areaIndex (1,2,8),true,(96099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 492, 9, 498, 55, 5],⟨areaIndex (1,5,8),true,(147633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 493, 10, 499, 55, 35],⟨areaIndex (2,5,8),true,(2591/20000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(2591/20000)⟩, ⟨areaIndex (1,5,8),true,(147633/1000000)⟩, ⟨areaIndex (1,2,8),true,(96099/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(193301/1000000)⟩, ⟨areaIndex (4,5,7),false,(508977/1000000)⟩, ⟨areaIndex (3,5,7),false,(62059/100000)⟩,
   ⟨areaIndex (1,7,8),true,(146067/1000000)⟩, ⟨areaIndex (1,5,7),true,(59851/250000)⟩, ⟨areaIndex (0,5,7),true,(309301/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28719/200000)⟩, ⟨areaIndex (2,7,9),true,(31579/250000)⟩, ⟨areaIndex (3,7,8),true,(152941/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 494, 15, 497, 27, 8],⟨areaIndex (0,5,8),true,(55343/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 495],⟨areaIndex (1,3,5),true,(745917/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 496],⟨areaIndex (2,3,5),true,(43979/62500)⟩⟩, .regular ⟨.polynomial 26,[12, 38, 519],⟨areaIndex (0,1,3),true,(361087/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 3, 504],⟨areaIndex (0,3,5),true,(192237/500000)⟩⟩, .regular ⟨.polynomial 51,[532, 4, 502],⟨areaIndex (0,4,5),true,(148343/500000)⟩⟩,
   .regular ⟨.polynomial 52,[522, 40, 20],⟨areaIndex (1,3,4),true,(89903/250000)⟩⟩, .regular ⟨.polynomial 53,[40, 8, 504],⟨areaIndex (1,4,5),true,(367353/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[51, 517, 22],⟨areaIndex (2,3,4),true,(167489/500000)⟩⟩, .regular ⟨.polynomial 30,[41, 9, 506],⟨areaIndex (2,4,5),true,(181897/500000)⟩⟩,
   .regular ⟨.polynomial 31,[510, 21, 504],⟨areaIndex (3,5,7),true,(338941/1000000)⟩⟩, .regular ⟨.polynomial 32,[508, 26, 505],⟨areaIndex (4,5,7),true,(14291/50000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(14291/50000)⟩, ⟨areaIndex (3,5,7),true,(338941/1000000)⟩, ⟨areaIndex (2,4,5),true,(181897/500000)⟩,
   ⟨areaIndex (2,3,4),true,(167489/500000)⟩, ⟨areaIndex (1,4,5),true,(367353/1000000)⟩, ⟨areaIndex (1,3,4),true,(89903/250000)⟩,
   ⟨areaIndex (0,4,5),true,(148343/500000)⟩, ⟨areaIndex (0,3,5),true,(192237/500000)⟩, ⟨areaIndex (0,1,3),true,(361087/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(43979/62500)⟩, ⟨areaIndex (1,3,5),true,(745917/1000000)⟩, ⟨areaIndex (0,5,8),true,(55343/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 54,[8, 4, 549, 5, 499],⟨areaIndex (0,1,4),true,(167739/1000000)⟩⟩, .regular ⟨.polynomial 33,[553, 10, 32, 537, 505],⟨areaIndex (1,2,5),true,(105631/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[538, 3, 530, 11, 501],⟨areaIndex (2,3,7),true,(24481/250000)⟩⟩, .regular ⟨.polynomial 2,[549, 520, 9, 6, 32],⟨areaIndex (0,3,4),true,(49037/250000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 510, 24, 513, 20],⟨areaIndex (0,5,8),true,(4429/40000)⟩⟩, .regular ⟨.polynomial 36,[14, 511, 53, 517, 22],⟨areaIndex (2,5,8),true,(129559/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 1, 523, 21, 15, 545, 35],⟨areaIndex (0,3,8),true,(90577/500000)⟩⟩, .regular ⟨.polynomial 60,[38, 535, 55, 15, 27, 543, 506],⟨areaIndex (0,2,7),true,(57783/500000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 536, 8, 544, 529, 18, 508],⟨areaIndex (2,5,7),true,(8047/50000)⟩⟩, .regular ⟨.polynomial 39,[520, 40, 546, 18, 550, 0, 42],⟨areaIndex (0,3,7),true,(4987/40000)⟩⟩,
   .regular ⟨.polynomial 40,[546, 10, 20, 531, 8, 36, 477],⟨areaIndex (1,4,7),true,(122571/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 520, 21, 550, 560, 526, 513],⟨areaIndex (1,4,8),true,(63399/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(63399/500000)⟩, ⟨areaIndex (1,4,7),true,(122571/1000000)⟩, ⟨areaIndex (0,3,7),true,(4987/40000)⟩,
   ⟨areaIndex (2,5,7),true,(8047/50000)⟩, ⟨areaIndex (0,2,7),true,(57783/500000)⟩, ⟨areaIndex (0,3,8),true,(90577/500000)⟩,
   ⟨areaIndex (2,5,8),true,(129559/1000000)⟩, ⟨areaIndex (0,5,8),true,(4429/40000)⟩, ⟨areaIndex (0,3,4),true,(49037/250000)⟩,
   ⟨areaIndex (2,3,7),true,(24481/250000)⟩, ⟨areaIndex (1,2,5),true,(105631/1000000)⟩, ⟨areaIndex (0,1,4),true,(167739/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 41,[53, 521, 21, 551, 43, 527, 514],⟨areaIndex (2,4,8),true,(35341/250000)⟩⟩, .regular ⟨.polynomial 42,[22, 550, 20, 35, 44, 524, 517],⟨areaIndex (5,7,9),true,(32157/200000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 4, 542],⟨areaIndex (0,1,3),true,(36127/100000)⟩⟩, .regular ⟨.polynomial 59,[7, 5, 12],⟨areaIndex (0,2,3),true,(67633/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 11, 528],⟨areaIndex (0,3,5),true,(384879/1000000)⟩⟩, .regular ⟨.polynomial 58,[556, 12, 526],⟨areaIndex (0,4,5),true,(11869/40000)⟩⟩,
   .regular ⟨.polynomial 17,[546, 7, 44],⟨areaIndex (1,3,4),true,(71933/200000)⟩⟩, .regular ⟨.polynomial 45,[16, 540, 45],⟨areaIndex (2,3,4),true,(167509/500000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 14, 529],⟨areaIndex (2,4,5),true,(363923/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 43, 7],⟨areaIndex (2,5,9),true,(448041/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[54],⟨areaIndex (2,5,9),false,(865571/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (0,2,5),true,(11869/40000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(11869/40000)⟩, ⟨areaIndex (2,5,9),false,(865571/1000000)⟩, ⟨areaIndex (2,5,9),true,(448041/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(363923/1000000)⟩, ⟨areaIndex (2,3,4),true,(167509/500000)⟩, ⟨areaIndex (1,3,4),true,(71933/200000)⟩,
   ⟨areaIndex (0,4,5),true,(11869/40000)⟩, ⟨areaIndex (0,3,5),true,(384879/1000000)⟩, ⟨areaIndex (0,2,3),true,(67633/200000)⟩,
   ⟨areaIndex (0,1,3),true,(36127/100000)⟩, ⟨areaIndex (5,7,9),true,(32157/200000)⟩, ⟨areaIndex (2,4,8),true,(35341/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(18521/62500)⟩⟩, .regular ⟨.polynomial 48,[5],⟨areaIndex (2,4,5),false,(332491/500000)⟩⟩,
   .regular ⟨.polynomial 48,[5],⟨areaIndex (2,3,4),false,(636077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[531, 24, 17, 19, 566, 14, 542],⟨areaIndex (4,7,8),true,(99847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[531, 50, 565, 20, 24, 8, 542],⟨areaIndex (3,4,7),true,(28841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[530, 538, 24, 568, 14, 10, 39],⟨areaIndex (1,3,8),true,(406153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[531, 539, 25, 569, 22, 551, 21],⟨areaIndex (2,7,8),true,(12981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[532, 540, 26, 570, 21, 2, 32],⟨areaIndex (3,7,8),true,(153143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[531, 33, 51, 560, 563, 555, 10],⟨areaIndex (2,7,9),true,(63173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 554, 30, 585, 18, 32],⟨areaIndex (0,1,7),true,(143729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 5, 555, 31, 10, 17, 16],⟨areaIndex (0,5,7),true,(309613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 6, 556, 32, 49, 5, 23],⟨areaIndex (1,7,8),true,(146157/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(146157/1000000)⟩, ⟨areaIndex (0,5,7),true,(309613/1000000)⟩, ⟨areaIndex (0,1,7),true,(143729/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(63173/500000)⟩, ⟨areaIndex (3,7,8),true,(153143/1000000)⟩, ⟨areaIndex (2,7,8),true,(12981/125000)⟩,
   ⟨areaIndex (1,3,8),true,(406153/1000000)⟩, ⟨areaIndex (3,4,7),true,(28841/200000)⟩, ⟨areaIndex (4,7,8),true,(99847/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(636077/1000000)⟩, ⟨areaIndex (2,4,5),false,(332491/500000)⟩, ⟨areaIndex (3,4,5),false,(18521/62500)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 557, 33, 503, 553],⟨areaIndex (3,5,7),false,(620439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 8, 558, 34, 11, 12],⟨areaIndex (4,5,7),false,(508709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 544, 6, 550, 22, 14, 30],⟨areaIndex (0,2,8),true,(193647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 545, 7, 551, 48, 30],⟨areaIndex (2,5,8),true,(64799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 546, 12, 549, 22, 5],⟨areaIndex (0,5,8),true,(1732/15625)⟩⟩, .regular ⟨.polynomial 24,[5, 547],⟨areaIndex (1,3,5),true,(746007/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 548],⟨areaIndex (2,3,5),true,(351849/500000)⟩⟩, .regular ⟨.polynomial 26,[9, 33, 571],⟨areaIndex (0,1,3),true,(90351/250000)⟩⟩,
   .regular ⟨.polynomial 50,[37, 3, 556],⟨areaIndex (0,3,5),true,(192501/500000)⟩⟩, .regular ⟨.polynomial 51,[584, 4, 554],⟨areaIndex (0,4,5),true,(18553/62500)⟩⟩,
   .regular ⟨.polynomial 29,[43, 567, 17],⟨areaIndex (2,3,4),true,(335129/1000000)⟩⟩, .regular ⟨.polynomial 30,[34, 7, 556],⟨areaIndex (2,4,5),true,(181981/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(181981/500000)⟩, ⟨areaIndex (2,3,4),true,(335129/1000000)⟩, ⟨areaIndex (0,4,5),true,(18553/62500)⟩,
   ⟨areaIndex (0,3,5),true,(192501/500000)⟩, ⟨areaIndex (0,1,3),true,(90351/250000)⟩, ⟨areaIndex (2,3,5),true,(351849/500000)⟩,
   ⟨areaIndex (1,3,5),true,(746007/1000000)⟩, ⟨areaIndex (0,5,8),true,(1732/15625)⟩, ⟨areaIndex (2,5,8),true,(64799/500000)⟩,
   ⟨areaIndex (0,2,8),true,(193647/1000000)⟩, ⟨areaIndex (4,5,7),false,(508709/1000000)⟩, ⟨areaIndex (3,5,7),false,(620439/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 31,[560, 16, 554],⟨areaIndex (3,5,7),true,(339143/1000000)⟩⟩, .regular ⟨.polynomial 32,[558, 21, 555],⟨areaIndex (4,5,7),true,(285847/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[586, 1, 578, 7, 549],⟨areaIndex (2,3,7),true,(48973/500000)⟩⟩, .regular ⟨.polynomial 2,[597, 568, 5, 4, 25],⟨areaIndex (0,3,4),true,(196369/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 558, 17, 561, 14],⟨areaIndex (0,5,8),true,(11087/100000)⟩⟩, .regular ⟨.polynomial 36,[10, 559, 44, 565, 16],⟨areaIndex (2,5,8),true,(129603/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 1, 571, 15, 11, 593, 28],⟨areaIndex (0,3,8),true,(181371/1000000)⟩⟩, .regular ⟨.polynomial 60,[31, 583, 46, 11, 20, 591, 554],⟨areaIndex (0,2,7),true,(11569/100000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 584, 6, 592, 577, 14, 556],⟨areaIndex (2,5,7),true,(160973/1000000)⟩⟩, .regular ⟨.polynomial 39,[568, 33, 594, 14, 598, 0, 34],⟨areaIndex (0,3,7),true,(7799/62500)⟩⟩,
   .regular ⟨.polynomial 41,[42, 567, 15, 597, 34, 573, 560],⟨areaIndex (2,4,8),true,(70721/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 596, 14, 26, 35, 570, 563],⟨areaIndex (5,7,9),true,(32181/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(32181/200000)⟩, ⟨areaIndex (2,4,8),true,(70721/500000)⟩, ⟨areaIndex (0,3,7),true,(7799/62500)⟩,
   ⟨areaIndex (2,5,7),true,(160973/1000000)⟩, ⟨areaIndex (0,2,7),true,(11569/100000)⟩, ⟨areaIndex (0,3,8),true,(181371/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(129603/1000000)⟩, ⟨areaIndex (0,5,8),true,(11087/100000)⟩, ⟨areaIndex (0,3,4),true,(196369/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(48973/500000)⟩, ⟨areaIndex (4,5,7),true,(285847/1000000)⟩, ⟨areaIndex (3,5,7),true,(339143/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 16,[5, 7, 572],⟨areaIndex (0,3,5),true,(385241/1000000)⟩⟩, .regular ⟨.polynomial 58,[600, 8, 570],⟨areaIndex (0,4,5),true,(29687/100000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 583, 33],⟨areaIndex (2,3,4),true,(335151/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 9, 572],⟨areaIndex (2,4,5),true,(72809/200000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (0,2,5),true,(29687/100000)⟩⟩, .regular ⟨.polynomial 23,[22],⟨areaIndex (3,4,5),false,(148151/500000)⟩⟩,
   .regular ⟨.polynomial 48,[3],⟨areaIndex (2,4,5),false,(664849/1000000)⟩⟩, .regular ⟨.polynomial 48,[3],⟨areaIndex (2,3,4),false,(127191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[572, 17, 10, 12, 607, 9, 583],⟨areaIndex (4,7,8),true,(12483/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[572, 36, 606, 13, 17, 6, 583],⟨areaIndex (3,4,7),true,(36067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 0, 591, 19, 5, 9, 8],⟨areaIndex (0,5,7),true,(309793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 1, 592, 20, 4, 5],⟨areaIndex (4,5,7),false,(254279/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(254279/500000)⟩, ⟨areaIndex (0,5,7),true,(309793/1000000)⟩, ⟨areaIndex (3,4,7),true,(36067/250000)⟩,
   ⟨areaIndex (4,7,8),true,(12483/125000)⟩, ⟨areaIndex (2,3,4),false,(127191/200000)⟩, ⟨areaIndex (2,4,5),false,(664849/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(148151/500000)⟩, ⟨areaIndex (0,2,5),true,(29687/100000)⟩, ⟨areaIndex (2,4,5),true,(72809/200000)⟩,
   ⟨areaIndex (2,3,4),true,(335151/1000000)⟩, ⟨areaIndex (0,4,5),true,(29687/100000)⟩, ⟨areaIndex (0,3,5),true,(385241/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[0, 578, 3, 581, 10, 1],⟨areaIndex (0,5,8),true,(5547/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(5547/50000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(29687/100000)⟩, ⟨areaIndex (0,3,5),true,(385241/1000000)⟩, ⟨areaIndex (0,3,7),true,(7799/62500)⟩,
   ⟨areaIndex (0,3,8),true,(181371/1000000)⟩, ⟨areaIndex (0,4,5),true,(29687/100000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(5547/50000)⟩, ⟨areaIndex (1,3,5),true,(746007/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(339143/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(32181/200000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmppStage0
