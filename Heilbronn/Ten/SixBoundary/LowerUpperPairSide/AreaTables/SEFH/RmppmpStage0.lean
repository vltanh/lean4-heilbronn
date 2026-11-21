module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 1 4 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 4 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 5 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 0 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 1 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 8 9 2 4 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (4,7,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 0 2 4 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(2,4,5),(1,2,4)]), ((-20164/15625),[(2,4,5)]), ((20164/15625),[(1,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 1) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .affine (1,2,4,5)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 1 2 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,8,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 9 0 2 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 16, 14],⟨areaIndex (4,5,7),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 2,[2, 20, 14],⟨areaIndex (4,8,9),false,(10298/15625)⟩⟩, .regular ⟨.polynomial 3,[63, 33, 57, 48, 13],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 32, 47, 34, 9],⟨areaIndex (2,5,9),true,(1492/15625)⟩⟩, .regular ⟨.polynomial 5,[34, 22, 33, 24, 7],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 36, 56, 2, 9],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩, .regular ⟨.polynomial 7,[0, 24, 57, 2, 9],⟨areaIndex (0,5,9),true,(56713/500000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 21, 25, 22, 6],⟨areaIndex (5,8,9),true,(111051/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 62, 26, 69, 44, 2, 19],⟨areaIndex (1,5,9),true,(68047/500000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 44, 27, 66, 2, 47, 17],⟨areaIndex (1,5,7),true,(114797/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 40, 0, 44, 51, 41, 16],⟨areaIndex (3,5,7),true,(30113/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(30113/200000)⟩, ⟨areaIndex (1,5,7),true,(114797/1000000)⟩, ⟨areaIndex (1,5,9),true,(68047/500000)⟩,
   ⟨areaIndex (5,8,9),true,(111051/1000000)⟩, ⟨areaIndex (0,5,9),true,(56713/500000)⟩, ⟨areaIndex (0,2,5),true,(3303/31250)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,9),true,(1492/15625)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (4,8,9),false,(10298/15625)⟩, ⟨areaIndex (4,5,7),false,(10298/15625)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 40, 23, 42, 3, 41, 11],⟨areaIndex (5,7,9),true,(120071/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 0, 36, 5, 64, 30, 14],⟨areaIndex (0,4,7),true,(53541/500000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 1, 37, 4, 54, 31, 15],⟨areaIndex (1,4,7),true,(116293/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 26, 10, 31, 43, 29, 15],⟨areaIndex (2,7,8),true,(97117/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 27, 35, 41, 45, 7, 13],⟨areaIndex (2,5,7),true,(152967/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 64, 11],⟨areaIndex (0,4,9),true,(151363/500000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 3, 47],⟨areaIndex (1,2,4),true,(302293/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 39, 6],⟨areaIndex (3,5,9),true,(90909/250000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 14, 7],⟨areaIndex (4,5,7),false,(622357/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 15, 32],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 22,[68],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[73],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(72161/250000)⟩,
   ⟨areaIndex (4,5,7),false,(622357/1000000)⟩, ⟨areaIndex (3,5,9),true,(90909/250000)⟩, ⟨areaIndex (1,2,4),true,(302293/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(151363/500000)⟩, ⟨areaIndex (2,5,7),true,(152967/1000000)⟩, ⟨areaIndex (2,7,8),true,(97117/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(116293/1000000)⟩, ⟨areaIndex (0,4,7),true,(53541/500000)⟩, ⟨areaIndex (5,7,9),true,(120071/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[32, 19, 72, 11, 85, 6, 68],⟨areaIndex (1,2,7),true,(23023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[31, 55, 11, 0, 65, 57, 47],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[31, 0, 61, 67, 85, 79, 9],⟨areaIndex (0,4,7),true,(64089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[32, 1, 62, 68, 64, 50, 6],⟨areaIndex (4,7,8),true,(118847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[4, 17, 12, 61, 89, 88, 86],⟨areaIndex (0,1,7),true,(12851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[32, 49, 13, 59, 61, 51, 10],⟨areaIndex (3,7,9),true,(2431/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[32, 18, 0, 19, 86, 7, 84],⟨areaIndex (0,2,7),true,(148203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[33, 19, 1, 20, 78, 9, 75],⟨areaIndex (1,2,7),true,(148203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[12, 47, 4, 51, 63, 16],⟨areaIndex (2,5,8),true,(126563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[13, 48, 5, 52, 51, 21],⟨areaIndex (5,8,9),true,(7603/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[35, 0, 13, 53, 37, 63],⟨areaIndex (2,4,8),false,(647423/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(647423/1000000)⟩, ⟨areaIndex (5,8,9),true,(7603/62500)⟩, ⟨areaIndex (2,5,8),true,(126563/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(148203/1000000)⟩, ⟨areaIndex (0,2,7),true,(148203/1000000)⟩, ⟨areaIndex (3,7,9),true,(2431/20000)⟩,
   ⟨areaIndex (0,1,7),true,(12851/125000)⟩, ⟨areaIndex (4,7,8),true,(118847/1000000)⟩, ⟨areaIndex (0,4,7),true,(64089/500000)⟩,
   ⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (1,2,7),true,(23023/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[36, 1, 14, 54, 36],⟨areaIndex (4,8,9),false,(78803/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 48, 31, 8, 67, 3, 32],⟨areaIndex (2,5,7),true,(188839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[1, 49, 32, 9, 55, 3],⟨areaIndex (5,7,9),true,(24437/200000)⟩⟩, .regular ⟨.polynomial 25,[23, 53],⟨areaIndex (2,4,5),true,(696967/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 91, 72],⟨areaIndex (0,2,3),true,(334203/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 13, 70],⟨areaIndex (0,2,4),true,(369381/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 82, 74],⟨areaIndex (1,2,3),true,(334203/1000000)⟩⟩, .regular ⟨.polynomial 29,[45, 72, 5],⟨areaIndex (4,5,7),false,(299869/500000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 15, 58],⟨areaIndex (4,5,7),true,(304847/1000000)⟩⟩, .regular ⟨.polynomial 4,[22, 73, 88, 5, 50],⟨areaIndex (2,5,9),true,(58491/500000)⟩⟩,
   .regular ⟨.polynomial 5,[75, 63, 74, 1, 48],⟨areaIndex (4,7,9),true,(105371/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 61, 9, 65, 3],⟨areaIndex (2,5,8),true,(137359/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(137359/1000000)⟩, ⟨areaIndex (4,7,9),true,(105371/1000000)⟩, ⟨areaIndex (2,5,9),true,(58491/500000)⟩,
   ⟨areaIndex (4,5,7),true,(304847/1000000)⟩, ⟨areaIndex (4,5,7),false,(299869/500000)⟩, ⟨areaIndex (1,2,3),true,(334203/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(369381/1000000)⟩, ⟨areaIndex (0,2,3),true,(334203/1000000)⟩, ⟨areaIndex (2,4,5),true,(696967/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(24437/200000)⟩, ⟨areaIndex (2,5,7),true,(188839/1000000)⟩, ⟨areaIndex (4,8,9),false,(78803/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[66, 9, 65, 62, 4],⟨areaIndex (5,8,9),true,(126563/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 19, 99, 16, 25, 34, 59],⟨areaIndex (1,5,7),true,(82493/500000)⟩⟩,
   .regular ⟨.polynomial 11,[91, 79, 0, 83, 90, 10, 55],⟨areaIndex (3,5,7),true,(158581/1000000)⟩⟩, .regular ⟨.polynomial 12,[65, 79, 62, 11, 2, 80, 15],⟨areaIndex (5,7,9),true,(16457/125000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 63, 6, 23, 80, 66, 52],⟨areaIndex (2,7,8),true,(103387/1000000)⟩⟩, .regular ⟨.polynomial 33,[82, 0, 24],⟨areaIndex (2,4,8),true,(157617/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 23, 2],⟨areaIndex (3,5,9),true,(411787/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 8, 66],⟨areaIndex (4,8,9),true,(158609/500000)⟩⟩,
   .regular ⟨.polynomial 22,[13],⟨areaIndex (1,2,5),true,(334203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[63, 89, 97, 24, 115, 15, 109],⟨areaIndex (0,4,7),true,(137343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[64, 90, 98, 25, 94, 4, 80],⟨areaIndex (4,7,8),true,(6139/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[61, 14, 21, 88, 90, 80, 4],⟨areaIndex (3,7,9),true,(126629/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126629/1000000)⟩, ⟨areaIndex (4,7,8),true,(6139/50000)⟩, ⟨areaIndex (0,4,7),true,(137343/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(334203/1000000)⟩, ⟨areaIndex (4,8,9),true,(158609/500000)⟩, ⟨areaIndex (3,5,9),true,(411787/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(157617/500000)⟩, ⟨areaIndex (2,7,8),true,(103387/1000000)⟩, ⟨areaIndex (5,7,9),true,(16457/125000)⟩,
   ⟨areaIndex (3,5,7),true,(158581/1000000)⟩, ⟨areaIndex (1,5,7),true,(82493/500000)⟩, ⟨areaIndex (5,8,9),true,(126563/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[61, 8, 0, 9, 19, 36, 113],⟨areaIndex (0,2,7),true,(80469/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[62, 9, 1, 10, 18, 4, 104],⟨areaIndex (1,2,7),true,(42381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[18, 76, 3, 80, 79, 10],⟨areaIndex (5,8,9),true,(4001/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[63, 0, 7, 81, 65, 91],⟨areaIndex (2,4,8),false,(640763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[64, 1, 8, 82, 64],⟨areaIndex (4,8,9),false,(15601/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 76, 18, 6, 25, 17, 19],⟨areaIndex (2,5,7),true,(206857/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 80],⟨areaIndex (2,4,5),true,(703237/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 118, 99],⟨areaIndex (0,2,3),true,(173469/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 10, 97],⟨areaIndex (0,2,4),true,(391281/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 109, 101],⟨areaIndex (1,2,3),true,(88881/250000)⟩⟩,
   .regular ⟨.polynomial 29,[72, 99, 4],⟨areaIndex (4,5,7),false,(14543/25000)⟩⟩, .regular ⟨.polynomial 30,[89, 12, 85],⟨areaIndex (4,5,7),true,(15439/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15439/50000)⟩, ⟨areaIndex (4,5,7),false,(14543/25000)⟩, ⟨areaIndex (1,2,3),true,(88881/250000)⟩,
   ⟨areaIndex (0,2,4),true,(391281/1000000)⟩, ⟨areaIndex (0,2,3),true,(173469/500000)⟩, ⟨areaIndex (2,4,5),true,(703237/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(206857/1000000)⟩, ⟨areaIndex (4,8,9),false,(15601/25000)⟩, ⟨areaIndex (2,4,8),false,(640763/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(4001/31250)⟩, ⟨areaIndex (1,2,7),true,(42381/250000)⟩, ⟨areaIndex (0,2,7),true,(80469/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[15, 100, 115, 5, 77],⟨areaIndex (2,5,9),true,(124351/1000000)⟩⟩, .regular ⟨.polynomial 5,[102, 90, 101, 1, 75],⟨areaIndex (4,7,9),true,(52893/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 2, 112, 8, 76],⟨areaIndex (1,5,7),true,(182523/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 89, 9, 93, 4],⟨areaIndex (2,5,8),true,(145497/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[94, 24, 93, 90, 5],⟨areaIndex (5,8,9),true,(65999/500000)⟩⟩, .regular ⟨.polynomial 35,[108, 94, 4, 98, 78],⟨areaIndex (2,4,9),true,(23371/250000)⟩⟩,
   .regular ⟨.polynomial 11,[119, 107, 3, 111, 118, 11, 83],⟨areaIndex (3,5,7),true,(16201/100000)⟩⟩, .regular ⟨.polynomial 12,[93, 1, 90, 12, 2, 108, 15],⟨areaIndex (5,7,9),true,(134793/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 91, 7, 21, 2, 94, 80],⟨areaIndex (2,7,8),true,(21149/200000)⟩⟩, .regular ⟨.polynomial 33,[110, 0, 22],⟨areaIndex (2,4,8),true,(12861/40000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 22, 2],⟨areaIndex (3,5,9),true,(52929/125000)⟩⟩, .regular ⟨.polynomial 21,[24, 9, 94],⟨areaIndex (4,8,9),true,(160783/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(160783/500000)⟩, ⟨areaIndex (3,5,9),true,(52929/125000)⟩, ⟨areaIndex (2,4,8),true,(12861/40000)⟩,
   ⟨areaIndex (2,7,8),true,(21149/200000)⟩, ⟨areaIndex (5,7,9),true,(134793/1000000)⟩, ⟨areaIndex (3,5,7),true,(16201/100000)⟩,
   ⟨areaIndex (2,4,9),true,(23371/250000)⟩, ⟨areaIndex (5,8,9),true,(65999/500000)⟩, ⟨areaIndex (2,5,8),true,(145497/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(182523/1000000)⟩, ⟨areaIndex (4,7,9),true,(52893/500000)⟩, ⟨areaIndex (2,5,9),true,(124351/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[14],⟨areaIndex (1,2,5),true,(88881/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[91, 117, 125, 23, 143, 16, 137],⟨areaIndex (0,4,7),true,(70139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[92, 118, 126, 24, 122, 4, 108],⟨areaIndex (4,7,8),true,(123623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[89, 15, 21, 116, 118, 108, 4],⟨areaIndex (3,7,9),true,(63929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[90, 16, 22, 117, 10, 105],⟨areaIndex (4,7,9),true,(21191/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[90, 9, 1, 10, 21, 65, 142],⟨areaIndex (0,2,7),true,(5133/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[91, 10, 2, 11, 20, 5, 133],⟨areaIndex (1,2,7),true,(5553/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[20, 105, 4, 109, 108, 11],⟨areaIndex (5,8,9),true,(132499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[92, 0, 8, 110, 94, 14],⟨areaIndex (2,4,8),false,(12721/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[93, 1, 9, 111, 93],⟨areaIndex (4,8,9),false,(619573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 105, 5, 7, 27, 18, 21],⟨areaIndex (2,5,7),true,(214859/1000000)⟩⟩, .support 36 ⟨areaIndex (2,4,5), areaIndex (1,2,4), areaIndex (1,4,5), (20164/15625)⟩ [28, 100] ⟨areaIndex (1,4,5),true,(280431/1000000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(280431/1000000)⟩, ⟨areaIndex (2,5,7),true,(214859/1000000)⟩, ⟨areaIndex (4,8,9),false,(619573/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(12721/20000)⟩, ⟨areaIndex (5,8,9),true,(132499/1000000)⟩, ⟨areaIndex (1,2,7),true,(5553/31250)⟩,
   ⟨areaIndex (0,2,7),true,(5133/31250)⟩, ⟨areaIndex (4,7,9),true,(21191/200000)⟩, ⟨areaIndex (3,7,9),true,(63929/500000)⟩,
   ⟨areaIndex (4,7,8),true,(123623/1000000)⟩, ⟨areaIndex (0,4,7),true,(70139/500000)⟩, ⟨areaIndex (1,2,5),true,(88881/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[15, 110],⟨areaIndex (2,4,5),true,(141119/200000)⟩⟩, .regular ⟨.polynomial 27,[7, 11, 126],⟨areaIndex (0,2,4),true,(198767/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 138, 130],⟨areaIndex (1,2,3),true,(22731/62500)⟩⟩, .regular ⟨.polynomial 29,[101, 128, 4],⟨areaIndex (4,5,7),false,(286859/500000)⟩⟩,
   .regular ⟨.polynomial 30,[118, 13, 114],⟨areaIndex (4,5,7),true,(309623/1000000)⟩⟩, .regular ⟨.polynomial 4,[16, 23, 144, 4, 106],⟨areaIndex (2,5,9),true,(127411/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[131, 119, 24, 1, 104],⟨areaIndex (4,7,9),true,(26511/250000)⟩⟩, .regular ⟨.polynomial 34,[18, 2, 7, 8, 105],⟨areaIndex (1,5,7),true,(48303/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 118, 9, 122, 4],⟨areaIndex (2,5,8),true,(74603/500000)⟩⟩, .regular ⟨.polynomial 8,[123, 25, 122, 119, 5],⟨areaIndex (5,8,9),true,(134347/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[137, 123, 4, 127, 107],⟨areaIndex (2,4,9),true,(46917/500000)⟩⟩, .regular ⟨.polynomial 11,[148, 136, 3, 140, 147, 10, 112],⟨areaIndex (3,5,7),true,(40981/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40981/250000)⟩, ⟨areaIndex (2,4,9),true,(46917/500000)⟩, ⟨areaIndex (5,8,9),true,(134347/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(74603/500000)⟩, ⟨areaIndex (1,5,7),true,(48303/250000)⟩, ⟨areaIndex (4,7,9),true,(26511/250000)⟩,
   ⟨areaIndex (2,5,9),true,(127411/1000000)⟩, ⟨areaIndex (4,5,7),true,(309623/1000000)⟩, ⟨areaIndex (4,5,7),false,(286859/500000)⟩,
   ⟨areaIndex (1,2,3),true,(22731/62500)⟩, ⟨areaIndex (0,2,4),true,(198767/500000)⟩, ⟨areaIndex (2,4,5),true,(141119/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[122, 1, 119, 11, 2, 137, 15],⟨areaIndex (5,7,9),true,(136531/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 120, 7, 22, 2, 123, 109],⟨areaIndex (2,7,8),true,(21323/200000)⟩⟩,
   .regular ⟨.polynomial 37,[115, 25, 13],⟨areaIndex (1,4,5),true,(285237/1000000)⟩⟩, .regular ⟨.polynomial 33,[140, 1, 24],⟨areaIndex (2,4,8),true,(161619/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 24, 3],⟨areaIndex (3,5,9),true,(428313/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 10, 124],⟨areaIndex (4,8,9),true,(322667/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (1,2,5),true,(22731/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[121, 147, 155, 24, 173, 17, 167],⟨areaIndex (0,4,7),true,(28223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[122, 148, 156, 25, 152, 4, 138],⟨areaIndex (4,7,8),true,(123853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[119, 16, 22, 146, 148, 138, 4],⟨areaIndex (3,7,9),true,(128373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[120, 17, 23, 147, 11, 135],⟨areaIndex (4,7,9),true,(106167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[120, 10, 1, 11, 20, 4, 162],⟨areaIndex (1,2,7),true,(90541/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(90541/500000)⟩, ⟨areaIndex (4,7,9),true,(106167/1000000)⟩, ⟨areaIndex (3,7,9),true,(128373/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(123853/1000000)⟩, ⟨areaIndex (0,4,7),true,(28223/200000)⟩, ⟨areaIndex (1,2,5),true,(22731/62500)⟩,
   ⟨areaIndex (4,8,9),true,(322667/1000000)⟩, ⟨areaIndex (3,5,9),true,(428313/1000000)⟩, ⟨areaIndex (2,4,8),true,(161619/500000)⟩,
   ⟨areaIndex (1,4,5),true,(285237/1000000)⟩, ⟨areaIndex (2,7,8),true,(21323/200000)⟩, ⟨areaIndex (5,7,9),true,(136531/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[20, 134, 3, 138, 137, 11],⟨areaIndex (5,8,9),true,(134629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[121, 12, 2, 20, 23, 97, 174],⟨areaIndex (0,2,7),true,(2587/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[122, 1, 8, 140, 124, 15],⟨areaIndex (2,4,8),false,(633789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[123, 2, 9, 141, 123],⟨areaIndex (4,8,9),false,(617443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 135, 5, 7, 27, 19, 22],⟨areaIndex (2,5,7),true,(43649/200000)⟩⟩, .regular ⟨.polynomial 25,[15, 139],⟨areaIndex (2,4,5),true,(141293/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 10, 155],⟨areaIndex (0,2,4),true,(399683/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 167, 159],⟨areaIndex (1,2,3),true,(183541/500000)⟩⟩,
   .regular ⟨.polynomial 29,[130, 157, 3],⟨areaIndex (4,5,7),false,(142583/250000)⟩⟩, .regular ⟨.polynomial 38,[158, 19, 12],⟨areaIndex (2,4,8),true,(80867/250000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 13, 144],⟨areaIndex (4,5,7),true,(309853/1000000)⟩⟩, .regular ⟨.polynomial 4,[16, 24, 174, 5, 136],⟨areaIndex (2,5,9),true,(16083/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(16083/125000)⟩, ⟨areaIndex (4,5,7),true,(309853/1000000)⟩, ⟨areaIndex (2,4,8),true,(80867/250000)⟩,
   ⟨areaIndex (4,5,7),false,(142583/250000)⟩, ⟨areaIndex (1,2,3),true,(183541/500000)⟩, ⟨areaIndex (0,2,4),true,(399683/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(141293/200000)⟩, ⟨areaIndex (2,5,7),true,(43649/200000)⟩, ⟨areaIndex (4,8,9),false,(617443/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(633789/1000000)⟩, ⟨areaIndex (0,2,7),true,(2587/15625)⟩, ⟨areaIndex (5,8,9),true,(134629/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[161, 149, 25, 1, 134],⟨areaIndex (4,7,9),true,(6637/62500)⟩⟩, .regular ⟨.polynomial 34,[18, 2, 22, 8, 135],⟨areaIndex (1,5,7),true,(49611/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 148, 9, 152, 5],⟨areaIndex (2,5,8),true,(30157/200000)⟩⟩, .regular ⟨.polynomial 8,[153, 26, 152, 149, 6],⟨areaIndex (5,8,9),true,(33857/250000)⟩⟩,
   .regular ⟨.polynomial 35,[167, 153, 4, 157, 137],⟨areaIndex (2,4,9),true,(93977/1000000)⟩⟩, .regular ⟨.polynomial 11,[178, 166, 3, 170, 177, 11, 142],⟨areaIndex (3,5,7),true,(164827/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[152, 1, 149, 12, 2, 167, 15],⟨areaIndex (5,7,9),true,(68663/500000)⟩⟩, .regular ⟨.polynomial 39,[199, 157, 24, 188, 196, 9, 148],⟨areaIndex (1,4,8),true,(9351/100000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 151, 8, 23, 3, 154, 140],⟨areaIndex (2,7,8),true,(21389/200000)⟩⟩, .regular ⟨.polynomial 37,[146, 26, 15],⟨areaIndex (1,4,5),true,(294279/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[171, 1, 25],⟨areaIndex (2,4,8),true,(161899/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 25, 4],⟨areaIndex (3,5,9),true,(215263/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(215263/500000)⟩, ⟨areaIndex (2,4,8),true,(161899/500000)⟩, ⟨areaIndex (1,4,5),true,(294279/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21389/200000)⟩, ⟨areaIndex (1,4,8),true,(9351/100000)⟩, ⟨areaIndex (5,7,9),true,(68663/500000)⟩,
   ⟨areaIndex (3,5,7),true,(164827/1000000)⟩, ⟨areaIndex (2,4,9),true,(93977/1000000)⟩, ⟨areaIndex (5,8,9),true,(33857/250000)⟩,
   ⟨areaIndex (2,5,8),true,(30157/200000)⟩, ⟨areaIndex (1,5,7),true,(49611/250000)⟩, ⟨areaIndex (4,7,9),true,(6637/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[27, 11, 155],⟨areaIndex (4,8,9),true,(64609/200000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(183541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[152, 178, 186, 26, 204, 19, 198],⟨areaIndex (0,4,7),true,(141403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[153, 179, 187, 27, 7, 4, 169],⟨areaIndex (4,7,8),true,(30999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[150, 17, 23, 177, 179, 169, 4],⟨areaIndex (3,7,9),true,(64303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[151, 18, 24, 178, 12, 166],⟨areaIndex (4,7,9),true,(53121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[151, 11, 1, 12, 22, 4, 193],⟨areaIndex (1,2,7),true,(18253/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[22, 165, 3, 169, 168, 12],⟨areaIndex (5,8,9),true,(67779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[152, 13, 2, 21, 25, 128, 205],⟨areaIndex (0,2,7),true,(8311/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[153, 1, 8, 171, 155, 16],⟨areaIndex (2,4,8),false,(158201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[154, 2, 9, 172, 154],⟨areaIndex (4,8,9),false,(308257/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 166, 5, 7, 29, 20, 23],⟨areaIndex (2,5,7),true,(54909/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(54909/250000)⟩, ⟨areaIndex (4,8,9),false,(308257/500000)⟩, ⟨areaIndex (2,4,8),false,(158201/250000)⟩,
   ⟨areaIndex (0,2,7),true,(8311/50000)⟩, ⟨areaIndex (5,8,9),true,(67779/500000)⟩, ⟨areaIndex (1,2,7),true,(18253/100000)⟩,
   ⟨areaIndex (4,7,9),true,(53121/500000)⟩, ⟨areaIndex (3,7,9),true,(64303/500000)⟩, ⟨areaIndex (4,7,8),true,(30999/250000)⟩,
   ⟨areaIndex (0,4,7),true,(141403/1000000)⟩, ⟨areaIndex (1,2,5),true,(183541/500000)⟩, ⟨areaIndex (4,8,9),true,(64609/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[15, 170],⟨areaIndex (2,4,5),true,(141359/200000)⟩⟩, .regular ⟨.polynomial 27,[4, 10, 186],⟨areaIndex (0,2,4),true,(400623/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 198, 190],⟨areaIndex (1,2,3),true,(36853/100000)⟩⟩, .regular ⟨.polynomial 29,[161, 188, 3],⟨areaIndex (4,5,7),false,(568941/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[189, 19, 12],⟨areaIndex (2,4,8),true,(323941/1000000)⟩⟩, .regular ⟨.polynomial 30,[179, 13, 175],⟨areaIndex (4,5,7),true,(77499/250000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 25, 205, 5, 167],⟨areaIndex (2,5,9),true,(6459/50000)⟩⟩, .regular ⟨.polynomial 5,[192, 180, 26, 1, 165],⟨areaIndex (4,7,9),true,(106257/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 2, 22, 8, 166],⟨areaIndex (1,5,7),true,(50599/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 179, 9, 183, 5],⟨areaIndex (2,5,8),true,(30287/200000)⟩⟩,
   .regular ⟨.polynomial 8,[184, 27, 183, 180, 6],⟨areaIndex (5,8,9),true,(135889/1000000)⟩⟩, .regular ⟨.polynomial 35,[198, 184, 4, 188, 168],⟨areaIndex (2,4,9),true,(23509/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(23509/250000)⟩, ⟨areaIndex (5,8,9),true,(135889/1000000)⟩, ⟨areaIndex (2,5,8),true,(30287/200000)⟩,
   ⟨areaIndex (1,5,7),true,(50599/250000)⟩, ⟨areaIndex (4,7,9),true,(106257/1000000)⟩, ⟨areaIndex (2,5,9),true,(6459/50000)⟩,
   ⟨areaIndex (4,5,7),true,(77499/250000)⟩, ⟨areaIndex (2,4,8),true,(323941/1000000)⟩, ⟨areaIndex (4,5,7),false,(568941/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(36853/100000)⟩, ⟨areaIndex (0,2,4),true,(400623/1000000)⟩, ⟨areaIndex (2,4,5),true,(141359/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[209, 197, 3, 201, 208, 11, 173],⟨areaIndex (3,5,7),true,(165469/1000000)⟩⟩, .regular ⟨.polynomial 12,[183, 1, 180, 12, 2, 198, 15],⟨areaIndex (5,7,9),true,(2151/15625)⟩⟩,
   .regular ⟨.polynomial 39,[230, 188, 24, 219, 227, 9, 179],⟨areaIndex (1,4,8),true,(23493/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 182, 8, 23, 3, 185, 171],⟨areaIndex (2,7,8),true,(21417/200000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 26, 15],⟨areaIndex (1,4,5),true,(59599/200000)⟩⟩, .regular ⟨.polynomial 33,[202, 1, 25],⟨areaIndex (2,4,8),true,(324081/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 25, 4],⟨areaIndex (3,5,9),true,(431739/1000000)⟩⟩, .regular ⟨.polynomial 21,[27, 11, 186],⟨areaIndex (4,8,9),true,(323253/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(36853/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[183, 209, 217, 26, 235, 19, 229],⟨areaIndex (0,4,7),true,(141529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[184, 210, 218, 27, 7, 4, 200],⟨areaIndex (4,7,8),true,(1939/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[181, 17, 23, 208, 210, 200, 4],⟨areaIndex (3,7,9),true,(64367/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(64367/500000)⟩, ⟨areaIndex (4,7,8),true,(1939/15625)⟩, ⟨areaIndex (0,4,7),true,(141529/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(36853/100000)⟩, ⟨areaIndex (4,8,9),true,(323253/1000000)⟩, ⟨areaIndex (3,5,9),true,(431739/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(324081/1000000)⟩, ⟨areaIndex (1,4,5),true,(59599/200000)⟩, ⟨areaIndex (2,7,8),true,(21417/200000)⟩,
   ⟨areaIndex (1,4,8),true,(23493/250000)⟩, ⟨areaIndex (5,7,9),true,(2151/15625)⟩, ⟨areaIndex (3,5,7),true,(165469/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[182, 18, 24, 209, 12, 197],⟨areaIndex (4,7,9),true,(53139/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[182, 11, 1, 12, 22, 4, 224],⟨areaIndex (1,2,7),true,(4579/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[22, 196, 3, 200, 199, 12],⟨areaIndex (5,8,9),true,(27189/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[183, 13, 2, 21, 25, 159, 236],⟨areaIndex (0,2,7),true,(20813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[184, 1, 8, 202, 186, 16],⟨areaIndex (2,4,8),false,(316197/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[185, 2, 9, 203, 185],⟨areaIndex (4,8,9),false,(616127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 197, 5, 7, 29, 20, 23],⟨areaIndex (2,5,7),true,(44041/200000)⟩⟩, .regular ⟨.polynomial 25,[15, 201],⟨areaIndex (2,4,5),true,(141387/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 10, 217],⟨areaIndex (0,2,4),true,(401033/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 229, 221],⟨areaIndex (1,2,3),true,(9229/25000)⟩⟩,
   .regular ⟨.polynomial 29,[192, 219, 3],⟨areaIndex (4,5,7),false,(142093/250000)⟩⟩, .regular ⟨.polynomial 38,[220, 19, 12],⟨areaIndex (2,4,8),true,(324181/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(324181/1000000)⟩, ⟨areaIndex (4,5,7),false,(142093/250000)⟩, ⟨areaIndex (1,2,3),true,(9229/25000)⟩,
   ⟨areaIndex (0,2,4),true,(401033/1000000)⟩, ⟨areaIndex (2,4,5),true,(141387/200000)⟩, ⟨areaIndex (2,5,7),true,(44041/200000)⟩,
   ⟨areaIndex (4,8,9),false,(616127/1000000)⟩, ⟨areaIndex (2,4,8),false,(316197/500000)⟩, ⟨areaIndex (0,2,7),true,(20813/125000)⟩,
   ⟨areaIndex (5,8,9),true,(27189/200000)⟩, ⟨areaIndex (1,2,7),true,(4579/25000)⟩, ⟨areaIndex (4,7,9),true,(53139/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[210, 13, 206],⟨areaIndex (4,5,7),true,(19381/62500)⟩⟩, .regular ⟨.polynomial 4,[16, 25, 236, 5, 198],⟨areaIndex (2,5,9),true,(129401/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[223, 211, 26, 1, 196],⟨areaIndex (4,7,9),true,(106289/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 2, 22, 8, 197],⟨areaIndex (1,5,7),true,(40813/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 210, 9, 214, 5],⟨areaIndex (2,5,8),true,(151703/1000000)⟩⟩, .regular ⟨.polynomial 8,[215, 27, 214, 211, 6],⟨areaIndex (5,8,9),true,(136081/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[229, 215, 4, 219, 199],⟨areaIndex (2,4,9),true,(94061/1000000)⟩⟩, .regular ⟨.polynomial 11,[240, 228, 3, 232, 239, 11, 204],⟨areaIndex (3,5,7),true,(165741/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[214, 1, 211, 12, 2, 229, 15],⟨areaIndex (5,7,9),true,(68903/500000)⟩⟩, .regular ⟨.polynomial 39,[261, 219, 24, 250, 258, 9, 210],⟨areaIndex (1,4,8),true,(47087/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 213, 8, 23, 3, 216, 202],⟨areaIndex (2,7,8),true,(107151/1000000)⟩⟩, .regular ⟨.polynomial 37,[208, 26, 15],⟨areaIndex (1,4,5),true,(299583/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(299583/1000000)⟩, ⟨areaIndex (2,7,8),true,(107151/1000000)⟩, ⟨areaIndex (1,4,8),true,(47087/500000)⟩,
   ⟨areaIndex (5,7,9),true,(68903/500000)⟩, ⟨areaIndex (3,5,7),true,(165741/1000000)⟩, ⟨areaIndex (2,4,9),true,(94061/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(136081/1000000)⟩, ⟨areaIndex (2,5,8),true,(151703/1000000)⟩, ⟨areaIndex (1,5,7),true,(40813/200000)⟩,
   ⟨areaIndex (4,7,9),true,(106289/1000000)⟩, ⟨areaIndex (2,5,9),true,(129401/1000000)⟩, ⟨areaIndex (4,5,7),true,(19381/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[233, 1, 25],⟨areaIndex (2,4,8),true,(324247/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 25, 4],⟨areaIndex (3,5,9),true,(432281/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[27, 11, 217],⟨areaIndex (4,8,9),true,(64677/200000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(9229/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[214, 240, 248, 26, 266, 19, 260],⟨areaIndex (0,4,7),true,(8849/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[215, 241, 249, 27, 7, 4, 231],⟨areaIndex (4,7,8),true,(24829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[212, 17, 23, 239, 241, 231, 4],⟨areaIndex (3,7,9),true,(128791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[213, 18, 24, 240, 12, 228],⟨areaIndex (4,7,9),true,(53149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[213, 11, 1, 12, 22, 4, 255],⟨areaIndex (1,2,7),true,(91717/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[22, 227, 3, 231, 230, 12],⟨areaIndex (5,8,9),true,(17013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[214, 13, 2, 21, 25, 190, 267],⟨areaIndex (0,2,7),true,(166627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[215, 1, 8, 233, 217, 16],⟨areaIndex (2,4,8),false,(25289/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(25289/40000)⟩, ⟨areaIndex (0,2,7),true,(166627/1000000)⟩, ⟨areaIndex (5,8,9),true,(17013/125000)⟩,
   ⟨areaIndex (1,2,7),true,(91717/500000)⟩, ⟨areaIndex (4,7,9),true,(53149/500000)⟩, ⟨areaIndex (3,7,9),true,(128791/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24829/200000)⟩, ⟨areaIndex (0,4,7),true,(8849/62500)⟩, ⟨areaIndex (1,2,5),true,(9229/25000)⟩,
   ⟨areaIndex (4,8,9),true,(64677/200000)⟩, ⟨areaIndex (3,5,9),true,(432281/1000000)⟩, ⟨areaIndex (2,4,8),true,(324247/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[216, 2, 9, 234, 216],⟨areaIndex (4,8,9),false,(19249/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 228, 5, 7, 29, 20, 23],⟨areaIndex (2,5,7),true,(110223/500000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 232],⟨areaIndex (2,4,5),true,(707001/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 10, 248],⟨areaIndex (0,2,4),true,(401211/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 260, 252],⟨areaIndex (1,2,3),true,(184717/500000)⟩⟩, .regular ⟨.polynomial 29,[223, 250, 3],⟨areaIndex (4,5,7),false,(568131/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[251, 19, 12],⟨areaIndex (2,4,8),true,(40537/125000)⟩⟩, .regular ⟨.polynomial 30,[241, 13, 237],⟨areaIndex (4,5,7),true,(62029/200000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 25, 267, 5, 229],⟨areaIndex (2,5,9),true,(129497/1000000)⟩⟩, .regular ⟨.polynomial 5,[254, 242, 26, 1, 227],⟨areaIndex (4,7,9),true,(106303/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 2, 22, 8, 228],⟨areaIndex (1,5,7),true,(102393/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 241, 9, 245, 5],⟨areaIndex (2,5,8),true,(75909/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(75909/500000)⟩, ⟨areaIndex (1,5,7),true,(102393/500000)⟩, ⟨areaIndex (4,7,9),true,(106303/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(129497/1000000)⟩, ⟨areaIndex (4,5,7),true,(62029/200000)⟩, ⟨areaIndex (2,4,8),true,(40537/125000)⟩,
   ⟨areaIndex (4,5,7),false,(568131/1000000)⟩, ⟨areaIndex (1,2,3),true,(184717/500000)⟩, ⟨areaIndex (0,2,4),true,(401211/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(707001/1000000)⟩, ⟨areaIndex (2,5,7),true,(110223/500000)⟩, ⟨areaIndex (4,8,9),false,(19249/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[246, 27, 245, 242, 6],⟨areaIndex (5,8,9),true,(68081/500000)⟩⟩, .regular ⟨.polynomial 35,[260, 246, 4, 250, 230],⟨areaIndex (2,4,9),true,(11759/125000)⟩⟩,
   .regular ⟨.polynomial 11,[271, 259, 3, 263, 270, 11, 235],⟨areaIndex (3,5,7),true,(165859/1000000)⟩⟩, .regular ⟨.polynomial 12,[245, 1, 242, 12, 2, 260, 15],⟨areaIndex (5,7,9),true,(68933/500000)⟩⟩,
   .regular ⟨.polynomial 39,[292, 250, 24, 281, 289, 9, 241],⟨areaIndex (1,4,8),true,(11783/125000)⟩⟩, .regular ⟨.polynomial 15,[14, 244, 8, 23, 3, 247, 233],⟨areaIndex (2,7,8),true,(107181/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[239, 26, 15],⟨areaIndex (1,4,5),true,(300279/1000000)⟩⟩, .regular ⟨.polynomial 33,[264, 1, 25],⟨areaIndex (2,4,8),true,(162163/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 25, 4],⟨areaIndex (3,5,9),true,(108129/250000)⟩⟩, .regular ⟨.polynomial 21,[27, 11, 248],⟨areaIndex (4,8,9),true,(40431/125000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(184717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[245, 271, 279, 26, 297, 19, 291],⟨areaIndex (0,4,7),true,(17701/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17701/125000)⟩, ⟨areaIndex (1,2,5),true,(184717/500000)⟩, ⟨areaIndex (4,8,9),true,(40431/125000)⟩,
   ⟨areaIndex (3,5,9),true,(108129/250000)⟩, ⟨areaIndex (2,4,8),true,(162163/500000)⟩, ⟨areaIndex (1,4,5),true,(300279/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107181/1000000)⟩, ⟨areaIndex (1,4,8),true,(11783/125000)⟩, ⟨areaIndex (5,7,9),true,(68933/500000)⟩,
   ⟨areaIndex (3,5,7),true,(165859/1000000)⟩, ⟨areaIndex (2,4,9),true,(11759/125000)⟩, ⟨areaIndex (5,8,9),true,(68081/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[246, 272, 280, 27, 7, 4, 262],⟨areaIndex (4,7,8),true,(15521/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[243, 17, 23, 270, 272, 262, 4],⟨areaIndex (3,7,9),true,(8051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[244, 18, 24, 271, 12, 259],⟨areaIndex (4,7,9),true,(106307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[244, 11, 1, 12, 22, 4, 286],⟨areaIndex (1,2,7),true,(183553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[22, 258, 3, 262, 261, 12],⟨areaIndex (5,8,9),true,(34043/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[245, 13, 2, 21, 25, 221, 298],⟨areaIndex (0,2,7),true,(4167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[246, 1, 8, 264, 248, 16],⟨areaIndex (2,4,8),false,(632153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[247, 2, 9, 265, 247],⟨areaIndex (4,8,9),false,(6159/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 259, 5, 7, 29, 20, 23],⟨areaIndex (2,5,7),true,(220551/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 263],⟨areaIndex (2,4,5),true,(707031/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 10, 279],⟨areaIndex (0,2,4),true,(50161/125000)⟩⟩, .regular ⟨.polynomial 28,[7, 291, 283],⟨areaIndex (1,2,3),true,(369553/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(369553/1000000)⟩, ⟨areaIndex (0,2,4),true,(50161/125000)⟩, ⟨areaIndex (2,4,5),true,(707031/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(220551/1000000)⟩, ⟨areaIndex (4,8,9),false,(6159/10000)⟩, ⟨areaIndex (2,4,8),false,(632153/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4167/25000)⟩, ⟨areaIndex (5,8,9),true,(34043/250000)⟩, ⟨areaIndex (1,2,7),true,(183553/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(106307/1000000)⟩, ⟨areaIndex (3,7,9),true,(8051/62500)⟩, ⟨areaIndex (4,7,8),true,(15521/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[254, 281, 3],⟨areaIndex (4,5,7),false,(284013/500000)⟩⟩, .regular ⟨.polynomial 38,[282, 19, 12],⟨areaIndex (2,4,8),true,(324349/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[272, 13, 268],⟨areaIndex (4,5,7),true,(38771/125000)⟩⟩, .regular ⟨.polynomial 4,[16, 25, 298, 5, 260],⟨areaIndex (2,5,9),true,(129539/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[285, 273, 26, 1, 258],⟨areaIndex (4,7,9),true,(106309/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 2, 22, 8, 259],⟨areaIndex (1,5,7),true,(102551/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 272, 9, 276, 5],⟨areaIndex (2,5,8),true,(37967/250000)⟩⟩, .regular ⟨.polynomial 8,[277, 27, 276, 273, 6],⟨areaIndex (5,8,9),true,(136197/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[291, 277, 4, 281, 261],⟨areaIndex (2,4,9),true,(94077/1000000)⟩⟩, .regular ⟨.polynomial 11,[302, 290, 3, 294, 301, 11, 266],⟨areaIndex (3,5,7),true,(165911/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[276, 1, 273, 12, 2, 291, 15],⟨areaIndex (5,7,9),true,(34473/250000)⟩⟩, .regular ⟨.polynomial 39,[323, 281, 24, 312, 320, 9, 272],⟨areaIndex (1,4,8),true,(94303/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(94303/1000000)⟩, ⟨areaIndex (5,7,9),true,(34473/250000)⟩, ⟨areaIndex (3,5,7),true,(165911/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(94077/1000000)⟩, ⟨areaIndex (5,8,9),true,(136197/1000000)⟩, ⟨areaIndex (2,5,8),true,(37967/250000)⟩,
   ⟨areaIndex (1,5,7),true,(102551/500000)⟩, ⟨areaIndex (4,7,9),true,(106309/1000000)⟩, ⟨areaIndex (2,5,9),true,(129539/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38771/125000)⟩, ⟨areaIndex (2,4,8),true,(324349/1000000)⟩, ⟨areaIndex (4,5,7),false,(284013/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[14, 275, 8, 23, 3, 278, 264],⟨areaIndex (2,7,8),true,(21439/200000)⟩⟩, .regular ⟨.polynomial 37,[270, 26, 15],⟨areaIndex (1,4,5),true,(300583/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[295, 1, 25],⟨areaIndex (2,4,8),true,(324363/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 25, 4],⟨areaIndex (3,5,9),true,(432619/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[27, 11, 279],⟨areaIndex (4,8,9),true,(323477/1000000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(369553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[278, 288, 318, 319, 321, 293, 8],⟨areaIndex (3,7,8),true,(101739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[277, 303, 311, 27, 329, 20, 323],⟨areaIndex (0,4,7),true,(141619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[278, 304, 312, 28, 8, 5, 294],⟨areaIndex (4,7,8),true,(62089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[275, 18, 24, 302, 304, 294, 5],⟨areaIndex (3,7,9),true,(128827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[276, 19, 25, 303, 13, 291],⟨areaIndex (4,7,9),true,(106311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[276, 12, 1, 13, 23, 5, 318],⟨areaIndex (1,2,7),true,(45901/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(45901/250000)⟩, ⟨areaIndex (4,7,9),true,(106311/1000000)⟩, ⟨areaIndex (3,7,9),true,(128827/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(62089/500000)⟩, ⟨areaIndex (0,4,7),true,(141619/1000000)⟩, ⟨areaIndex (3,7,8),true,(101739/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(369553/1000000)⟩, ⟨areaIndex (4,8,9),true,(323477/1000000)⟩, ⟨areaIndex (3,5,9),true,(432619/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(324363/1000000)⟩, ⟨areaIndex (1,4,5),true,(300583/1000000)⟩, ⟨areaIndex (2,7,8),true,(21439/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[23, 290, 3, 294, 293, 13],⟨areaIndex (5,8,9),true,(136201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[277, 14, 2, 22, 26, 253, 330],⟨areaIndex (0,2,7),true,(83351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[278, 1, 9, 296, 280, 17],⟨areaIndex (2,4,8),false,(316061/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[279, 2, 10, 297, 279],⟨areaIndex (4,8,9),false,(615871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[0, 291, 5, 7, 30, 21, 24],⟨areaIndex (2,5,7),true,(220597/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 295],⟨areaIndex (2,4,5),true,(141409/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 10, 311],⟨areaIndex (0,2,4),true,(401321/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 323, 315],⟨areaIndex (1,2,3),true,(92401/250000)⟩⟩,
   .regular ⟨.polynomial 29,[286, 313, 3],⟨areaIndex (4,5,7),false,(28399/50000)⟩⟩, .regular ⟨.polynomial 38,[314, 20, 12],⟨areaIndex (2,4,8),true,(324373/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 12, 297],⟨areaIndex (3,8,9),true,(161783/500000)⟩⟩, .regular ⟨.polynomial 30,[305, 14, 301],⟨areaIndex (4,5,7),true,(155089/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(155089/500000)⟩, ⟨areaIndex (3,8,9),true,(161783/500000)⟩, ⟨areaIndex (2,4,8),true,(324373/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(28399/50000)⟩, ⟨areaIndex (1,2,3),true,(92401/250000)⟩, ⟨areaIndex (0,2,4),true,(401321/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(141409/200000)⟩, ⟨areaIndex (2,5,7),true,(220597/1000000)⟩, ⟨areaIndex (4,8,9),false,(615871/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(316061/500000)⟩, ⟨areaIndex (0,2,7),true,(83351/500000)⟩, ⟨areaIndex (5,8,9),true,(136201/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[18, 27, 331, 6, 293],⟨areaIndex (2,5,9),true,(129557/1000000)⟩⟩, .regular ⟨.polynomial 5,[318, 306, 28, 1, 291],⟨areaIndex (4,7,9),true,(13289/125000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 2, 24, 9, 292],⟨areaIndex (1,5,7),true,(5131/25000)⟩⟩, .regular ⟨.polynomial 8,[309, 28, 308, 305, 6],⟨areaIndex (5,8,9),true,(34053/250000)⟩⟩,
   .regular ⟨.polynomial 35,[323, 309, 3, 313, 293],⟨areaIndex (2,4,9),true,(94079/1000000)⟩⟩, .regular ⟨.polynomial 11,[334, 322, 2, 326, 333, 11, 298],⟨areaIndex (3,5,7),true,(165933/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[308, 1, 305, 12, 2, 323, 15],⟨areaIndex (5,7,9),true,(8619/62500)⟩⟩, .regular ⟨.polynomial 41,[337, 14, 318, 25, 335, 13, 270],⟨areaIndex (1,4,7),true,(14579/100000)⟩⟩,
   .regular ⟨.polynomial 39,[356, 314, 26, 345, 353, 10, 305],⟨areaIndex (1,4,8),true,(1179/12500)⟩⟩, .regular ⟨.polynomial 15,[15, 308, 8, 24, 4, 311, 297],⟨areaIndex (2,7,8),true,(107201/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 3, 348, 324, 274, 8, 300],⟨areaIndex (0,7,9),true,(3933/31250)⟩⟩, .regular ⟨.polynomial 43,[15, 4, 340, 325, 29, 25, 274],⟨areaIndex (1,7,9),true,(151337/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(151337/1000000)⟩, ⟨areaIndex (0,7,9),true,(3933/31250)⟩, ⟨areaIndex (2,7,8),true,(107201/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(1179/12500)⟩, ⟨areaIndex (1,4,7),true,(14579/100000)⟩, ⟨areaIndex (5,7,9),true,(8619/62500)⟩,
   ⟨areaIndex (3,5,7),true,(165933/1000000)⟩, ⟨areaIndex (2,4,9),true,(94079/1000000)⟩, ⟨areaIndex (5,8,9),true,(34053/250000)⟩,
   ⟨areaIndex (1,5,7),true,(5131/25000)⟩, ⟨areaIndex (4,7,9),true,(13289/125000)⟩, ⟨areaIndex (2,5,9),true,(129557/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 44,[351, 1, 26],⟨areaIndex (0,3,9),true,(347683/1000000)⟩⟩, .regular ⟨.polynomial 18,[25, 5, 330],⟨areaIndex (1,2,4),true,(211197/500000)⟩⟩,
   .regular ⟨.polynomial 45,[342, 2, 28],⟨areaIndex (1,3,9),true,(93291/250000)⟩⟩, .regular ⟨.polynomial 33,[332, 5, 30],⟨areaIndex (2,4,8),true,(324379/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 30, 9],⟨areaIndex (3,5,9),true,(54083/125000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (1,2,5),true,(92401/250000)⟩⟩,
   .regular ⟨.polynomial 46,[24],⟨areaIndex (2,3,4),false,(58591/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[313, 339, 347, 31, 10, 3, 329],⟨areaIndex (4,7,8),true,(124183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[313, 337, 12, 32, 365, 284, 358],⟨areaIndex (0,5,7),true,(42991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[311, 21, 28, 338, 340, 330, 4],⟨areaIndex (3,7,9),true,(2013/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[311, 15, 0, 16, 26, 4, 353],⟨areaIndex (1,2,7),true,(183627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[26, 325, 3, 329, 9, 5, 0],⟨areaIndex (1,2,8),true,(32923/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(32923/125000)⟩, ⟨areaIndex (1,2,7),true,(183627/1000000)⟩, ⟨areaIndex (3,7,9),true,(2013/15625)⟩,
   ⟨areaIndex (0,5,7),true,(42991/250000)⟩, ⟨areaIndex (4,7,8),true,(124183/1000000)⟩, ⟨areaIndex (2,3,4),false,(58591/200000)⟩,
   ⟨areaIndex (1,2,5),true,(92401/250000)⟩, ⟨areaIndex (3,5,9),true,(54083/125000)⟩, ⟨areaIndex (2,4,8),true,(324379/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93291/250000)⟩, ⟨areaIndex (1,2,4),true,(211197/500000)⟩, ⟨areaIndex (0,3,9),true,(347683/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[27, 326, 4, 330, 329, 17],⟨areaIndex (5,8,9),true,(68107/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(68107/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(347683/1000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(42991/250000)⟩, ⟨areaIndex (0,7,9),true,(3933/31250)⟩, ⟨areaIndex (1,2,3),true,(92401/250000)⟩,
   ⟨areaIndex (1,2,4),true,(211197/500000)⟩, ⟨areaIndex (1,2,5),true,(92401/250000)⟩, ⟨areaIndex (1,2,7),true,(183627/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(32923/125000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93291/250000)⟩,
   ⟨areaIndex (2,3,4),false,(58591/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(324379/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(161783/500000)⟩, ⟨areaIndex (4,5,7),true,(155089/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (5,7,9),true,(8619/62500)⟩, ⟨areaIndex (5,8,9),true,(68107/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmpStage0
