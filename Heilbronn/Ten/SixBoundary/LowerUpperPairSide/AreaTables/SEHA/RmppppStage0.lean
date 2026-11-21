module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(118414404761/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (118414404761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 1 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 0 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,1,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,8,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (4,8,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 3 0 2 5 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 7 0 2 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 4 2 5 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 0 3 4 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 2 3 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 3 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,3,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 26, 15],⟨areaIndex (2,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[31, 25, 30, 27, 1],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 36, 51, 37, 12],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 30, 50, 42, 5],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 1, 28, 25, 5],⟨areaIndex (4,5,7),true,(1661/15625)⟩⟩, .regular ⟨.polynomial 5,[34, 17, 28, 2, 4],⟨areaIndex (3,5,8),true,(107561/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 18, 29, 1, 5],⟨areaIndex (4,5,8),true,(53501/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 62, 31, 61, 5, 60, 8],⟨areaIndex (0,1,7),true,(101937/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 34, 53, 38, 57, 35, 16],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩, .regular ⟨.polynomial 9,[60, 33, 29, 5, 58, 36, 10],⟨areaIndex (0,4,7),true,(27741/250000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 34, 60, 48, 63, 8, 13],⟨areaIndex (0,2,7),true,(57607/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 60, 45],⟨areaIndex (0,1,3),true,(287937/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(287937/1000000)⟩, ⟨areaIndex (0,2,7),true,(57607/500000)⟩, ⟨areaIndex (0,4,7),true,(27741/250000)⟩,
   ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,1,7),true,(101937/1000000)⟩, ⟨areaIndex (4,5,8),true,(53501/500000)⟩,
   ⟨areaIndex (3,5,8),true,(107561/1000000)⟩, ⟨areaIndex (4,5,7),true,(1661/15625)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (2,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 56, 5],⟨areaIndex (0,4,5),true,(146501/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 35, 30],⟨areaIndex (2,3,8),true,(29669/100000)⟩⟩,
   .regular ⟨.polynomial 14,[32],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(146501/500000)⟩⟩,
   .regular ⟨.polynomial 16,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[28, 52, 67, 10, 71, 21],⟨areaIndex (1,5,7),false,(754731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[28, 17, 68, 8, 6, 46, 40],⟨areaIndex (4,5,7),true,(22689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[28, 46, 10, 9, 68, 48, 38],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[27, 0, 63, 70, 67, 40, 34],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[27, 15, 66, 68, 71, 42, 13],⟨areaIndex (3,7,8),true,(12331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 35, 54, 55, 59, 44, 43],⟨areaIndex (3,4,8),true,(3979/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(3979/40000)⟩, ⟨areaIndex (3,7,8),true,(12331/125000)⟩, ⟨areaIndex (4,7,8),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (4,5,7),true,(22689/125000)⟩, ⟨areaIndex (1,5,7),false,(754731/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(146501/500000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,3,8),true,(29669/100000)⟩, ⟨areaIndex (0,4,5),true,(146501/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 15, 48, 22, 79, 12, 77],⟨areaIndex (0,1,7),true,(38241/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 19, 48, 11, 55, 25],⟨areaIndex (2,4,8),false,(10539/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[26, 6, 50, 52, 26],⟨areaIndex (2,5,7),false,(121413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 5, 49, 53, 55, 45, 43],⟨areaIndex (3,7,9),true,(23729/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 40, 50, 51, 55, 8],⟨areaIndex (4,5,8),true,(1073/8000)⟩⟩, .regular ⟨.polynomial 18,[6, 41],⟨areaIndex (2,3,5),true,(349249/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 42],⟨areaIndex (2,4,5),true,(28593/40000)⟩⟩, .regular ⟨.polynomial 20,[6, 80, 65],⟨areaIndex (0,1,3),true,(84741/250000)⟩⟩,
   .regular ⟨.polynomial 21,[78, 76, 3],⟨areaIndex (0,4,5),true,(2561/8000)⟩⟩, .regular ⟨.polynomial 22,[10, 5, 44],⟨areaIndex (3,8,9),true,(310293/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 48, 45],⟨areaIndex (4,8,9),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 24,[90, 4, 19, 75, 43],⟨areaIndex (1,2,5),true,(53159/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(53159/500000)⟩, ⟨areaIndex (4,8,9),true,(12039/40000)⟩, ⟨areaIndex (3,8,9),true,(310293/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(2561/8000)⟩, ⟨areaIndex (0,1,3),true,(84741/250000)⟩, ⟨areaIndex (2,4,5),true,(28593/40000)⟩,
   ⟨areaIndex (2,3,5),true,(349249/500000)⟩, ⟨areaIndex (4,5,8),true,(1073/8000)⟩, ⟨areaIndex (3,7,9),true,(23729/200000)⟩,
   ⟨areaIndex (2,5,7),false,(121413/200000)⟩, ⟨areaIndex (2,4,8),false,(10539/15625)⟩, ⟨areaIndex (0,1,7),true,(38241/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[0, 64, 73, 6, 40],⟨areaIndex (2,5,9),true,(107849/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 61, 7, 63, 37],⟨areaIndex (2,3,7),true,(27791/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 56, 63, 59, 20],⟨areaIndex (4,5,9),true,(49103/200000)⟩⟩, .regular ⟨.polynomial 5,[9, 51, 62, 30, 12],⟨areaIndex (3,5,8),true,(128473/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 52, 63, 20, 13],⟨areaIndex (4,5,8),true,(27463/200000)⟩⟩, .regular ⟨.polynomial 27,[25, 75, 65, 9, 86, 82, 44],⟨areaIndex (0,2,7),true,(74617/500000)⟩⟩,
   .regular ⟨.polynomial 9,[93, 66, 62, 26, 91, 11, 25],⟨areaIndex (0,4,7),true,(139763/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 92, 10, 5, 27, 63, 51],⟨areaIndex (3,5,7),true,(29337/200000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 1, 70],⟨areaIndex (0,2,4),true,(381997/1000000)⟩⟩, .regular ⟨.polynomial 12,[91, 89, 4],⟨areaIndex (0,4,5),true,(64663/200000)⟩⟩,
   .regular ⟨.polynomial 30,[49, 80, 2],⟨areaIndex (1,5,7),false,(375243/500000)⟩⟩, .regular ⟨.polynomial 31,[30, 70, 7],⟨areaIndex (2,3,8),false,(685527/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(685527/1000000)⟩, ⟨areaIndex (1,5,7),false,(375243/500000)⟩, ⟨areaIndex (0,4,5),true,(64663/200000)⟩,
   ⟨areaIndex (0,2,4),true,(381997/1000000)⟩, ⟨areaIndex (3,5,7),true,(29337/200000)⟩, ⟨areaIndex (0,4,7),true,(139763/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(74617/500000)⟩, ⟨areaIndex (4,5,8),true,(27463/200000)⟩, ⟨areaIndex (3,5,8),true,(128473/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(49103/200000)⟩, ⟨areaIndex (2,3,7),true,(27791/250000)⟩, ⟨areaIndex (2,5,9),true,(107849/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[48, 71, 7],⟨areaIndex (2,4,8),false,(325631/500000)⟩⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (2,5,9),false,(150897/200000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(64663/200000)⟩⟩, .regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(11407/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[58, 24, 94, 101, 98, 28, 17],⟨areaIndex (4,7,8),true,(118337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[58, 12, 97, 99, 102, 73, 9],⟨areaIndex (3,7,8),true,(49717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[57, 10, 87, 88, 91, 82, 17],⟨areaIndex (2,7,9),true,(47197/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[8, 67, 86, 87, 91, 76, 75],⟨areaIndex (3,4,8),true,(12439/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[39, 12, 80, 18, 111, 24, 109],⟨areaIndex (0,1,7),true,(8433/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[9, 3, 79, 19, 26, 78, 16],⟨areaIndex (4,5,7),true,(9519/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[58, 0, 82, 84, 13, 7],⟨areaIndex (0,2,7),true,(155001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[59, 1, 83, 85, 59],⟨areaIndex (2,5,7),false,(598197/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(598197/1000000)⟩, ⟨areaIndex (0,2,7),true,(155001/1000000)⟩, ⟨areaIndex (4,5,7),true,(9519/50000)⟩,
   ⟨areaIndex (0,1,7),true,(8433/50000)⟩, ⟨areaIndex (3,4,8),true,(12439/125000)⟩, ⟨areaIndex (2,7,9),true,(47197/500000)⟩,
   ⟨areaIndex (3,7,8),true,(49717/500000)⟩, ⟨areaIndex (4,7,8),true,(118337/1000000)⟩, ⟨areaIndex (2,3,4),false,(11407/40000)⟩,
   ⟨areaIndex (0,2,5),true,(64663/200000)⟩, ⟨areaIndex (2,5,9),false,(150897/200000)⟩, ⟨areaIndex (2,4,8),false,(325631/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 7, 82, 86, 88, 78, 26],⟨areaIndex (3,7,9),true,(124029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 73, 83, 84, 10, 106],⟨areaIndex (0,5,8),true,(2341/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 74, 84, 85, 32, 18],⟨areaIndex (3,5,8),true,(65699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 75, 85, 86, 32, 5],⟨areaIndex (4,5,8),true,(140729/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 76],⟨areaIndex (2,3,5),true,(174821/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 77],⟨areaIndex (2,4,5),true,(718187/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 115, 100],⟨areaIndex (0,1,3),true,(17733/50000)⟩⟩, .regular ⟨.polynomial 34,[8, 116, 29],⟨areaIndex (0,2,3),true,(71833/200000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 25, 94],⟨areaIndex (0,2,4),true,(96941/250000)⟩⟩, .regular ⟨.polynomial 21,[115, 7, 5],⟨areaIndex (0,4,5),true,(327369/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 113, 82],⟨areaIndex (0,5,7),true,(6991/25000)⟩⟩, .regular ⟨.polynomial 37,[54, 94, 8],⟨areaIndex (2,3,8),false,(341301/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(341301/500000)⟩, ⟨areaIndex (0,5,7),true,(6991/25000)⟩, ⟨areaIndex (0,4,5),true,(327369/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(96941/250000)⟩, ⟨areaIndex (0,2,3),true,(71833/200000)⟩, ⟨areaIndex (0,1,3),true,(17733/50000)⟩,
   ⟨areaIndex (2,4,5),true,(718187/1000000)⟩, ⟨areaIndex (2,3,5),true,(174821/250000)⟩, ⟨areaIndex (4,5,8),true,(140729/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(65699/500000)⟩, ⟨areaIndex (0,5,8),true,(2341/25000)⟩, ⟨areaIndex (3,7,9),true,(124029/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 38,[98, 94, 19],⟨areaIndex (2,4,8),true,(304337/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 12, 84],⟨areaIndex (3,8,9),true,(316463/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 88, 85],⟨areaIndex (4,8,9),true,(304337/1000000)⟩⟩, .regular ⟨.polynomial 24,[130, 9, 24, 115, 83],⟨areaIndex (1,2,5),true,(10987/100000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 99, 25, 3, 76],⟨areaIndex (0,2,8),true,(3813/25000)⟩⟩, .regular ⟨.polynomial 40,[26, 102, 129, 11, 85],⟨areaIndex (2,5,9),true,(10987/100000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 106, 115, 13, 28],⟨areaIndex (1,2,3),true,(49869/500000)⟩⟩, .regular ⟨.polynomial 41,[3, 104, 116, 13, 29],⟨areaIndex (1,2,4),true,(25517/250000)⟩⟩,
   .regular ⟨.polynomial 1,[110, 104, 15, 106, 80],⟨areaIndex (2,3,7),true,(111247/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 99, 106, 102, 29],⟨areaIndex (4,5,9),true,(13227/50000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 94, 11, 105, 22],⟨areaIndex (0,5,8),true,(93739/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 95, 106, 39, 23],⟨areaIndex (3,5,8),true,(411/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(411/3125)⟩, ⟨areaIndex (0,5,8),true,(93739/1000000)⟩, ⟨areaIndex (4,5,9),true,(13227/50000)⟩,
   ⟨areaIndex (2,3,7),true,(111247/1000000)⟩, ⟨areaIndex (1,2,4),true,(25517/250000)⟩, ⟨areaIndex (1,2,3),true,(49869/500000)⟩,
   ⟨areaIndex (2,5,9),true,(10987/100000)⟩, ⟨areaIndex (0,2,8),true,(3813/25000)⟩, ⟨areaIndex (1,2,5),true,(10987/100000)⟩,
   ⟨areaIndex (4,8,9),true,(304337/1000000)⟩, ⟨areaIndex (3,8,9),true,(316463/1000000)⟩, ⟨areaIndex (2,4,8),true,(304337/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[18, 96, 107, 26, 24],⟨areaIndex (4,5,8),true,(35313/250000)⟩⟩, .regular ⟨.polynomial 43,[109, 131, 97, 16, 108, 42, 90],⟨areaIndex (2,7,8),true,(96669/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[35, 120, 110, 19, 15, 7, 89],⟨areaIndex (0,2,7),true,(79233/500000)⟩⟩, .regular ⟨.polynomial 9,[138, 111, 107, 36, 136, 21, 70],⟨areaIndex (0,4,7),true,(8951/62500)⟩⟩,
   .regular ⟨.polynomial 44,[139, 111, 32, 37, 134, 23, 88],⟨areaIndex (0,3,8),true,(30689/250000)⟩⟩, .regular ⟨.polynomial 28,[23, 138, 19, 8, 38, 109, 97],⟨areaIndex (3,5,7),true,(151181/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 101, 1, 35, 13, 29, 18],⟨areaIndex (0,7,9),true,(46811/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 3, 117],⟨areaIndex (0,2,4),true,(197341/500000)⟩⟩,
   .regular ⟨.polynomial 12,[138, 9, 7],⟨areaIndex (0,4,5),true,(327991/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 136, 105],⟨areaIndex (0,5,7),true,(279739/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[97, 128, 4],⟨areaIndex (1,5,7),false,(74599/100000)⟩⟩, .regular ⟨.polynomial 31,[78, 118, 11],⟨areaIndex (2,3,8),false,(8531/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(8531/12500)⟩, ⟨areaIndex (1,5,7),false,(74599/100000)⟩, ⟨areaIndex (0,5,7),true,(279739/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(327991/1000000)⟩, ⟨areaIndex (0,2,4),true,(197341/500000)⟩, ⟨areaIndex (0,7,9),true,(46811/500000)⟩,
   ⟨areaIndex (3,5,7),true,(151181/1000000)⟩, ⟨areaIndex (0,3,8),true,(30689/250000)⟩, ⟨areaIndex (0,4,7),true,(8951/62500)⟩,
   ⟨areaIndex (0,2,7),true,(79233/500000)⟩, ⟨areaIndex (2,7,8),true,(96669/1000000)⟩, ⟨areaIndex (4,5,8),true,(35313/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[96, 119, 11],⟨areaIndex (2,4,8),false,(25893/40000)⟩⟩, .regular ⟨.polynomial 47,[120, 11, 109],⟨areaIndex (2,5,7),true,(282669/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16],⟨areaIndex (2,5,9),false,(36773/50000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(327991/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[34],⟨areaIndex (2,3,4),false,(281813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[107, 40, 10, 150, 147, 45, 26],⟨areaIndex (4,7,8),true,(118743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[107, 17, 19, 148, 151, 122, 12],⟨areaIndex (3,7,8),true,(99973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[106, 13, 136, 137, 140, 131, 25],⟨areaIndex (2,7,9),true,(11823/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 116, 135, 136, 140, 125, 124],⟨areaIndex (3,4,8),true,(99551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[88, 15, 7, 24, 160, 38, 158],⟨areaIndex (0,1,7),true,(174547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[10, 3, 20, 25, 40, 127, 21],⟨areaIndex (4,5,7),true,(38489/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[107, 0, 9, 133, 15, 7],⟨areaIndex (0,2,7),true,(161151/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(161151/1000000)⟩, ⟨areaIndex (4,5,7),true,(38489/200000)⟩, ⟨areaIndex (0,1,7),true,(174547/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(99551/1000000)⟩, ⟨areaIndex (2,7,9),true,(11823/125000)⟩, ⟨areaIndex (3,7,8),true,(99973/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(118743/1000000)⟩, ⟨areaIndex (2,3,4),false,(281813/1000000)⟩, ⟨areaIndex (0,2,5),true,(327991/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(36773/50000)⟩, ⟨areaIndex (2,5,7),true,(282669/1000000)⟩, ⟨areaIndex (2,4,8),false,(25893/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[108, 1, 10, 134, 138, 43],⟨areaIndex (2,3,7),true,(5587/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[109, 2, 11, 135, 109],⟨areaIndex (2,5,7),false,(149033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 8, 24, 136, 138, 128, 36],⟨areaIndex (3,7,9),true,(7819/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 123, 25, 134, 11, 17],⟨areaIndex (0,5,8),true,(94809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 124, 26, 135, 47, 22],⟨areaIndex (3,5,8),true,(132677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 125, 27, 136, 47, 6],⟨areaIndex (4,5,8),true,(142063/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 126],⟨areaIndex (2,3,5),true,(699823/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 127],⟨areaIndex (2,4,5),true,(718593/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 165, 150],⟨areaIndex (0,1,3),true,(360547/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 166, 8],⟨areaIndex (0,2,3),true,(365891/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 30, 144],⟨areaIndex (0,2,4),true,(397367/1000000)⟩⟩, .regular ⟨.polynomial 21,[165, 7, 5],⟨areaIndex (0,4,5),true,(20617/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(20617/62500)⟩, ⟨areaIndex (0,2,4),true,(397367/1000000)⟩, ⟨areaIndex (0,2,3),true,(365891/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(360547/1000000)⟩, ⟨areaIndex (2,4,5),true,(718593/1000000)⟩, ⟨areaIndex (2,3,5),true,(699823/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(142063/1000000)⟩, ⟨areaIndex (3,5,8),true,(132677/1000000)⟩, ⟨areaIndex (0,5,8),true,(94809/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(7819/62500)⟩, ⟨areaIndex (2,5,7),false,(149033/250000)⟩, ⟨areaIndex (2,3,7),true,(5587/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[8, 163, 132],⟨areaIndex (0,5,7),true,(280809/1000000)⟩⟩, .regular ⟨.polynomial 37,[104, 144, 8],⟨areaIndex (2,3,8),false,(681323/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[148, 36, 20],⟨areaIndex (2,4,8),true,(77103/250000)⟩⟩, .regular ⟨.polynomial 22,[20, 12, 134],⟨areaIndex (3,8,9),true,(318077/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 138, 135],⟨areaIndex (4,8,9),true,(304743/1000000)⟩⟩, .regular ⟨.polynomial 24,[180, 9, 25, 45, 133],⟨areaIndex (1,2,5),true,(5689/50000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 149, 26, 3, 126],⟨areaIndex (0,2,8),true,(19583/125000)⟩⟩, .regular ⟨.polynomial 40,[27, 152, 179, 11, 135],⟨areaIndex (2,5,9),true,(110407/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 156, 165, 13, 29],⟨areaIndex (1,2,3),true,(102881/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 154, 166, 13, 30],⟨areaIndex (1,2,4),true,(52627/500000)⟩⟩,
   .regular ⟨.polynomial 1,[160, 32, 15, 156, 130],⟨areaIndex (2,3,7),true,(111797/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 149, 156, 152, 30],⟨areaIndex (4,5,9),true,(26783/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(26783/100000)⟩, ⟨areaIndex (2,3,7),true,(111797/1000000)⟩, ⟨areaIndex (1,2,4),true,(52627/500000)⟩,
   ⟨areaIndex (1,2,3),true,(102881/1000000)⟩, ⟨areaIndex (2,5,9),true,(110407/1000000)⟩, ⟨areaIndex (0,2,8),true,(19583/125000)⟩,
   ⟨areaIndex (1,2,5),true,(5689/50000)⟩, ⟨areaIndex (4,8,9),true,(304743/1000000)⟩, ⟨areaIndex (3,8,9),true,(318077/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(77103/250000)⟩, ⟨areaIndex (2,3,8),false,(681323/1000000)⟩, ⟨areaIndex (0,5,7),true,(280809/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[32, 144, 11, 155, 22],⟨areaIndex (0,5,8),true,(1484/15625)⟩⟩, .regular ⟨.polynomial 5,[18, 145, 156, 43, 23],⟨areaIndex (3,5,8),true,(132761/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 146, 157, 27, 24],⟨areaIndex (4,5,8),true,(142127/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 181, 147, 16, 158, 47, 140],⟨areaIndex (2,7,8),true,(49337/500000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 170, 38, 19, 15, 7, 139],⟨areaIndex (0,2,7),true,(162909/1000000)⟩⟩, .regular ⟨.polynomial 9,[188, 39, 157, 37, 186, 21, 120],⟨areaIndex (0,4,7),true,(18027/125000)⟩⟩,
   .regular ⟨.polynomial 44,[189, 161, 33, 38, 184, 23, 138],⟨areaIndex (0,3,8),true,(30839/250000)⟩⟩, .regular ⟨.polynomial 28,[23, 188, 19, 8, 39, 159, 147],⟨areaIndex (3,5,7),true,(152239/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 151, 1, 36, 13, 29, 18],⟨areaIndex (0,7,9),true,(19167/200000)⟩⟩, .regular ⟨.polynomial 29,[4, 3, 167],⟨areaIndex (0,2,4),true,(3201/8000)⟩⟩,
   .regular ⟨.polynomial 12,[188, 9, 7],⟨areaIndex (0,4,5),true,(330103/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 186, 155],⟨areaIndex (0,5,7),true,(17561/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(17561/62500)⟩, ⟨areaIndex (0,4,5),true,(330103/1000000)⟩, ⟨areaIndex (0,2,4),true,(3201/8000)⟩,
   ⟨areaIndex (0,7,9),true,(19167/200000)⟩, ⟨areaIndex (3,5,7),true,(152239/1000000)⟩, ⟨areaIndex (0,3,8),true,(30839/250000)⟩,
   ⟨areaIndex (0,4,7),true,(18027/125000)⟩, ⟨areaIndex (0,2,7),true,(162909/1000000)⟩, ⟨areaIndex (2,7,8),true,(49337/500000)⟩,
   ⟨areaIndex (4,5,8),true,(142127/1000000)⟩, ⟨areaIndex (3,5,8),true,(132761/1000000)⟩, ⟨areaIndex (0,5,8),true,(1484/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[147, 178, 4],⟨areaIndex (1,5,7),false,(186233/250000)⟩⟩, .regular ⟨.polynomial 31,[128, 168, 11],⟨areaIndex (2,3,8),false,(681239/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[146, 169, 11],⟨areaIndex (2,4,8),false,(12929/20000)⟩⟩, .regular ⟨.polynomial 47,[170, 11, 159],⟨areaIndex (2,5,7),true,(142337/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16],⟨areaIndex (2,5,9),false,(73217/100000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(330103/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[34],⟨areaIndex (2,3,4),false,(281407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[157, 40, 10, 200, 197, 46, 26],⟨areaIndex (4,7,8),true,(59407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[157, 17, 19, 198, 201, 172, 12],⟨areaIndex (3,7,8),true,(1001/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[156, 13, 186, 187, 190, 181, 25],⟨areaIndex (2,7,9),true,(47317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 166, 185, 186, 190, 175, 174],⟨areaIndex (3,4,8),true,(2489/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[138, 15, 7, 24, 210, 38, 208],⟨areaIndex (0,1,7),true,(176973/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(176973/1000000)⟩, ⟨areaIndex (3,4,8),true,(2489/25000)⟩, ⟨areaIndex (2,7,9),true,(47317/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1001/10000)⟩, ⟨areaIndex (4,7,8),true,(59407/500000)⟩, ⟨areaIndex (2,3,4),false,(281407/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(330103/1000000)⟩, ⟨areaIndex (2,5,9),false,(73217/100000)⟩, ⟨areaIndex (2,5,7),true,(142337/500000)⟩,
   ⟨areaIndex (2,4,8),false,(12929/20000)⟩, ⟨areaIndex (2,3,8),false,(681239/1000000)⟩, ⟨areaIndex (1,5,7),false,(186233/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[10, 3, 20, 25, 40, 177, 21],⟨areaIndex (4,5,7),true,(38597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[157, 0, 9, 183, 15, 7],⟨areaIndex (0,2,7),true,(164029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[158, 1, 10, 184, 188, 43],⟨areaIndex (2,3,7),true,(56033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[159, 2, 11, 185, 159],⟨areaIndex (2,5,7),false,(74449/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 8, 24, 186, 188, 178, 36],⟨areaIndex (3,7,9),true,(6269/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 173, 25, 184, 11, 17],⟨areaIndex (0,5,8),true,(47709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 174, 26, 185, 47, 22],⟨areaIndex (3,5,8),true,(133047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 175, 27, 186, 47, 6],⟨areaIndex (4,5,8),true,(7117/50000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 176],⟨areaIndex (2,3,5),true,(13999/20000)⟩⟩, .regular ⟨.polynomial 19,[13, 177],⟨areaIndex (2,4,5),true,(89833/125000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 215, 200],⟨areaIndex (0,1,3),true,(362973/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 216, 8],⟨areaIndex (0,2,3),true,(73819/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(73819/200000)⟩, ⟨areaIndex (0,1,3),true,(362973/1000000)⟩, ⟨areaIndex (2,4,5),true,(89833/125000)⟩,
   ⟨areaIndex (2,3,5),true,(13999/20000)⟩, ⟨areaIndex (4,5,8),true,(7117/50000)⟩, ⟨areaIndex (3,5,8),true,(133047/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47709/500000)⟩, ⟨areaIndex (3,7,9),true,(6269/50000)⟩, ⟨areaIndex (2,5,7),false,(74449/125000)⟩,
   ⟨areaIndex (2,3,7),true,(56033/500000)⟩, ⟨areaIndex (0,2,7),true,(164029/1000000)⟩, ⟨areaIndex (4,5,7),true,(38597/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[10, 30, 194],⟨areaIndex (0,2,4),true,(80249/200000)⟩⟩, .regular ⟨.polynomial 21,[215, 7, 5],⟨areaIndex (0,4,5),true,(165379/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 213, 182],⟨areaIndex (0,5,7),true,(140709/500000)⟩⟩, .regular ⟨.polynomial 37,[154, 194, 8],⟨areaIndex (2,3,8),false,(680953/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[198, 36, 20],⟨areaIndex (2,4,8),true,(38811/125000)⟩⟩, .regular ⟨.polynomial 22,[20, 12, 184],⟨areaIndex (3,8,9),true,(3981/12500)⟩⟩,
   .regular ⟨.polynomial 23,[22, 188, 185],⟨areaIndex (4,8,9),true,(152407/500000)⟩⟩, .regular ⟨.polynomial 24,[230, 9, 25, 45, 183],⟨areaIndex (1,2,5),true,(4609/40000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 199, 26, 3, 176],⟨areaIndex (0,2,8),true,(158589/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 202, 229, 11, 185],⟨areaIndex (2,5,9),true,(110637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 206, 215, 13, 29],⟨areaIndex (1,2,3),true,(103543/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 204, 216, 13, 30],⟨areaIndex (1,2,4),true,(331/3125)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(331/3125)⟩, ⟨areaIndex (1,2,3),true,(103543/1000000)⟩, ⟨areaIndex (2,5,9),true,(110637/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(158589/1000000)⟩, ⟨areaIndex (1,2,5),true,(4609/40000)⟩, ⟨areaIndex (4,8,9),true,(152407/500000)⟩,
   ⟨areaIndex (3,8,9),true,(3981/12500)⟩, ⟨areaIndex (2,4,8),true,(38811/125000)⟩, ⟨areaIndex (2,3,8),false,(680953/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(140709/500000)⟩, ⟨areaIndex (0,4,5),true,(165379/500000)⟩, ⟨areaIndex (0,2,4),true,(80249/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[210, 32, 15, 206, 180],⟨areaIndex (2,3,7),true,(1401/12500)⟩⟩, .regular ⟨.polynomial 26,[15, 199, 206, 202, 30],⟨areaIndex (4,5,9),true,(3353/12500)⟩⟩,
   .regular ⟨.polynomial 42,[32, 194, 11, 205, 22],⟨areaIndex (0,5,8),true,(95487/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 195, 206, 43, 23],⟨areaIndex (3,5,8),true,(66533/500000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 196, 207, 27, 24],⟨areaIndex (4,5,8),true,(142351/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 231, 197, 16, 208, 47, 190],⟨areaIndex (2,7,8),true,(99499/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 220, 38, 19, 15, 7, 189],⟨areaIndex (0,2,7),true,(164787/1000000)⟩⟩, .regular ⟨.polynomial 9,[238, 39, 207, 37, 236, 21, 170],⟨areaIndex (0,4,7),true,(72351/500000)⟩⟩,
   .regular ⟨.polynomial 44,[239, 211, 33, 38, 234, 23, 188],⟨areaIndex (0,3,8),true,(123611/1000000)⟩⟩, .regular ⟨.polynomial 28,[23, 238, 19, 8, 39, 209, 197],⟨areaIndex (3,5,7),true,(9543/62500)⟩⟩,
   .regular ⟨.polynomial 45,[22, 201, 1, 36, 13, 29, 18],⟨areaIndex (0,7,9),true,(96787/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 3, 217],⟨areaIndex (0,2,4),true,(402489/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(402489/1000000)⟩, ⟨areaIndex (0,7,9),true,(96787/1000000)⟩, ⟨areaIndex (3,5,7),true,(9543/62500)⟩,
   ⟨areaIndex (0,3,8),true,(123611/1000000)⟩, ⟨areaIndex (0,4,7),true,(72351/500000)⟩, ⟨areaIndex (0,2,7),true,(164787/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(99499/1000000)⟩, ⟨areaIndex (4,5,8),true,(142351/1000000)⟩, ⟨areaIndex (3,5,8),true,(66533/500000)⟩,
   ⟨areaIndex (0,5,8),true,(95487/1000000)⟩, ⟨areaIndex (4,5,9),true,(3353/12500)⟩, ⟨areaIndex (2,3,7),true,(1401/12500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[238, 9, 7],⟨areaIndex (0,4,5),true,(165419/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 236, 205],⟨areaIndex (0,5,7),true,(281487/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[197, 228, 4],⟨areaIndex (1,5,7),false,(744483/1000000)⟩⟩, .regular ⟨.polynomial 31,[178, 218, 11],⟨areaIndex (2,3,8),false,(340467/500000)⟩⟩,
   .regular ⟨.polynomial 32,[196, 219, 11],⟨areaIndex (2,4,8),false,(323113/500000)⟩⟩, .regular ⟨.polynomial 47,[220, 11, 209],⟨areaIndex (2,5,7),true,(285499/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16],⟨areaIndex (2,5,9),false,(9147/12500)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(165419/500000)⟩⟩,
   .regular ⟨.polynomial 17,[34],⟨areaIndex (2,3,4),false,(35167/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[207, 40, 10, 250, 247, 46, 26],⟨areaIndex (4,7,8),true,(7427/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[207, 17, 19, 248, 251, 222, 12],⟨areaIndex (3,7,8),true,(50077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[206, 13, 236, 237, 240, 231, 25],⟨areaIndex (2,7,9),true,(1479/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(1479/15625)⟩, ⟨areaIndex (3,7,8),true,(50077/500000)⟩, ⟨areaIndex (4,7,8),true,(7427/62500)⟩,
   ⟨areaIndex (2,3,4),false,(35167/125000)⟩, ⟨areaIndex (0,2,5),true,(165419/500000)⟩, ⟨areaIndex (2,5,9),false,(9147/12500)⟩,
   ⟨areaIndex (2,5,7),true,(285499/1000000)⟩, ⟨areaIndex (2,4,8),false,(323113/500000)⟩, ⟨areaIndex (2,3,8),false,(340467/500000)⟩,
   ⟨areaIndex (1,5,7),false,(744483/1000000)⟩, ⟨areaIndex (0,5,7),true,(281487/1000000)⟩, ⟨areaIndex (0,4,5),true,(165419/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 216, 235, 236, 240, 225, 224],⟨areaIndex (3,4,8),true,(24891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[188, 15, 7, 24, 260, 38, 258],⟨areaIndex (0,1,7),true,(8899/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[10, 3, 20, 25, 40, 227, 21],⟨areaIndex (4,5,7),true,(193147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[207, 0, 9, 233, 15, 7],⟨areaIndex (0,2,7),true,(165247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[208, 1, 10, 234, 238, 43],⟨areaIndex (2,3,7),true,(11219/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[209, 2, 11, 235, 209],⟨areaIndex (2,5,7),false,(59543/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 8, 24, 236, 238, 228, 36],⟨areaIndex (3,7,9),true,(125449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 223, 25, 234, 11, 17],⟨areaIndex (0,5,8),true,(47819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 224, 26, 235, 47, 22],⟨areaIndex (3,5,8),true,(133173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 225, 27, 236, 47, 6],⟨areaIndex (4,5,8),true,(28483/200000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 226],⟨areaIndex (2,3,5),true,(175001/250000)⟩⟩, .regular ⟨.polynomial 19,[13, 227],⟨areaIndex (2,4,5),true,(359341/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(359341/500000)⟩, ⟨areaIndex (2,3,5),true,(175001/250000)⟩, ⟨areaIndex (4,5,8),true,(28483/200000)⟩,
   ⟨areaIndex (3,5,8),true,(133173/1000000)⟩, ⟨areaIndex (0,5,8),true,(47819/500000)⟩, ⟨areaIndex (3,7,9),true,(125449/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(59543/100000)⟩, ⟨areaIndex (2,3,7),true,(11219/100000)⟩, ⟨areaIndex (0,2,7),true,(165247/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(193147/1000000)⟩, ⟨areaIndex (0,1,7),true,(8899/50000)⟩, ⟨areaIndex (3,4,8),true,(24891/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[10, 265, 250],⟨areaIndex (0,1,3),true,(18199/50000)⟩⟩, .regular ⟨.polynomial 34,[9, 266, 8],⟨areaIndex (0,2,3),true,(370437/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 30, 244],⟨areaIndex (0,2,4),true,(402949/1000000)⟩⟩, .regular ⟨.polynomial 21,[265, 7, 5],⟨areaIndex (0,4,5),true,(331053/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 263, 232],⟨areaIndex (0,5,7),true,(140819/500000)⟩⟩, .regular ⟨.polynomial 37,[204, 244, 8],⟨areaIndex (2,3,8),false,(680827/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[248, 36, 20],⟨areaIndex (2,4,8),true,(311331/1000000)⟩⟩, .regular ⟨.polynomial 22,[20, 12, 234],⟨areaIndex (3,8,9),true,(318603/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 238, 235],⟨areaIndex (4,8,9),true,(4763/15625)⟩⟩, .regular ⟨.polynomial 24,[280, 9, 25, 45, 233],⟨areaIndex (1,2,5),true,(23113/200000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 249, 26, 3, 226],⟨areaIndex (0,2,8),true,(9959/62500)⟩⟩, .regular ⟨.polynomial 40,[27, 252, 279, 11, 235],⟨areaIndex (2,5,9),true,(27679/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(27679/250000)⟩, ⟨areaIndex (0,2,8),true,(9959/62500)⟩, ⟨areaIndex (1,2,5),true,(23113/200000)⟩,
   ⟨areaIndex (4,8,9),true,(4763/15625)⟩, ⟨areaIndex (3,8,9),true,(318603/1000000)⟩, ⟨areaIndex (2,4,8),true,(311331/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(680827/1000000)⟩, ⟨areaIndex (0,5,7),true,(140819/500000)⟩, ⟨areaIndex (0,4,5),true,(331053/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(402949/1000000)⟩, ⟨areaIndex (0,2,3),true,(370437/1000000)⟩, ⟨areaIndex (0,1,3),true,(18199/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[2, 256, 265, 13, 29],⟨areaIndex (1,2,3),true,(103651/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 254, 266, 13, 30],⟨areaIndex (1,2,4),true,(4241/40000)⟩⟩,
   .regular ⟨.polynomial 1,[260, 32, 15, 256, 230],⟨areaIndex (2,3,7),true,(28049/250000)⟩⟩, .regular ⟨.polynomial 26,[15, 249, 256, 252, 30],⟨areaIndex (4,5,9),true,(134157/500000)⟩⟩,
   .regular ⟨.polynomial 42,[32, 244, 11, 255, 22],⟨areaIndex (0,5,8),true,(47831/500000)⟩⟩, .regular ⟨.polynomial 5,[18, 245, 256, 43, 23],⟨areaIndex (3,5,8),true,(133181/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 246, 257, 27, 24],⟨areaIndex (4,5,8),true,(71209/500000)⟩⟩, .regular ⟨.polynomial 43,[37, 281, 247, 16, 258, 47, 240],⟨areaIndex (2,7,8),true,(4993/50000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 270, 38, 19, 15, 7, 239],⟨areaIndex (0,2,7),true,(82751/500000)⟩⟩, .regular ⟨.polynomial 9,[288, 39, 257, 37, 286, 21, 220],⟨areaIndex (0,4,7),true,(144887/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[289, 261, 33, 38, 284, 23, 238],⟨areaIndex (0,3,8),true,(123701/1000000)⟩⟩, .regular ⟨.polynomial 28,[23, 288, 19, 8, 39, 259, 247],⟨areaIndex (3,5,7),true,(152849/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(152849/1000000)⟩, ⟨areaIndex (0,3,8),true,(123701/1000000)⟩, ⟨areaIndex (0,4,7),true,(144887/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(82751/500000)⟩, ⟨areaIndex (2,7,8),true,(4993/50000)⟩, ⟨areaIndex (4,5,8),true,(71209/500000)⟩,
   ⟨areaIndex (3,5,8),true,(133181/1000000)⟩, ⟨areaIndex (0,5,8),true,(47831/500000)⟩, ⟨areaIndex (4,5,9),true,(134157/500000)⟩,
   ⟨areaIndex (2,3,7),true,(28049/250000)⟩, ⟨areaIndex (1,2,4),true,(4241/40000)⟩, ⟨areaIndex (1,2,3),true,(103651/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[22, 251, 1, 36, 13, 29, 18],⟨areaIndex (0,7,9),true,(2429/25000)⟩⟩, .regular ⟨.polynomial 29,[4, 3, 267],⟨areaIndex (0,2,4),true,(403389/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[288, 9, 7],⟨areaIndex (0,4,5),true,(8277/25000)⟩⟩, .regular ⟨.polynomial 46,[10, 286, 255],⟨areaIndex (0,5,7),true,(140831/500000)⟩⟩,
   .regular ⟨.polynomial 30,[247, 278, 4],⟨areaIndex (1,5,7),false,(372161/500000)⟩⟩, .regular ⟨.polynomial 31,[228, 268, 11],⟨areaIndex (2,3,8),false,(680819/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[246, 269, 11],⟨areaIndex (2,4,8),false,(646159/1000000)⟩⟩, .regular ⟨.polynomial 47,[270, 11, 259],⟨areaIndex (2,5,7),true,(14293/50000)⟩⟩,
   .regular ⟨.polynomial 33,[16],⟨areaIndex (2,5,9),false,(365843/500000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(8277/25000)⟩⟩,
   .regular ⟨.polynomial 17,[34],⟨areaIndex (2,3,4),false,(140659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[257, 40, 10, 300, 297, 46, 26],⟨areaIndex (4,7,8),true,(59419/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(59419/500000)⟩, ⟨areaIndex (2,3,4),false,(140659/500000)⟩, ⟨areaIndex (0,2,5),true,(8277/25000)⟩,
   ⟨areaIndex (2,5,9),false,(365843/500000)⟩, ⟨areaIndex (2,5,7),true,(14293/50000)⟩, ⟨areaIndex (2,4,8),false,(646159/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(680819/1000000)⟩, ⟨areaIndex (1,5,7),false,(372161/500000)⟩, ⟨areaIndex (0,5,7),true,(140831/500000)⟩,
   ⟨areaIndex (0,4,5),true,(8277/25000)⟩, ⟨areaIndex (0,2,4),true,(403389/1000000)⟩, ⟨areaIndex (0,7,9),true,(2429/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[257, 17, 19, 298, 301, 272, 12],⟨areaIndex (3,7,8),true,(100173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[256, 13, 286, 287, 290, 281, 25],⟨areaIndex (2,7,9),true,(94663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 266, 285, 286, 290, 275, 274],⟨areaIndex (3,4,8),true,(49783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[9, 2, 19, 24, 39, 276, 20],⟨areaIndex (4,5,7),true,(48301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[256, 0, 8, 282, 14, 6],⟨areaIndex (0,2,7),true,(165729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[257, 1, 9, 283, 287, 42],⟨areaIndex (2,3,7),true,(22449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[258, 2, 10, 284, 258],⟨areaIndex (2,5,7),false,(595373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 7, 23, 285, 287, 277, 35],⟨areaIndex (3,7,9),true,(12547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 272, 24, 283, 10, 16],⟨areaIndex (0,5,8),true,(95713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 273, 25, 284, 46, 21],⟨areaIndex (3,5,8),true,(133219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 274, 26, 285, 46, 6],⟨areaIndex (4,5,8),true,(3561/25000)⟩⟩, .regular ⟨.polynomial 18,[10, 275],⟨areaIndex (2,3,5),true,(700023/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(700023/1000000)⟩, ⟨areaIndex (4,5,8),true,(3561/25000)⟩, ⟨areaIndex (3,5,8),true,(133219/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(95713/1000000)⟩, ⟨areaIndex (3,7,9),true,(12547/100000)⟩, ⟨areaIndex (2,5,7),false,(595373/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(22449/200000)⟩, ⟨areaIndex (0,2,7),true,(165729/1000000)⟩, ⟨areaIndex (4,5,7),true,(48301/250000)⟩,
   ⟨areaIndex (3,4,8),true,(49783/500000)⟩, ⟨areaIndex (2,7,9),true,(94663/1000000)⟩, ⟨areaIndex (3,7,8),true,(100173/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[12, 276],⟨areaIndex (2,4,5),true,(22459/31250)⟩⟩, .regular ⟨.polynomial 34,[8, 314, 7],⟨areaIndex (0,2,3),true,(185487/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 28, 292],⟨areaIndex (0,2,4),true,(12613/31250)⟩⟩, .regular ⟨.polynomial 21,[313, 6, 4],⟨areaIndex (0,4,5),true,(331153/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 311, 280],⟨areaIndex (0,5,7),true,(281713/1000000)⟩⟩, .regular ⟨.polynomial 37,[252, 292, 7],⟨areaIndex (2,3,8),false,(680781/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[296, 34, 18],⟨areaIndex (2,4,8),true,(155849/500000)⟩⟩, .regular ⟨.polynomial 22,[18, 11, 282],⟨areaIndex (3,8,9),true,(318643/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 286, 283],⟨areaIndex (4,8,9),true,(152419/500000)⟩⟩, .regular ⟨.polynomial 24,[328, 8, 23, 43, 281],⟨areaIndex (1,2,5),true,(57817/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 26, 24, 300, 274],⟨areaIndex (0,2,7),true,(82901/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 298, 25, 4, 275],⟨areaIndex (0,2,8),true,(79819/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(79819/500000)⟩, ⟨areaIndex (0,2,7),true,(82901/500000)⟩, ⟨areaIndex (1,2,5),true,(57817/500000)⟩,
   ⟨areaIndex (4,8,9),true,(152419/500000)⟩, ⟨areaIndex (3,8,9),true,(318643/1000000)⟩, ⟨areaIndex (2,4,8),true,(155849/500000)⟩,
   ⟨areaIndex (2,3,8),false,(680781/1000000)⟩, ⟨areaIndex (0,5,7),true,(281713/1000000)⟩, ⟨areaIndex (0,4,5),true,(331153/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(12613/31250)⟩, ⟨areaIndex (0,2,3),true,(185487/500000)⟩, ⟨areaIndex (2,4,5),true,(22459/31250)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[2, 301, 313, 11, 27],⟨areaIndex (1,2,4),true,(21209/200000)⟩⟩, .regular ⟨.polynomial 1,[307, 29, 13, 303, 277],⟨areaIndex (2,3,7),true,(112247/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 296, 303, 299, 27],⟨areaIndex (4,5,9),true,(268333/1000000)⟩⟩, .regular ⟨.polynomial 42,[29, 291, 10, 302, 20],⟨areaIndex (0,5,8),true,(95721/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 292, 303, 40, 21],⟨areaIndex (3,5,8),true,(66611/500000)⟩⟩, .regular ⟨.polynomial 6,[16, 293, 304, 25, 22],⟨areaIndex (4,5,8),true,(142441/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 328, 294, 15, 305, 44, 287],⟨areaIndex (2,7,8),true,(50003/500000)⟩⟩, .regular ⟨.polynomial 9,[334, 35, 303, 33, 332, 18, 266],⟨areaIndex (0,4,7),true,(144959/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[335, 307, 29, 34, 330, 20, 284],⟨areaIndex (0,3,8),true,(123731/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 334, 17, 7, 35, 305, 293],⟨areaIndex (3,5,7),true,(152907/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 297, 1, 32, 10, 26, 16],⟨areaIndex (0,7,9),true,(12163/125000)⟩⟩, .regular ⟨.polynomial 29,[12, 3, 313],⟨areaIndex (0,2,4),true,(403761/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(403761/1000000)⟩, ⟨areaIndex (0,7,9),true,(12163/125000)⟩, ⟨areaIndex (3,5,7),true,(152907/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(123731/1000000)⟩, ⟨areaIndex (0,4,7),true,(144959/1000000)⟩, ⟨areaIndex (2,7,8),true,(50003/500000)⟩,
   ⟨areaIndex (4,5,8),true,(142441/1000000)⟩, ⟨areaIndex (3,5,8),true,(66611/500000)⟩, ⟨areaIndex (0,5,8),true,(95721/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(268333/1000000)⟩, ⟨areaIndex (2,3,7),true,(112247/1000000)⟩, ⟨areaIndex (1,2,4),true,(21209/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[334, 8, 6],⟨areaIndex (0,4,5),true,(165581/500000)⟩⟩, .regular ⟨.polynomial 46,[9, 332, 301],⟨areaIndex (0,5,7),true,(281721/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[273, 313, 9],⟨areaIndex (2,3,8),false,(340389/500000)⟩⟩, .regular ⟨.polynomial 32,[291, 314, 9],⟨areaIndex (2,4,8),false,(80767/125000)⟩⟩,
   .regular ⟨.polynomial 47,[315, 9, 304],⟨areaIndex (2,5,7),true,(143003/500000)⟩⟩, .regular ⟨.polynomial 33,[14],⟨areaIndex (2,5,9),false,(731667/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(165581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[301, 35, 8, 344, 341, 40, 22],⟨areaIndex (4,7,8),true,(2971/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[301, 14, 16, 342, 345, 316, 10],⟨areaIndex (3,7,8),true,(5009/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 0, 14, 19, 32, 318, 15],⟨areaIndex (4,5,7),true,(7729/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[298, 0, 5, 324, 10, 3],⟨areaIndex (0,2,7),true,(6637/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[299, 1, 6, 325, 299],⟨areaIndex (2,5,7),false,(74419/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(74419/125000)⟩, ⟨areaIndex (0,2,7),true,(6637/40000)⟩, ⟨areaIndex (4,5,7),true,(7729/40000)⟩,
   ⟨areaIndex (3,7,8),true,(5009/50000)⟩, ⟨areaIndex (4,7,8),true,(2971/25000)⟩, ⟨areaIndex (0,2,5),true,(165581/500000)⟩,
   ⟨areaIndex (2,5,9),false,(731667/1000000)⟩, ⟨areaIndex (2,5,7),true,(143003/500000)⟩, ⟨areaIndex (2,4,8),false,(80767/125000)⟩,
   ⟨areaIndex (2,3,8),false,(340389/500000)⟩, ⟨areaIndex (0,5,7),true,(281721/1000000)⟩, ⟨areaIndex (0,4,5),true,(165581/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 4, 17, 326, 328, 318, 28],⟨areaIndex (3,7,9),true,(125477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 313, 18, 324, 6, 11],⟨areaIndex (0,5,8),true,(47869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 314, 19, 325, 37, 4],⟨areaIndex (4,5,8),true,(2849/20000)⟩⟩, .regular ⟨.polynomial 18,[6, 315],⟨areaIndex (2,3,5),true,(70003/100000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 316],⟨areaIndex (2,4,5),true,(71869/100000)⟩⟩, .regular ⟨.polynomial 35,[6, 21, 331],⟨areaIndex (0,2,4),true,(100971/250000)⟩⟩,
   .regular ⟨.polynomial 21,[352, 4, 3],⟨areaIndex (0,4,5),true,(82797/250000)⟩⟩, .regular ⟨.polynomial 36,[5, 350, 319],⟨areaIndex (0,5,7),true,(140869/500000)⟩⟩,
   .regular ⟨.polynomial 49,[308, 331, 5],⟨areaIndex (2,4,8),false,(646127/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 8, 320],⟨areaIndex (3,8,9),true,(318657/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 324, 321],⟨areaIndex (4,8,9),true,(7621/25000)⟩⟩, .regular ⟨.polynomial 24,[366, 6, 16, 34, 319],⟨areaIndex (1,2,5),true,(28913/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(28913/250000)⟩, ⟨areaIndex (4,8,9),true,(7621/25000)⟩, ⟨areaIndex (3,8,9),true,(318657/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(646127/1000000)⟩, ⟨areaIndex (0,5,7),true,(140869/500000)⟩, ⟨areaIndex (0,4,5),true,(82797/250000)⟩,
   ⟨areaIndex (0,2,4),true,(100971/250000)⟩, ⟨areaIndex (2,4,5),true,(71869/100000)⟩, ⟨areaIndex (2,3,5),true,(70003/100000)⟩,
   ⟨areaIndex (4,5,8),true,(2849/20000)⟩, ⟨areaIndex (0,5,8),true,(47869/500000)⟩, ⟨areaIndex (3,7,9),true,(125477/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[6, 19, 17, 338, 312],⟨areaIndex (0,2,7),true,(33193/200000)⟩⟩, .regular ⟨.polynomial 40,[18, 338, 365, 8, 321],⟨areaIndex (2,5,9),true,(110751/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 342, 351, 10, 20],⟨areaIndex (1,2,3),true,(51839/500000)⟩⟩, .regular ⟨.polynomial 41,[3, 340, 352, 10, 21],⟨areaIndex (1,2,4),true,(2121/20000)⟩⟩,
   .regular ⟨.polynomial 1,[346, 23, 12, 342, 316],⟨areaIndex (2,3,7),true,(112267/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 329, 9, 340, 17],⟨areaIndex (0,5,8),true,(95741/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 330, 341, 32, 18],⟨areaIndex (3,5,8),true,(133237/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 365, 331, 13, 342, 35, 324],⟨areaIndex (2,7,8),true,(3127/31250)⟩⟩,
   .regular ⟨.polynomial 9,[371, 27, 340, 25, 369, 15, 303],⟨areaIndex (0,4,7),true,(144987/1000000)⟩⟩, .regular ⟨.polynomial 44,[372, 344, 66, 26, 367, 17, 321],⟨areaIndex (0,3,8),true,(123741/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 371, 15, 5, 27, 342, 330],⟨areaIndex (3,5,7),true,(152927/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 2, 349],⟨areaIndex (0,2,4),true,(25247/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(25247/62500)⟩, ⟨areaIndex (3,5,7),true,(152927/1000000)⟩, ⟨areaIndex (0,3,8),true,(123741/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(144987/1000000)⟩, ⟨areaIndex (2,7,8),true,(3127/31250)⟩, ⟨areaIndex (3,5,8),true,(133237/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(95741/1000000)⟩, ⟨areaIndex (2,3,7),true,(112267/1000000)⟩, ⟨areaIndex (1,2,4),true,(2121/20000)⟩,
   ⟨areaIndex (1,2,3),true,(51839/500000)⟩, ⟨areaIndex (2,5,9),true,(110751/1000000)⟩, ⟨areaIndex (0,2,7),true,(33193/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 12,[370, 6, 21],⟨areaIndex (0,4,5),true,(331191/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 368, 337],⟨areaIndex (0,5,7),true,(281741/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[309, 349, 7],⟨areaIndex (2,3,8),false,(680763/1000000)⟩⟩, .regular ⟨.polynomial 50,[353, 7, 31],⟨areaIndex (2,4,8),true,(9747/31250)⟩⟩,
   .regular ⟨.polynomial 47,[351, 8, 340],⟨areaIndex (2,5,7),true,(17879/62500)⟩⟩, .regular ⟨.polynomial 51,[24],⟨areaIndex (2,4,9),false,(28131/100000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(331191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[338, 12, 13, 9, 386, 16, 19],⟨areaIndex (1,2,8),true,(48673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[337, 29, 14, 378, 381, 352, 9],⟨areaIndex (3,7,8),true,(50091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[336, 10, 366, 367, 370, 361, 19],⟨areaIndex (2,7,9),true,(94667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 1, 14, 17, 29, 355, 31],⟨areaIndex (4,5,7),true,(12077/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[335, 0, 6, 361, 11, 4],⟨areaIndex (0,2,7),true,(166017/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(166017/1000000)⟩, ⟨areaIndex (4,5,7),true,(12077/62500)⟩, ⟨areaIndex (2,7,9),true,(94667/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(50091/500000)⟩, ⟨areaIndex (1,2,8),true,(48673/500000)⟩, ⟨areaIndex (0,2,5),true,(331191/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(28131/100000)⟩, ⟨areaIndex (2,5,7),true,(17879/62500)⟩, ⟨areaIndex (2,4,8),true,(9747/31250)⟩,
   ⟨areaIndex (2,3,8),false,(680763/1000000)⟩, ⟨areaIndex (0,5,7),true,(281741/1000000)⟩, ⟨areaIndex (0,4,5),true,(331191/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[336, 1, 7, 362, 366, 32],⟨areaIndex (2,3,7),true,(4491/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[337, 2, 8, 363, 337],⟨areaIndex (2,5,7),false,(119069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[338, 35, 361, 10, 8, 323],⟨areaIndex (4,8,9),false,(311183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[30, 43, 19, 365, 367, 357, 29],⟨areaIndex (3,7,9),true,(125479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 352, 20, 363, 9, 14],⟨areaIndex (0,5,8),true,(95747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 353, 21, 364, 37, 18],⟨areaIndex (3,5,8),true,(66621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 354, 22, 365, 37, 7],⟨areaIndex (4,5,8),true,(142453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 354, 357, 47, 27, 11, 380],⟨areaIndex (1,2,7),true,(95599/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 356],⟨areaIndex (2,3,5),true,(10938/15625)⟩⟩, .regular ⟨.polynomial 34,[9, 394, 8],⟨areaIndex (0,2,3),true,(92823/250000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 25, 372],⟨areaIndex (0,2,4),true,(101001/250000)⟩⟩, .regular ⟨.polynomial 21,[393, 6, 4],⟨areaIndex (0,4,5),true,(207/625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(207/625)⟩, ⟨areaIndex (0,2,4),true,(101001/250000)⟩, ⟨areaIndex (0,2,3),true,(92823/250000)⟩,
   ⟨areaIndex (2,3,5),true,(10938/15625)⟩, ⟨areaIndex (1,2,7),true,(95599/1000000)⟩, ⟨areaIndex (4,5,8),true,(142453/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(66621/500000)⟩, ⟨areaIndex (0,5,8),true,(95747/1000000)⟩, ⟨areaIndex (3,7,9),true,(125479/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(311183/500000)⟩, ⟨areaIndex (2,5,7),false,(119069/200000)⟩, ⟨areaIndex (2,3,7),true,(4491/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[7, 391, 360],⟨areaIndex (0,5,7),true,(281747/1000000)⟩⟩, .regular ⟨.polynomial 37,[332, 372, 7],⟨areaIndex (2,3,8),false,(340379/500000)⟩⟩,
   .regular ⟨.polynomial 49,[350, 373, 7],⟨areaIndex (2,4,8),false,(161531/250000)⟩⟩, .regular ⟨.polynomial 22,[18, 11, 362],⟨areaIndex (3,8,9),true,(318661/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 23, 21, 378, 352],⟨areaIndex (0,2,7),true,(83017/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 376, 22, 25, 353],⟨areaIndex (0,2,8),true,(31959/200000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 366, 5, 377, 16],⟨areaIndex (0,5,8),true,(23937/250000)⟩⟩, .regular ⟨.polynomial 43,[26, 401, 367, 8, 378, 34, 360],⟨areaIndex (2,7,8),true,(100089/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[407, 27, 376, 25, 405, 51, 339],⟨areaIndex (0,4,7),true,(144997/1000000)⟩⟩, .regular ⟨.polynomial 44,[408, 380, 102, 26, 403, 12, 357],⟨areaIndex (0,3,8),true,(24749/200000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 407, 10, 21, 27, 378, 366],⟨areaIndex (3,5,7),true,(30587/200000)⟩⟩, .regular ⟨.polynomial 45,[13, 370, 1, 25, 5, 19, 9],⟨areaIndex (0,7,9),true,(19477/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(19477/200000)⟩, ⟨areaIndex (3,5,7),true,(30587/200000)⟩, ⟨areaIndex (0,3,8),true,(24749/200000)⟩,
   ⟨areaIndex (0,4,7),true,(144997/1000000)⟩, ⟨areaIndex (2,7,8),true,(100089/1000000)⟩, ⟨areaIndex (0,5,8),true,(23937/250000)⟩,
   ⟨areaIndex (0,2,8),true,(31959/200000)⟩, ⟨areaIndex (0,2,7),true,(83017/500000)⟩, ⟨areaIndex (3,8,9),true,(318661/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(161531/250000)⟩, ⟨areaIndex (2,3,8),false,(340379/500000)⟩, ⟨areaIndex (0,5,7),true,(281747/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 29,[7, 3, 386],⟨areaIndex (0,2,4),true,(404031/1000000)⟩⟩, .regular ⟨.polynomial 12,[407, 6, 18],⟨areaIndex (0,4,5),true,(331201/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 405, 374],⟨areaIndex (0,5,7),true,(70437/250000)⟩⟩, .regular ⟨.polynomial 30,[366, 397, 4],⟨areaIndex (1,5,7),false,(186059/250000)⟩⟩,
   .regular ⟨.polynomial 47,[387, 8, 376],⟨areaIndex (2,5,7),true,(286089/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (0,2,5),true,(331201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[372, 26, 6, 415, 412, 111, 55],⟨areaIndex (4,7,8),true,(118841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[372, 24, 12, 413, 416, 387, 8],⟨areaIndex (3,7,8),true,(100183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 380, 399, 400, 404, 389, 388],⟨areaIndex (3,4,8),true,(99567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 1, 13, 32, 64, 390, 26],⟨areaIndex (4,5,7),true,(38647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[370, 0, 5, 396, 9, 4],⟨areaIndex (0,2,7),true,(33211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[371, 1, 6, 397, 401, 26],⟨areaIndex (2,3,7),true,(56139/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(56139/500000)⟩, ⟨areaIndex (0,2,7),true,(33211/200000)⟩, ⟨areaIndex (4,5,7),true,(38647/200000)⟩,
   ⟨areaIndex (3,4,8),true,(99567/1000000)⟩, ⟨areaIndex (3,7,8),true,(100183/1000000)⟩, ⟨areaIndex (4,7,8),true,(118841/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(331201/1000000)⟩, ⟨areaIndex (2,5,7),true,(286089/1000000)⟩, ⟨areaIndex (1,5,7),false,(186059/250000)⟩,
   ⟨areaIndex (0,5,7),true,(70437/250000)⟩, ⟨areaIndex (0,4,5),true,(331201/1000000)⟩, ⟨areaIndex (0,2,4),true,(404031/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[372, 2, 7, 398, 372],⟨areaIndex (2,5,7),false,(297671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[22, 6, 17, 399, 401, 391, 21],⟨areaIndex (3,7,9),true,(3137/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 386, 18, 397, 8, 11],⟨areaIndex (0,5,8),true,(383/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 387, 19, 398, 30, 16],⟨areaIndex (3,5,8),true,(33311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 388, 20, 399, 71, 6],⟨areaIndex (4,5,8),true,(71227/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 389],⟨areaIndex (2,3,5),true,(700033/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 390],⟨areaIndex (2,4,5),true,(718691/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 428, 7],⟨areaIndex (0,2,3),true,(371333/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 23, 406],⟨areaIndex (0,2,4),true,(101013/250000)⟩⟩, .regular ⟨.polynomial 52,[430, 21, 7],⟨areaIndex (0,3,9),true,(63173/200000)⟩⟩,
   .regular ⟨.polynomial 21,[428, 7, 5],⟨areaIndex (0,4,5),true,(82801/250000)⟩⟩, .regular ⟨.polynomial 36,[8, 426, 395],⟨areaIndex (0,5,7),true,(1127/4000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(1127/4000)⟩, ⟨areaIndex (0,4,5),true,(82801/250000)⟩, ⟨areaIndex (0,3,9),true,(63173/200000)⟩,
   ⟨areaIndex (0,2,4),true,(101013/250000)⟩, ⟨areaIndex (0,2,3),true,(371333/1000000)⟩, ⟨areaIndex (2,4,5),true,(718691/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700033/1000000)⟩, ⟨areaIndex (4,5,8),true,(71227/500000)⟩, ⟨areaIndex (3,5,8),true,(33311/250000)⟩,
   ⟨areaIndex (0,5,8),true,(383/4000)⟩, ⟨areaIndex (3,7,9),true,(3137/25000)⟩, ⟨areaIndex (2,5,7),false,(297671/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 37,[367, 407, 8],⟨areaIndex (2,3,8),false,(170189/250000)⟩⟩, .regular ⟨.polynomial 38,[411, 29, 18],⟨areaIndex (2,4,8),true,(31193/100000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 12, 397],⟨areaIndex (3,8,9),true,(318663/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 410, 21, 1, 387],⟨areaIndex (0,2,8),true,(79907/500000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 413, 440, 9, 396],⟨areaIndex (2,5,9),true,(27689/250000)⟩⟩, .regular ⟨.polynomial 1,[419, 24, 11, 415, 389],⟨areaIndex (2,3,7),true,(112279/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 436, 402, 9, 413, 33, 395],⟨areaIndex (2,7,8),true,(100099/1000000)⟩⟩, .regular ⟨.polynomial 44,[442, 414, 22, 25, 437, 13, 391],⟨areaIndex (0,3,8),true,(61873/500000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 3, 5, 26, 10, 415, 375],⟨areaIndex (0,8,9),true,(163861/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 442, 10, 3, 27, 413, 401],⟨areaIndex (3,5,7),true,(76469/500000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 405, 2, 60, 6, 20, 9],⟨areaIndex (0,7,9),true,(48697/500000)⟩⟩, .regular ⟨.polynomial 54,[444, 0, 21],⟨areaIndex (0,3,9),true,(157937/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(157937/500000)⟩, ⟨areaIndex (0,7,9),true,(48697/500000)⟩, ⟨areaIndex (3,5,7),true,(76469/500000)⟩,
   ⟨areaIndex (0,8,9),true,(163861/1000000)⟩, ⟨areaIndex (0,3,8),true,(61873/500000)⟩, ⟨areaIndex (2,7,8),true,(100099/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112279/1000000)⟩, ⟨areaIndex (2,5,9),true,(27689/250000)⟩, ⟨areaIndex (0,2,8),true,(79907/500000)⟩,
   ⟨areaIndex (3,8,9),true,(318663/1000000)⟩, ⟨areaIndex (2,4,8),true,(31193/100000)⟩, ⟨areaIndex (2,3,8),false,(170189/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[422, 5, 29],⟨areaIndex (2,4,8),true,(15597/50000)⟩⟩, .regular ⟨.polynomial 47,[420, 6, 409],⟨areaIndex (2,5,7),true,(286099/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15],⟨areaIndex (0,2,5),true,(82801/250000)⟩⟩, .regular ⟨.polynomial 16,[21],⟨areaIndex (3,4,5),false,(299967/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21],⟨areaIndex (2,3,4),false,(281309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[406, 24, 26, 447, 450, 421, 7],⟨areaIndex (3,7,8),true,(12523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 0, 11, 12, 23, 423, 25],⟨areaIndex (4,5,7),true,(48309/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[403, 0, 5, 429, 403],⟨areaIndex (2,5,7),false,(595341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[0, 416, 13, 427, 5, 20],⟨areaIndex (0,5,8),true,(95751/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(95751/1000000)⟩, ⟨areaIndex (2,5,7),false,(595341/1000000)⟩, ⟨areaIndex (4,5,7),true,(48309/250000)⟩,
   ⟨areaIndex (3,7,8),true,(12523/125000)⟩, ⟨areaIndex (2,3,4),false,(281309/1000000)⟩, ⟨areaIndex (3,4,5),false,(299967/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(82801/250000)⟩, ⟨areaIndex (2,5,7),true,(286099/1000000)⟩, ⟨areaIndex (2,4,8),true,(15597/50000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(82801/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(157937/500000)⟩,
   ⟨areaIndex (0,4,5),true,(82801/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(1127/4000)⟩,
   ⟨areaIndex (0,5,8),true,(95751/1000000)⟩, ⟨areaIndex (0,7,9),true,(48697/500000)⟩, ⟨areaIndex (0,8,9),true,(163861/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(95599/1000000)⟩, ⟨areaIndex (2,3,4),false,(281309/1000000)⟩, ⟨areaIndex (2,4,5),true,(718691/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(15597/50000)⟩, ⟨areaIndex (3,4,5),false,(299967/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(76469/500000)⟩, ⟨areaIndex (3,7,8),true,(12523/125000)⟩, ⟨areaIndex (3,8,9),true,(318663/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(71227/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppStage0
