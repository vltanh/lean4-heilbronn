module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(143449/250000)), ((10339/31250),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(32898787259/40000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(17117/40000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(688944580127/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (32898787259/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (688944580127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 7 2 3 5 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 2 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 0 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (2,3,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,4,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,5,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (2,8,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .six 0 4 2 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 5 0 3 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 25, 23],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 23, 13],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 40, 46, 44, 11],⟨areaIndex (0,2,5),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 3,[29, 24, 28, 25, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 21, 44, 31, 6],⟨areaIndex (0,3,9),true,(5623/50000)⟩⟩, .regular ⟨.polynomial 5,[35, 22, 32, 24, 7],⟨areaIndex (3,5,9),true,(42759/250000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 16, 2, 18, 5],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 41, 1, 48, 34, 43, 7],⟨areaIndex (0,3,7),true,(108329/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 40, 33, 53, 49, 41, 11],⟨areaIndex (0,4,7),true,(2429/20000)⟩⟩, .regular ⟨.polynomial 9,[49, 2, 27, 6, 46, 39, 10],⟨areaIndex (0,3,8),true,(99131/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 44, 49, 30, 7, 24, 18],⟨areaIndex (5,7,9),true,(57109/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 46, 26],⟨areaIndex (0,3,5),true,(285131/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(285131/1000000)⟩, ⟨areaIndex (5,7,9),true,(57109/500000)⟩, ⟨areaIndex (0,3,8),true,(99131/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2429/20000)⟩, ⟨areaIndex (0,3,7),true,(108329/1000000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(42759/250000)⟩, ⟨areaIndex (0,3,9),true,(5623/50000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54217/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 13,[51],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 14,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[23, 41, 7, 57, 11, 43, 33],⟨areaIndex (3,7,9),true,(23763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[23, 37, 51, 58, 57, 48, 34],⟨areaIndex (3,4,7),true,(25001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[24, 38, 52, 59, 55, 42, 29],⟨areaIndex (4,7,8),true,(118107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[24, 34, 54, 9, 53, 2, 8],⟨areaIndex (7,8,9),true,(47803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[24, 32, 55, 57, 12, 2, 36],⟨areaIndex (3,7,8),true,(15307/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 36, 14, 49, 6],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 37, 15, 50, 53, 23],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 2, 44, 52, 53, 16],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(26331/250000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(15307/125000)⟩, ⟨areaIndex (7,8,9),true,(47803/500000)⟩, ⟨areaIndex (4,7,8),true,(118107/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25001/250000)⟩, ⟨areaIndex (3,7,9),true,(23763/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[25, 37, 0, 49, 51, 41, 18],⟨areaIndex (3,7,9),true,(6327/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[26, 38, 1, 50, 26],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[27, 38, 19, 50, 68, 12],⟨areaIndex (0,2,8),true,(157639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[4, 8, 48, 52, 69, 0],⟨areaIndex (0,2,7),true,(100781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 9, 49, 53, 54, 21],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 39, 10, 41, 71, 15, 1],⟨areaIndex (0,2,8),true,(195737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 40, 11, 42, 56, 1],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.polynomial 16,[60, 52, 10],⟨areaIndex (2,3,8),true,(38557/125000)⟩⟩,
   .regular ⟨.polynomial 0,[33, 57, 3],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 17,[58, 54, 14],⟨areaIndex (2,4,8),true,(304107/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 54, 23],⟨areaIndex (2,5,9),true,(12713/40000)⟩⟩, .regular ⟨.polynomial 19,[56, 55, 15],⟨areaIndex (2,8,9),true,(140803/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(140803/500000)⟩, ⟨areaIndex (2,5,9),true,(12713/40000)⟩, ⟨areaIndex (2,4,8),true,(304107/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (2,3,8),true,(38557/125000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(195737/1000000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (0,2,7),true,(100781/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(157639/1000000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,7,9),true,(6327/62500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[78, 57, 6, 61, 13],⟨areaIndex (0,2,7),true,(106043/1000000)⟩⟩, .regular ⟨.polynomial 21,[68, 2, 64, 63, 22],⟨areaIndex (2,4,9),true,(7041/62500)⟩⟩,
   .regular ⟨.polynomial 3,[64, 59, 63, 7, 15],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩, .regular ⟨.polynomial 4,[82, 56, 79, 66, 23],⟨areaIndex (0,3,9),true,(15727/100000)⟩⟩,
   .regular ⟨.polynomial 5,[70, 57, 67, 59, 24],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 22,[67, 58, 3, 60, 25],⟨areaIndex (4,5,9),true,(6129/25000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 59, 4, 60, 26],⟨areaIndex (4,8,9),true,(126663/1000000)⟩⟩, .regular ⟨.polynomial 6,[69, 53, 4, 55, 10],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[71, 1, 8, 61, 31],⟨areaIndex (3,8,9),true,(124081/1000000)⟩⟩, .regular ⟨.polynomial 9,[85, 1, 63, 31, 82, 75, 46],⟨areaIndex (0,3,8),true,(117607/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 80, 34, 66, 32, 21, 54],⟨areaIndex (5,7,9),true,(135489/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 82, 62],⟨areaIndex (0,3,5),true,(303607/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(303607/1000000)⟩, ⟨areaIndex (5,7,9),true,(135489/1000000)⟩, ⟨areaIndex (0,3,8),true,(117607/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(124081/1000000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (4,8,9),true,(126663/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(6129/25000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (0,3,9),true,(15727/100000)⟩,
   ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (2,4,9),true,(7041/62500)⟩, ⟨areaIndex (0,2,7),true,(106043/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[49, 73, 9],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,5,9),false,(18871/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[56, 70, 84, 13, 4, 18, 5],⟨areaIndex (3,7,8),true,(72183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[57, 71, 85, 14, 89, 77, 9],⟨areaIndex (4,5,7),true,(77579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[58, 72, 86, 15, 89, 18, 9],⟨areaIndex (4,7,8),true,(63339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[38, 68, 9, 21, 84, 54],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[55, 2, 15, 79, 81, 71, 13],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[56, 67, 11, 21, 82, 72, 14],⟨areaIndex (3,8,9),true,(35857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[2, 3, 77, 81, 98, 26],⟨areaIndex (0,2,7),true,(21333/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 4, 78, 82, 83, 13],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[9, 68, 5, 70, 100, 44, 1],⟨areaIndex (0,2,8),true,(202759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[10, 69, 6, 71, 85, 1],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(27647/250000)⟩, ⟨areaIndex (0,2,8),true,(202759/1000000)⟩, ⟨areaIndex (2,5,7),true,(111751/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(21333/200000)⟩, ⟨areaIndex (3,8,9),true,(35857/250000)⟩, ⟨areaIndex (3,7,9),true,(108421/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (4,7,8),true,(63339/500000)⟩, ⟨areaIndex (4,5,7),true,(77579/250000)⟩,
   ⟨areaIndex (3,7,8),true,(72183/500000)⟩, ⟨areaIndex (2,5,9),false,(18871/25000)⟩, ⟨areaIndex (4,5,7),false,(677603/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[89, 81, 9],⟨areaIndex (2,3,8),true,(165183/500000)⟩⟩, .regular ⟨.polynomial 0,[62, 86, 3],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩,
   .regular ⟨.polynomial 17,[87, 83, 9],⟨areaIndex (2,4,8),true,(156339/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 83, 16],⟨areaIndex (2,5,9),true,(4253/12500)⟩⟩,
   .regular ⟨.polynomial 20,[106, 85, 5, 89, 10],⟨areaIndex (0,2,7),true,(107641/1000000)⟩⟩, .regular ⟨.polynomial 21,[96, 1, 92, 91, 50],⟨areaIndex (2,4,9),true,(115583/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[92, 87, 91, 6, 12],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩, .regular ⟨.polynomial 22,[93, 84, 1, 86, 51],⟨areaIndex (4,5,9),true,(246049/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[94, 78, 1, 80, 6],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩, .regular ⟨.polynomial 27,[28, 111, 5, 109, 96, 107, 54],⟨areaIndex (0,4,9),true,(56071/250000)⟩⟩,
   .regular ⟨.polynomial 9,[110, 1, 88, 56, 107, 100, 71],⟨areaIndex (0,3,8),true,(7353/62500)⟩⟩, .regular ⟨.polynomial 28,[16, 57, 105, 101, 31, 4, 21],⟨areaIndex (0,3,7),true,(74433/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(74433/500000)⟩, ⟨areaIndex (0,3,8),true,(7353/62500)⟩, ⟨areaIndex (0,4,9),true,(56071/250000)⟩,
   ⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (4,5,9),true,(246049/1000000)⟩, ⟨areaIndex (2,5,7),true,(55887/500000)⟩,
   ⟨areaIndex (2,4,9),true,(115583/1000000)⟩, ⟨areaIndex (0,2,7),true,(107641/1000000)⟩, ⟨areaIndex (2,5,9),true,(4253/12500)⟩,
   ⟨areaIndex (2,4,8),true,(156339/500000)⟩, ⟨areaIndex (4,5,7),false,(338413/500000)⟩, ⟨areaIndex (2,3,8),true,(165183/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[102, 106, 24, 92, 58, 17, 80],⟨areaIndex (5,7,9),true,(69859/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 108, 88],⟨areaIndex (0,3,5),true,(9489/31250)⟩⟩,
   .regular ⟨.polynomial 25,[75, 99, 7],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,5,9),false,(753951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[84, 105, 4, 11, 113, 13, 94],⟨areaIndex (4,7,8),true,(130139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[83, 97, 111, 12, 6, 16, 21],⟨areaIndex (3,7,8),true,(15039/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[63, 93, 9, 17, 109, 79],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[80, 91, 10, 16, 106, 96, 38],⟨areaIndex (3,8,9),true,(144849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 3, 101, 105, 122, 21],⟨areaIndex (0,2,7),true,(107693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 4, 102, 106, 107, 12],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 92, 5, 94, 124, 68, 1],⟨areaIndex (0,2,8),true,(204443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[8, 93, 6, 95, 109, 1],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(27683/250000)⟩, ⟨areaIndex (0,2,8),true,(204443/1000000)⟩, ⟨areaIndex (2,5,7),true,(111847/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(107693/1000000)⟩, ⟨areaIndex (3,8,9),true,(144849/1000000)⟩, ⟨areaIndex (2,4,8),false,(334557/500000)⟩,
   ⟨areaIndex (3,7,8),true,(15039/100000)⟩, ⟨areaIndex (4,7,8),true,(130139/1000000)⟩, ⟨areaIndex (2,5,9),false,(753951/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(676803/1000000)⟩, ⟨areaIndex (0,3,5),true,(9489/31250)⟩, ⟨areaIndex (5,7,9),true,(69859/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[3, 118, 104],⟨areaIndex (0,2,9),true,(293693/1000000)⟩⟩, .regular ⟨.polynomial 16,[114, 106, 7],⟨areaIndex (2,3,8),true,(33639/100000)⟩⟩,
   .regular ⟨.polynomial 0,[87, 111, 4],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩, .regular ⟨.polynomial 17,[112, 108, 10],⟨areaIndex (2,4,8),true,(316139/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 108, 15],⟨areaIndex (2,5,9),true,(68913/200000)⟩⟩, .regular ⟨.polynomial 20,[131, 110, 6, 114, 10],⟨areaIndex (0,2,7),true,(13491/125000)⟩⟩,
   .regular ⟨.polynomial 21,[121, 1, 117, 116, 75],⟨areaIndex (2,4,9),true,(29037/250000)⟩⟩, .regular ⟨.polynomial 3,[117, 112, 116, 7, 12],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[118, 109, 1, 111, 76],⟨areaIndex (4,5,9),true,(246221/1000000)⟩⟩, .regular ⟨.polynomial 6,[119, 103, 1, 105, 6],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 111, 24, 121, 81],⟨areaIndex (0,3,9),true,(9839/62500)⟩⟩, .regular ⟨.polynomial 27,[54, 137, 6, 135, 122, 133, 80],⟨areaIndex (0,4,9),true,(112427/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(112427/500000)⟩, ⟨areaIndex (0,3,9),true,(9839/62500)⟩, ⟨areaIndex (2,5,8),true,(13843/125000)⟩,
   ⟨areaIndex (4,5,9),true,(246221/1000000)⟩, ⟨areaIndex (2,5,7),true,(111849/1000000)⟩, ⟨areaIndex (2,4,9),true,(29037/250000)⟩,
   ⟨areaIndex (0,2,7),true,(13491/125000)⟩, ⟨areaIndex (2,5,9),true,(68913/200000)⟩, ⟨areaIndex (2,4,8),true,(316139/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,3,8),true,(33639/100000)⟩, ⟨areaIndex (0,2,9),true,(293693/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[136, 2, 114, 82, 133, 126, 97],⟨areaIndex (0,3,8),true,(117651/1000000)⟩⟩, .regular ⟨.polynomial 28,[42, 83, 131, 127, 2, 5, 21],⟨areaIndex (0,3,7),true,(3727/25000)⟩⟩,
   .regular ⟨.polynomial 10,[128, 132, 24, 118, 84, 43, 106],⟨areaIndex (5,7,9),true,(69861/500000)⟩⟩, .regular ⟨.polynomial 25,[100, 124, 7],⟨areaIndex (4,5,7),false,(84591/125000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,5,9),false,(753779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[109, 130, 3, 11, 138, 13, 119],⟨areaIndex (4,7,8),true,(65389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[108, 122, 136, 12, 5, 16, 22],⟨areaIndex (3,7,8),true,(151439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[88, 118, 9, 17, 134, 104],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[0, 2, 125, 129, 146, 21],⟨areaIndex (0,2,7),true,(26983/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 3, 126, 130, 131, 11],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 116, 4, 118, 148, 92, 1],⟨areaIndex (0,2,8),true,(25597/125000)⟩⟩, .regular ⟨.polynomial 29,[2, 141, 127],⟨areaIndex (0,2,9),true,(73483/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(73483/250000)⟩, ⟨areaIndex (0,2,8),true,(25597/125000)⟩, ⟨areaIndex (2,5,7),true,(6991/62500)⟩,
   ⟨areaIndex (0,2,7),true,(26983/250000)⟩, ⟨areaIndex (2,4,8),false,(133817/200000)⟩, ⟨areaIndex (3,7,8),true,(151439/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(65389/500000)⟩, ⟨areaIndex (2,5,9),false,(753779/1000000)⟩, ⟨areaIndex (4,5,7),false,(84591/125000)⟩,
   ⟨areaIndex (5,7,9),true,(69861/500000)⟩, ⟨areaIndex (0,3,7),true,(3727/25000)⟩, ⟨areaIndex (0,3,8),true,(117651/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[137, 129, 5],⟨areaIndex (2,3,8),true,(337439/1000000)⟩⟩, .regular ⟨.polynomial 0,[110, 134, 3],⟨areaIndex (4,5,7),false,(676721/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[135, 131, 8],⟨areaIndex (2,4,8),true,(158389/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 131, 12],⟨areaIndex (2,5,9),true,(172289/500000)⟩⟩,
   .regular ⟨.polynomial 20,[154, 133, 5, 137, 8],⟨areaIndex (0,2,7),true,(107979/1000000)⟩⟩, .regular ⟨.polynomial 6,[139, 123, 7, 125, 3],⟨areaIndex (2,5,8),true,(55373/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 131, 18, 141, 101],⟨areaIndex (0,3,9),true,(15767/100000)⟩⟩, .regular ⟨.polynomial 27,[74, 157, 3, 155, 142, 153, 100],⟨areaIndex (0,4,9),true,(44971/200000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 102, 150, 146, 1, 10, 15],⟨areaIndex (0,3,7),true,(4661/31250)⟩⟩, .regular ⟨.polynomial 31,[4, 151, 137],⟨areaIndex (0,2,9),true,(293979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[126, 147, 1, 5, 155, 7, 136],⟨areaIndex (4,7,8),true,(26181/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[104, 134, 5, 10, 150, 120],⟨areaIndex (2,4,8),false,(669083/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(669083/1000000)⟩, ⟨areaIndex (4,7,8),true,(26181/200000)⟩, ⟨areaIndex (0,2,9),true,(293979/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(4661/31250)⟩, ⟨areaIndex (0,4,9),true,(44971/200000)⟩, ⟨areaIndex (0,3,9),true,(15767/100000)⟩,
   ⟨areaIndex (2,5,8),true,(55373/500000)⟩, ⟨areaIndex (0,2,7),true,(107979/1000000)⟩, ⟨areaIndex (2,5,9),true,(172289/500000)⟩,
   ⟨areaIndex (2,4,8),true,(158389/500000)⟩, ⟨areaIndex (4,5,7),false,(676721/1000000)⟩, ⟨areaIndex (2,3,8),true,(337439/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 130, 1, 132, 162, 106, 7],⟨areaIndex (0,2,8),true,(5121/25000)⟩⟩, .regular ⟨.polynomial 17,[146, 142, 2],⟨areaIndex (2,4,8),true,(63381/200000)⟩⟩,
   .regular ⟨.polynomial 20,[164, 143, 1, 147, 2],⟨areaIndex (0,2,7),true,(26997/250000)⟩⟩, .regular ⟨.polynomial 30,[5, 140, 7, 150, 110],⟨areaIndex (0,3,9),true,(39421/250000)⟩⟩,
   .regular ⟨.polynomial 28,[69, 110, 158, 154, 0, 18, 23],⟨areaIndex (0,3,7),true,(74577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[133, 154, 0, 2, 162, 3, 143],⟨areaIndex (4,7,8),true,(130927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 136, 0, 138, 168, 112, 3],⟨areaIndex (0,2,8),true,(51213/250000)⟩⟩, .regular ⟨.polynomial 17,[152, 148, 1],⟨areaIndex (2,4,8),true,(316927/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[170, 149, 1, 153, 8],⟨areaIndex (0,2,7),true,(107989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[137, 158, 4, 0, 166, 1, 147],⟨areaIndex (4,7,8),true,(130931/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[155, 151, 0],⟨areaIndex (2,4,8),true,(316931/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(316931/1000000)⟩, ⟨areaIndex (4,7,8),true,(130931/1000000)⟩, ⟨areaIndex (0,2,7),true,(107989/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(316927/1000000)⟩, ⟨areaIndex (0,2,8),true,(51213/250000)⟩, ⟨areaIndex (4,7,8),true,(130927/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(74577/500000)⟩, ⟨areaIndex (0,3,9),true,(39421/250000)⟩, ⟨areaIndex (0,2,7),true,(26997/250000)⟩,
   ⟨areaIndex (2,4,8),true,(63381/200000)⟩, ⟨areaIndex (0,2,8),true,(5121/25000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(316931/1000000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppStage0
