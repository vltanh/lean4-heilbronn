module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170457/1000000),(788577/1000000)), ((119863/1000000),(188523/250000)), ((21133/200000),(580613/1000000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(184347/250000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95799283/100000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,8),false,(162232369/200000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(30015327593/40000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(45169/100000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95799283/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (162232369/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30015327593/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (45169/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 7 2 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 3 7 0 2 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (3,4,5,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,3,9) 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .fan (2,4,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,8,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (3,4,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 0 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 8 2 3 4 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 2 3 4 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .six 7 9 2 3 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hbox hs,
   clause9_holds S hbox hs,
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 20, 13],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 18, 40, 28, 2],⟨areaIndex (0,3,4),true,(45107/250000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 24, 41, 33, 5],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[29, 16, 25, 17, 3],⟨areaIndex (2,5,8),true,(88933/500000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 17, 24, 18, 3],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 5,[32, 42, 22, 47, 27, 46, 7],⟨areaIndex (0,4,7),true,(105953/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 47, 45, 31, 3, 22, 16],⟨areaIndex (3,5,7),true,(1773/15625)⟩⟩, .regular ⟨.polynomial 7,[2, 21, 20],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 9,[24],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[49],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 11,[3],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(712163/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩, ⟨areaIndex (3,5,7),true,(1773/15625)⟩,
   ⟨areaIndex (0,4,7),true,(105953/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(88933/500000)⟩,
   ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,3,4),true,(45107/250000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[24, 38, 54, 55, 51, 33, 8],⟨areaIndex (4,7,8),true,(56789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 39, 55, 56, 50, 10, 28],⟨areaIndex (5,7,8),true,(101963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[25, 36, 9, 57, 55, 38, 30],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[25, 29, 52, 54, 24, 23],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[26, 30, 53, 55, 58, 33, 10],⟨areaIndex (3,7,8),true,(95453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 30, 52, 53, 16, 13, 33],⟨areaIndex (3,4,7),true,(104557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[23, 1, 47, 48, 49, 42, 37],⟨areaIndex (2,7,9),true,(28581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[21, 33, 16, 40, 47, 12],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[21, 34, 35, 0, 65, 64, 10],⟨areaIndex (0,2,8),true,(76653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, true⟩,[22, 35, 36, 1, 28, 27],⟨areaIndex (1,3,8),false,(24797/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[23, 36, 37, 2, 10, 11],⟨areaIndex (2,3,8),false,(266673/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(266673/500000)⟩, ⟨areaIndex (1,3,8),false,(24797/31250)⟩, ⟨areaIndex (0,2,8),true,(76653/250000)⟩,
   ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (2,7,9),true,(28581/250000)⟩, ⟨areaIndex (3,4,7),true,(104557/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(95453/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(101963/1000000)⟩, ⟨areaIndex (4,7,8),true,(56789/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[24, 37, 38, 3, 51, 25],⟨areaIndex (2,4,8),false,(290359/500000)⟩⟩, .regular ⟨.polynomial 13,[44, 10],⟨areaIndex (2,4,5),true,(701813/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 60, 10],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 46, 13],⟨areaIndex (2,4,8),true,(149789/500000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 8, 40],⟨areaIndex (2,8,9),true,(75081/250000)⟩⟩, .regular ⟨.polynomial 17,[8, 43, 42],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 4, 19, 62, 40],⟨areaIndex (1,2,5),true,(25867/250000)⟩⟩, .regular ⟨.polynomial 19,[41, 19, 20, 58, 5],⟨areaIndex (0,2,3),false,(339/400)⟩⟩,
   .regular ⟨.polynomial 20,[75, 51, 10, 53, 7],⟨areaIndex (0,2,7),true,(121439/1000000)⟩⟩, .regular ⟨.polynomial 21,[66, 7, 2, 60, 21],⟨areaIndex (1,2,4),true,(108853/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 5, 57, 6, 10],⟨areaIndex (2,4,9),true,(2973/25000)⟩⟩, .regular ⟨.polynomial 23,[9, 54, 56, 31, 10],⟨areaIndex (2,5,7),true,(140877/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(140877/1000000)⟩, ⟨areaIndex (2,4,9),true,(2973/25000)⟩, ⟨areaIndex (1,2,4),true,(108853/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(121439/1000000)⟩, ⟨areaIndex (0,2,3),false,(339/400)⟩, ⟨areaIndex (1,2,5),true,(25867/250000)⟩,
   ⟨areaIndex (3,4,5),true,(144793/500000)⟩, ⟨areaIndex (2,8,9),true,(75081/250000)⟩, ⟨areaIndex (2,4,8),true,(149789/500000)⟩,
   ⟨areaIndex (0,3,9),true,(298621/1000000)⟩, ⟨areaIndex (2,4,5),true,(701813/1000000)⟩, ⟨areaIndex (2,4,8),false,(290359/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 1,[79, 6, 75, 63, 37],⟨areaIndex (0,3,4),true,(46463/250000)⟩⟩, .regular ⟨.polynomial 24,[64, 50, 9, 7, 38],⟨areaIndex (3,4,8),true,(1109/10000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 53, 3, 8, 28],⟨areaIndex (2,3,4),true,(126669/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 54, 4, 1, 26],⟨areaIndex (4,8,9),true,(134147/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[66, 53, 14, 54, 40],⟨areaIndex (2,5,8),true,(35823/200000)⟩⟩, .regular ⟨.polynomial 27,[4, 5, 22, 30, 82, 15, 29],⟨areaIndex (0,4,7),true,(84687/500000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 1, 7, 56, 65, 55, 29],⟨areaIndex (5,8,9),true,(118843/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 55, 58, 62, 66, 29, 34],⟨areaIndex (3,7,8),true,(633/6250)⟩⟩,
   .regular ⟨.polynomial 30,[11, 85, 69],⟨areaIndex (0,2,3),true,(307439/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 59, 58],⟨areaIndex (3,4,5),true,(2969/10000)⟩⟩,
   .regular ⟨.polynomial 31,[59, 6, 3],⟨areaIndex (4,5,9),true,(34599/100000)⟩⟩, .regular ⟨.polynomial 8,[21],⟨areaIndex (2,4,9),false,(298187/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(298187/1000000)⟩, ⟨areaIndex (4,5,9),true,(34599/100000)⟩, ⟨areaIndex (3,4,5),true,(2969/10000)⟩,
   ⟨areaIndex (0,2,3),true,(307439/1000000)⟩, ⟨areaIndex (3,7,8),true,(633/6250)⟩, ⟨areaIndex (5,8,9),true,(118843/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(84687/500000)⟩, ⟨areaIndex (2,5,8),true,(35823/200000)⟩, ⟨areaIndex (4,8,9),true,(134147/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(126669/1000000)⟩, ⟨areaIndex (3,4,8),true,(1109/10000)⟩, ⟨areaIndex (0,3,4),true,(46463/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(65401/100000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 24] ⟨areaIndex (2,4,9),true,(129841/1000000)⟩,
   .regular ⟨.polynomial 11,[4],⟨areaIndex (2,3,5),false,(7031/10000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (2,4,5),false,(873331/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[26],⟨areaIndex (2,3,4),false,(298187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[21, 78, 94, 20, 91, 25, 15],⟨areaIndex (4,7,8),true,(118233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[22, 79, 95, 21, 90, 13, 68],⟨areaIndex (5,7,8),true,(102449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[65, 76, 13, 22, 28, 78, 70],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[33, 12, 84, 85, 86, 79, 27],⟨areaIndex (2,7,9),true,(58649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 70, 16, 29, 18, 11],⟨areaIndex (3,4,8),true,(57667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[33, 4, 77, 79, 47, 97, 94],⟨areaIndex (0,5,7),true,(10041/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[59, 72, 73, 1, 14, 102, 48],⟨areaIndex (0,2,8),true,(7779/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(7779/25000)⟩, ⟨areaIndex (0,5,7),true,(10041/62500)⟩, ⟨areaIndex (3,4,8),true,(57667/500000)⟩,
   ⟨areaIndex (2,7,9),true,(58649/500000)⟩, ⟨areaIndex (3,7,9),true,(114691/1000000)⟩, ⟨areaIndex (5,7,8),true,(102449/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(118233/1000000)⟩, ⟨areaIndex (2,3,4),false,(298187/1000000)⟩, ⟨areaIndex (2,4,5),false,(873331/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(7031/10000)⟩, ⟨areaIndex (2,4,9),true,(129841/1000000)⟩, ⟨areaIndex (2,5,9),false,(65401/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[60, 73, 74, 2, 21, 8],⟨areaIndex (2,4,8),false,(57379/100000)⟩⟩, .regular ⟨.polynomial 13,[80, 6],⟨areaIndex (2,4,5),true,(702299/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[103, 96, 6],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 15,[84, 82, 9],⟨areaIndex (2,4,8),true,(304233/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 7, 76],⟨areaIndex (2,8,9),true,(151649/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 79, 78],⟨areaIndex (3,4,5),true,(150667/500000)⟩⟩,
   .regular ⟨.polynomial 18,[112, 4, 55, 32, 76],⟨areaIndex (1,2,5),true,(108537/1000000)⟩⟩, .regular ⟨.polynomial 19,[77, 16, 56, 28, 5],⟨areaIndex (0,2,3),false,(416131/500000)⟩⟩,
   .regular ⟨.polynomial 20,[111, 87, 8, 89, 7],⟨areaIndex (0,2,7),true,(61821/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 19, 99, 7, 20],⟨areaIndex (1,2,4),true,(60707/500000)⟩⟩,
   .regular ⟨.polynomial 24,[31, 83, 6, 4, 18],⟨areaIndex (3,4,8),true,(118461/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 86, 21, 5, 61],⟨areaIndex (2,3,4),true,(66341/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(66341/500000)⟩, ⟨areaIndex (3,4,8),true,(118461/1000000)⟩, ⟨areaIndex (1,2,4),true,(60707/500000)⟩,
   ⟨areaIndex (0,2,7),true,(61821/500000)⟩, ⟨areaIndex (0,2,3),false,(416131/500000)⟩, ⟨areaIndex (1,2,5),true,(108537/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(150667/500000)⟩, ⟨areaIndex (2,8,9),true,(151649/500000)⟩, ⟨areaIndex (2,4,8),true,(304233/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(300691/1000000)⟩, ⟨areaIndex (2,4,5),true,(702299/1000000)⟩, ⟨areaIndex (2,4,8),false,(57379/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[8, 87, 22, 1, 19],⟨areaIndex (4,8,9),true,(146467/1000000)⟩⟩, .regular ⟨.polynomial 3,[99, 86, 11, 87, 73],⟨areaIndex (2,5,8),true,(179193/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[97, 1, 9, 89, 26],⟨areaIndex (3,8,9),true,(70137/500000)⟩⟩, .regular ⟨.polynomial 5,[3, 16, 9, 6, 13, 116, 24],⟨areaIndex (0,4,7),true,(176201/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 2, 26, 90, 99, 89, 23],⟨areaIndex (5,8,9),true,(31347/250000)⟩⟩, .regular ⟨.polynomial 29,[5, 89, 92, 96, 100, 23, 29],⟨areaIndex (3,7,8),true,(107261/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 119, 103],⟨areaIndex (0,2,3),true,(154821/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 93, 92],⟨areaIndex (3,4,5),true,(304461/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[93, 7, 3],⟨areaIndex (4,5,9),true,(72971/200000)⟩⟩, .regular ⟨.polynomial 8,[19],⟨areaIndex (2,4,9),false,(297701/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(127029/200000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 22] ⟨areaIndex (2,4,9),true,(133181/1000000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(133181/1000000)⟩, ⟨areaIndex (2,5,9),false,(127029/200000)⟩, ⟨areaIndex (2,4,9),false,(297701/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(72971/200000)⟩, ⟨areaIndex (3,4,5),true,(304461/1000000)⟩, ⟨areaIndex (0,2,3),true,(154821/500000)⟩,
   ⟨areaIndex (3,7,8),true,(107261/1000000)⟩, ⟨areaIndex (5,8,9),true,(31347/250000)⟩, ⟨areaIndex (0,4,7),true,(176201/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(70137/500000)⟩, ⟨areaIndex (2,5,8),true,(179193/1000000)⟩, ⟨areaIndex (4,8,9),true,(146467/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[4],⟨areaIndex (2,3,5),false,(695539/1000000)⟩⟩, .regular ⟨.polynomial 12,[13],⟨areaIndex (2,4,5),false,(433659/500000)⟩⟩,
   .regular ⟨.polynomial 12,[24],⟨areaIndex (2,3,4),false,(297701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 112, 128, 18, 125, 23, 16],⟨areaIndex (4,7,8),true,(60193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 113, 129, 19, 124, 14, 102],⟨areaIndex (5,7,8),true,(102631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[99, 110, 13, 20, 26, 112, 104],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[67, 12, 118, 119, 120, 113, 25],⟨areaIndex (2,7,9),true,(117647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 104, 17, 27, 19, 11],⟨areaIndex (3,4,8),true,(1891/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[31, 4, 111, 113, 81, 131, 128],⟨areaIndex (0,5,7),true,(162171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[93, 106, 107, 1, 14, 136, 82],⟨areaIndex (0,2,8),true,(38939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[94, 107, 108, 2, 7, 9],⟨areaIndex (2,3,8),false,(520711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[95, 108, 109, 3, 23, 9],⟨areaIndex (2,4,8),false,(568739/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(568739/1000000)⟩, ⟨areaIndex (2,3,8),false,(520711/1000000)⟩, ⟨areaIndex (0,2,8),true,(38939/125000)⟩,
   ⟨areaIndex (0,5,7),true,(162171/1000000)⟩, ⟨areaIndex (3,4,8),true,(1891/15625)⟩, ⟨areaIndex (2,7,9),true,(117647/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(114909/1000000)⟩, ⟨areaIndex (5,7,8),true,(102631/1000000)⟩, ⟨areaIndex (4,7,8),true,(60193/500000)⟩,
   ⟨areaIndex (2,3,4),false,(297701/1000000)⟩, ⟨areaIndex (2,4,5),false,(433659/500000)⟩, ⟨areaIndex (2,3,5),false,(695539/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[115, 7],⟨areaIndex (2,4,5),true,(702481/1000000)⟩⟩, .regular ⟨.polynomial 14,[138, 131, 7],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[119, 117, 10],⟨areaIndex (2,4,8),true,(153193/500000)⟩⟩, .regular ⟨.polynomial 16,[118, 8, 111],⟨areaIndex (2,8,9),true,(303647/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 114, 113],⟨areaIndex (3,4,5),true,(19189/62500)⟩⟩, .regular ⟨.polynomial 18,[147, 4, 90, 31, 111],⟨areaIndex (1,2,5),true,(112531/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[112, 17, 91, 30, 5],⟨areaIndex (0,2,3),false,(820169/1000000)⟩⟩, .regular ⟨.polynomial 20,[146, 122, 9, 124, 7],⟨areaIndex (0,2,7),true,(62399/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 20, 134, 7, 21],⟨areaIndex (1,2,4),true,(25291/200000)⟩⟩, .regular ⟨.polynomial 24,[33, 118, 6, 4, 19],⟨areaIndex (3,4,8),true,(24537/200000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 121, 22, 5, 96],⟨areaIndex (2,3,4),true,(26989/200000)⟩⟩, .regular ⟨.polynomial 3,[133, 120, 10, 121, 107],⟨areaIndex (2,5,8),true,(89611/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(89611/500000)⟩, ⟨areaIndex (2,3,4),true,(26989/200000)⟩, ⟨areaIndex (3,4,8),true,(24537/200000)⟩,
   ⟨areaIndex (1,2,4),true,(25291/200000)⟩, ⟨areaIndex (0,2,7),true,(62399/500000)⟩, ⟨areaIndex (0,2,3),false,(820169/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(112531/1000000)⟩, ⟨areaIndex (3,4,5),true,(19189/62500)⟩, ⟨areaIndex (2,8,9),true,(303647/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(153193/500000)⟩, ⟨areaIndex (0,3,9),true,(300909/1000000)⟩, ⟨areaIndex (2,4,5),true,(702481/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[9, 33, 8, 2, 13],⟨areaIndex (4,8,9),true,(154079/1000000)⟩⟩, .regular ⟨.polynomial 35,[132, 0, 9, 124, 27],⟨areaIndex (3,8,9),true,(14299/100000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 17, 9, 6, 13, 151, 25],⟨areaIndex (0,4,7),true,(564/3125)⟩⟩, .regular ⟨.polynomial 28,[126, 3, 27, 125, 134, 124, 24],⟨areaIndex (5,8,9),true,(25329/200000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 124, 127, 131, 135, 24, 30],⟨areaIndex (3,7,8),true,(6801/62500)⟩⟩, .regular ⟨.polynomial 30,[9, 154, 138],⟨areaIndex (0,2,3),true,(155399/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 128, 127],⟨areaIndex (3,4,5),true,(61737/200000)⟩⟩, .regular ⟨.polynomial 31,[128, 6, 3],⟨areaIndex (4,5,9),true,(93431/250000)⟩⟩,
   .regular ⟨.polynomial 8,[19],⟨areaIndex (2,4,9),false,(297519/1000000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(156569/250000)⟩⟩,
   .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 22] ⟨areaIndex (2,4,9),true,(134833/1000000)⟩, .regular ⟨.polynomial 11,[4],⟨areaIndex (2,3,5),false,(138263/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(138263/200000)⟩, ⟨areaIndex (2,4,9),true,(134833/1000000)⟩, ⟨areaIndex (2,5,9),false,(156569/250000)⟩,
   ⟨areaIndex (2,4,9),false,(297519/1000000)⟩, ⟨areaIndex (4,5,9),true,(93431/250000)⟩, ⟨areaIndex (3,4,5),true,(61737/200000)⟩,
   ⟨areaIndex (0,2,3),true,(155399/500000)⟩, ⟨areaIndex (3,7,8),true,(6801/62500)⟩, ⟨areaIndex (5,8,9),true,(25329/200000)⟩,
   ⟨areaIndex (0,4,7),true,(564/3125)⟩, ⟨areaIndex (3,8,9),true,(14299/100000)⟩, ⟨areaIndex (4,8,9),true,(154079/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[13],⟨areaIndex (2,4,5),false,(173011/200000)⟩⟩, .regular ⟨.polynomial 12,[24],⟨areaIndex (2,3,4),false,(297519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 147, 163, 18, 160, 23, 16],⟨areaIndex (4,7,8),true,(121713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 148, 164, 19, 159, 15, 137],⟨areaIndex (5,7,8),true,(12847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[134, 145, 13, 20, 26, 147, 139],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[102, 12, 153, 154, 155, 148, 25],⟨areaIndex (2,7,9),true,(14711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 139, 18, 27, 19, 11],⟨areaIndex (3,4,8),true,(123837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[31, 4, 146, 148, 116, 166, 163],⟨areaIndex (0,5,7),true,(163219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[128, 141, 142, 1, 14, 171, 117],⟨areaIndex (0,2,8),true,(311697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[129, 142, 143, 2, 7, 9],⟨areaIndex (2,3,8),false,(517809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[130, 143, 144, 3, 23, 9],⟨areaIndex (2,4,8),false,(283419/500000)⟩⟩, .regular ⟨.polynomial 13,[150, 7],⟨areaIndex (2,4,5),true,(351313/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(351313/500000)⟩, ⟨areaIndex (2,4,8),false,(283419/500000)⟩, ⟨areaIndex (2,3,8),false,(517809/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(311697/1000000)⟩, ⟨areaIndex (0,5,7),true,(163219/1000000)⟩, ⟨areaIndex (3,4,8),true,(123837/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14711/125000)⟩, ⟨areaIndex (3,7,9),true,(28733/250000)⟩, ⟨areaIndex (5,7,8),true,(12847/125000)⟩,
   ⟨areaIndex (4,7,8),true,(121713/1000000)⟩, ⟨areaIndex (2,3,4),false,(297519/1000000)⟩, ⟨areaIndex (2,4,5),false,(173011/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[173, 166, 7],⟨areaIndex (0,3,9),true,(75233/250000)⟩⟩, .regular ⟨.polynomial 15,[154, 152, 10],⟨areaIndex (2,4,8),true,(307713/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[153, 8, 146],⟨areaIndex (2,8,9),true,(37961/125000)⟩⟩, .regular ⟨.polynomial 17,[8, 149, 148],⟨areaIndex (3,4,5),true,(309837/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[182, 4, 125, 31, 146],⟨areaIndex (1,2,5),true,(57071/500000)⟩⟩, .regular ⟨.polynomial 19,[147, 17, 126, 30, 5],⟨areaIndex (0,2,3),false,(406901/500000)⟩⟩,
   .regular ⟨.polynomial 20,[181, 157, 9, 159, 7],⟨areaIndex (0,2,7),true,(125247/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 20, 169, 7, 21],⟨areaIndex (1,2,4),true,(128911/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 153, 6, 4, 19],⟨areaIndex (3,4,8),true,(124721/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 156, 22, 5, 131],⟨areaIndex (2,3,4),true,(17011/125000)⟩⟩,
   .regular ⟨.polynomial 3,[168, 155, 10, 156, 142],⟨areaIndex (2,5,8),true,(35849/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 33, 8, 2, 13],⟨areaIndex (4,8,9),true,(3953/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3953/25000)⟩, ⟨areaIndex (2,5,8),true,(35849/200000)⟩, ⟨areaIndex (2,3,4),true,(17011/125000)⟩,
   ⟨areaIndex (3,4,8),true,(124721/1000000)⟩, ⟨areaIndex (1,2,4),true,(128911/1000000)⟩, ⟨areaIndex (0,2,7),true,(125247/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(406901/500000)⟩, ⟨areaIndex (1,2,5),true,(57071/500000)⟩, ⟨areaIndex (3,4,5),true,(309837/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(37961/125000)⟩, ⟨areaIndex (2,4,8),true,(307713/1000000)⟩, ⟨areaIndex (0,3,9),true,(75233/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[167, 0, 9, 159, 27],⟨areaIndex (3,8,9),true,(72177/500000)⟩⟩, .regular ⟨.polynomial 5,[3, 17, 9, 6, 13, 186, 25],⟨areaIndex (0,4,7),true,(36557/200000)⟩⟩,
   .regular ⟨.polynomial 28,[161, 3, 27, 160, 169, 159, 24],⟨areaIndex (5,8,9),true,(63623/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 159, 162, 166, 170, 24, 30],⟨areaIndex (3,7,8),true,(21931/200000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 189, 173],⟨areaIndex (0,2,3),true,(311247/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 163, 162],⟨areaIndex (3,4,5),true,(310721/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[163, 6, 3],⟨areaIndex (4,5,9),true,(189183/500000)⟩⟩, .regular ⟨.polynomial 8,[19],⟨areaIndex (2,4,9),false,(148687/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(310817/500000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 22] ⟨areaIndex (2,4,9),true,(16927/125000)⟩,
   .regular ⟨.polynomial 11,[4],⟨areaIndex (2,3,5),false,(689279/1000000)⟩⟩, .regular ⟨.polynomial 12,[13],⟨areaIndex (2,4,5),false,(107989/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(107989/125000)⟩, ⟨areaIndex (2,3,5),false,(689279/1000000)⟩, ⟨areaIndex (2,4,9),true,(16927/125000)⟩,
   ⟨areaIndex (2,5,9),false,(310817/500000)⟩, ⟨areaIndex (2,4,9),false,(148687/500000)⟩, ⟨areaIndex (4,5,9),true,(189183/500000)⟩,
   ⟨areaIndex (3,4,5),true,(310721/1000000)⟩, ⟨areaIndex (0,2,3),true,(311247/1000000)⟩, ⟨areaIndex (3,7,8),true,(21931/200000)⟩,
   ⟨areaIndex (5,8,9),true,(63623/500000)⟩, ⟨areaIndex (0,4,7),true,(36557/200000)⟩, ⟨areaIndex (3,8,9),true,(72177/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[24],⟨areaIndex (2,3,4),false,(148687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 182, 198, 18, 195, 23, 16],⟨areaIndex (4,7,8),true,(122419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 183, 199, 19, 194, 15, 172],⟨areaIndex (5,7,8),true,(20571/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[169, 180, 13, 20, 26, 182, 174],⟨areaIndex (3,7,9),true,(22987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[137, 12, 188, 189, 190, 183, 25],⟨areaIndex (2,7,9),true,(29423/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[5, 174, 18, 27, 9, 8],⟨areaIndex (2,8,9),false,(243719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 175, 19, 28, 20, 12],⟨areaIndex (3,4,8),true,(31331/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[163, 176, 177, 0, 14, 206, 152],⟨areaIndex (0,2,8),true,(38971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[164, 177, 178, 1, 7, 9],⟨areaIndex (2,3,8),false,(516401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[165, 178, 179, 2, 23, 9],⟨areaIndex (2,4,8),false,(565877/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[185, 7],⟨areaIndex (2,4,5),true,(140541/200000)⟩⟩, .regular ⟨.polynomial 14,[208, 201, 7],⟨areaIndex (0,3,9),true,(60187/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(60187/200000)⟩, ⟨areaIndex (2,4,5),true,(140541/200000)⟩, ⟨areaIndex (2,4,8),false,(565877/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(516401/1000000)⟩, ⟨areaIndex (0,2,8),true,(38971/125000)⟩, ⟨areaIndex (3,4,8),true,(31331/250000)⟩,
   ⟨areaIndex (2,8,9),false,(243719/500000)⟩, ⟨areaIndex (2,7,9),true,(29423/250000)⟩, ⟨areaIndex (3,7,9),true,(22987/200000)⟩,
   ⟨areaIndex (5,7,8),true,(20571/200000)⟩, ⟨areaIndex (4,7,8),true,(122419/1000000)⟩, ⟨areaIndex (2,3,4),false,(148687/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[189, 187, 10],⟨areaIndex (2,4,8),true,(308419/1000000)⟩⟩, .regular ⟨.polynomial 16,[188, 8, 181],⟨areaIndex (2,8,9),true,(75923/250000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 184, 183],⟨areaIndex (3,4,5),true,(77831/250000)⟩⟩, .regular ⟨.polynomial 18,[217, 4, 160, 31, 181],⟨areaIndex (1,2,5),true,(114927/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[182, 17, 161, 30, 5],⟨areaIndex (0,2,3),false,(405351/500000)⟩⟩, .regular ⟨.polynomial 20,[216, 192, 9, 194, 7],⟨areaIndex (0,2,7),true,(125471/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 20, 204, 7, 21],⟨areaIndex (1,2,4),true,(32541/250000)⟩⟩, .regular ⟨.polynomial 22,[33, 5, 198, 6, 10],⟨areaIndex (2,4,9),true,(16947/125000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 189, 7, 5, 20],⟨areaIndex (3,4,8),true,(125793/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 192, 1, 6, 167],⟨areaIndex (2,3,4),true,(68323/500000)⟩⟩,
   .regular ⟨.polynomial 3,[204, 191, 11, 192, 178],⟨areaIndex (2,5,8),true,(89629/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 34, 9, 2, 14],⟨areaIndex (4,8,9),true,(160193/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(160193/1000000)⟩, ⟨areaIndex (2,5,8),true,(89629/500000)⟩, ⟨areaIndex (2,3,4),true,(68323/500000)⟩,
   ⟨areaIndex (3,4,8),true,(125793/1000000)⟩, ⟨areaIndex (2,4,9),true,(16947/125000)⟩, ⟨areaIndex (1,2,4),true,(32541/250000)⟩,
   ⟨areaIndex (0,2,7),true,(125471/1000000)⟩, ⟨areaIndex (0,2,3),false,(405351/500000)⟩, ⟨areaIndex (1,2,5),true,(114927/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(77831/250000)⟩, ⟨areaIndex (2,8,9),true,(75923/250000)⟩, ⟨areaIndex (2,4,8),true,(308419/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[195, 1, 4, 194, 203, 193, 23],⟨areaIndex (5,8,9),true,(15943/125000)⟩⟩, .regular ⟨.polynomial 29,[3, 193, 196, 200, 204, 23, 29],⟨areaIndex (3,7,8),true,(110103/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 223, 207],⟨areaIndex (0,2,3),true,(311471/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 197, 196],⟨areaIndex (3,4,5),true,(311793/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[197, 4, 3],⟨areaIndex (4,5,9),true,(380737/1000000)⟩⟩, .regular ⟨.polynomial 8,[18],⟨areaIndex (2,4,9),false,(59459/200000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(619263/1000000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 21] ⟨areaIndex (2,4,9),true,(135703/1000000)⟩,
   .support 37 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [19, 26] ⟨areaIndex (4,8,9),true,(161463/1000000)⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (2,3,5),false,(688207/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12],⟨areaIndex (2,4,5),false,(431677/500000)⟩⟩, .regular ⟨.polynomial 12,[24],⟨areaIndex (2,3,4),false,(59459/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(59459/200000)⟩, ⟨areaIndex (2,4,5),false,(431677/500000)⟩, ⟨areaIndex (2,3,5),false,(688207/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(161463/1000000)⟩, ⟨areaIndex (2,4,9),true,(135703/1000000)⟩, ⟨areaIndex (2,5,9),false,(619263/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(59459/200000)⟩, ⟨areaIndex (4,5,9),true,(380737/1000000)⟩, ⟨areaIndex (3,4,5),true,(311793/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(311471/1000000)⟩, ⟨areaIndex (3,7,8),true,(110103/1000000)⟩, ⟨areaIndex (5,8,9),true,(15943/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 217, 233, 18, 230, 23, 15],⟨areaIndex (4,7,8),true,(122787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 218, 234, 19, 229, 14, 207],⟨areaIndex (5,7,8),true,(20579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[171, 12, 222, 223, 224, 217, 24],⟨areaIndex (2,7,9),true,(117693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[4, 208, 16, 26, 9, 8],⟨areaIndex (2,8,9),false,(485707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 209, 17, 27, 18, 12],⟨areaIndex (3,4,8),true,(63051/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[197, 210, 211, 0, 14, 240, 186],⟨areaIndex (0,2,8),true,(77951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[198, 211, 212, 1, 6, 8],⟨areaIndex (2,3,8),false,(515659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[199, 212, 213, 2, 21, 8],⟨areaIndex (2,4,8),false,(565409/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[219, 6],⟨areaIndex (2,4,5),true,(140549/200000)⟩⟩, .regular ⟨.polynomial 15,[222, 220, 8],⟨areaIndex (2,4,8),true,(308787/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[221, 7, 214],⟨areaIndex (2,8,9),true,(303693/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 217, 216],⟨areaIndex (3,4,5),true,(156051/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(156051/500000)⟩, ⟨areaIndex (2,8,9),true,(303693/1000000)⟩, ⟨areaIndex (2,4,8),true,(308787/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(140549/200000)⟩, ⟨areaIndex (2,4,8),false,(565409/1000000)⟩, ⟨areaIndex (2,3,8),false,(515659/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(77951/250000)⟩, ⟨areaIndex (3,4,8),true,(63051/500000)⟩, ⟨areaIndex (2,8,9),false,(485707/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117693/1000000)⟩, ⟨areaIndex (5,7,8),true,(20579/200000)⟩, ⟨areaIndex (4,7,8),true,(122787/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[250, 3, 193, 29, 214],⟨areaIndex (1,2,5),true,(1802/15625)⟩⟩, .regular ⟨.polynomial 19,[215, 15, 194, 27, 4],⟨areaIndex (0,2,3),false,(809089/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[249, 225, 8, 227, 6],⟨areaIndex (0,2,7),true,(125581/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 19, 237, 6, 20],⟨areaIndex (1,2,4),true,(130809/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[30, 5, 231, 6, 9],⟨areaIndex (2,4,9),true,(68083/500000)⟩⟩, .regular ⟨.polynomial 24,[31, 222, 7, 5, 18],⟨areaIndex (3,4,8),true,(25269/200000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 225, 1, 6, 200],⟨areaIndex (2,3,4),true,(137019/1000000)⟩⟩, .regular ⟨.polynomial 3,[237, 224, 10, 225, 211],⟨areaIndex (2,5,8),true,(2801/15625)⟩⟩,
   .regular ⟨.polynomial 28,[227, 0, 3, 226, 235, 225, 20],⟨areaIndex (5,8,9),true,(25553/200000)⟩⟩, .regular ⟨.polynomial 30,[6, 254, 238],⟨areaIndex (0,2,3),true,(311581/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 228, 227],⟨areaIndex (3,4,5),true,(62469/200000)⟩⟩, .regular ⟨.polynomial 31,[228, 26, 2],⟨areaIndex (4,5,9),true,(95557/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(95557/250000)⟩, ⟨areaIndex (3,4,5),true,(62469/200000)⟩, ⟨areaIndex (0,2,3),true,(311581/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(25553/200000)⟩, ⟨areaIndex (2,5,8),true,(2801/15625)⟩, ⟨areaIndex (2,3,4),true,(137019/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25269/200000)⟩, ⟨areaIndex (2,4,9),true,(68083/500000)⟩, ⟨areaIndex (1,2,4),true,(130809/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(125581/1000000)⟩, ⟨areaIndex (0,2,3),false,(809089/1000000)⟩, ⟨areaIndex (1,2,5),true,(1802/15625)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 8,[15],⟨areaIndex (2,4,9),false,(59451/200000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(154443/250000)⟩⟩,
   .support 37 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [16, 22] ⟨areaIndex (4,8,9),true,(81089/500000)⟩, .regular ⟨.polynomial 11,[4],⟨areaIndex (2,3,5),false,(137531/200000)⟩⟩,
   .regular ⟨.polynomial 12,[9],⟨areaIndex (2,4,5),false,(862981/1000000)⟩⟩, .regular ⟨.polynomial 12,[20],⟨areaIndex (2,3,4),false,(59451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[16, 247, 263, 15, 260, 20, 12],⟨areaIndex (4,7,8),true,(122979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 248, 264, 16, 259, 11, 237],⟨areaIndex (5,7,8),true,(20583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 237, 12, 22, 7, 6],⟨areaIndex (2,8,9),false,(242309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[4, 238, 13, 23, 14, 10],⟨areaIndex (3,4,8),true,(126527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[226, 239, 240, 0, 12, 269, 215],⟨areaIndex (0,2,8),true,(155911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[227, 240, 241, 1, 5, 7],⟨areaIndex (2,3,8),false,(515277/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(515277/1000000)⟩, ⟨areaIndex (0,2,8),true,(155911/500000)⟩, ⟨areaIndex (3,4,8),true,(126527/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(242309/500000)⟩, ⟨areaIndex (5,7,8),true,(20583/200000)⟩, ⟨areaIndex (4,7,8),true,(122979/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(59451/200000)⟩, ⟨areaIndex (2,4,5),false,(862981/1000000)⟩, ⟨areaIndex (2,3,5),false,(137531/200000)⟩,
   ⟨areaIndex (4,8,9),true,(81089/500000)⟩, ⟨areaIndex (2,5,9),false,(154443/250000)⟩, ⟨areaIndex (2,4,9),false,(59451/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[228, 241, 242, 2, 17, 7],⟨areaIndex (2,4,8),false,(113019/200000)⟩⟩, .regular ⟨.polynomial 13,[248, 5],⟨areaIndex (2,4,5),true,(140553/200000)⟩⟩,
   .regular ⟨.polynomial 15,[251, 249, 7],⟨areaIndex (2,4,8),true,(308979/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 245, 244],⟨areaIndex (3,4,5),true,(312527/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[278, 2, 221, 24, 242],⟨areaIndex (1,2,5),true,(57767/500000)⟩⟩, .regular ⟨.polynomial 19,[243, 13, 222, 22, 3],⟨areaIndex (0,2,3),false,(404113/500000)⟩⟩,
   .regular ⟨.polynomial 20,[277, 253, 7, 255, 5],⟨areaIndex (0,2,7),true,(62827/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 26, 265, 5, 17],⟨areaIndex (1,2,4),true,(6563/50000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 33, 259, 5, 8],⟨areaIndex (2,4,9),true,(68261/500000)⟩⟩, .regular ⟨.polynomial 24,[26, 250, 6, 5, 16],⟨areaIndex (3,4,8),true,(63331/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 253, 1, 6, 228],⟨areaIndex (2,3,4),true,(34309/250000)⟩⟩, .regular ⟨.polynomial 3,[265, 252, 9, 253, 239],⟨areaIndex (2,5,8),true,(44817/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(44817/250000)⟩, ⟨areaIndex (2,3,4),true,(34309/250000)⟩, ⟨areaIndex (3,4,8),true,(63331/500000)⟩,
   ⟨areaIndex (2,4,9),true,(68261/500000)⟩, ⟨areaIndex (1,2,4),true,(6563/50000)⟩, ⟨areaIndex (0,2,7),true,(62827/500000)⟩,
   ⟨areaIndex (0,2,3),false,(404113/500000)⟩, ⟨areaIndex (1,2,5),true,(57767/500000)⟩, ⟨areaIndex (3,4,5),true,(312527/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(308979/1000000)⟩, ⟨areaIndex (2,4,5),true,(140553/200000)⟩, ⟨areaIndex (2,4,8),false,(113019/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[255, 0, 3, 254, 263, 253, 18],⟨areaIndex (5,8,9),true,(25579/200000)⟩⟩, .regular ⟨.polynomial 30,[6, 282, 266],⟨areaIndex (0,2,3),true,(155827/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 256, 255],⟨areaIndex (3,4,5),true,(156331/500000)⟩⟩, .regular ⟨.polynomial 31,[256, 24, 2],⟨areaIndex (4,5,9),true,(383073/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(616927/1000000)⟩⟩, .support 37 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [14, 20] ⟨areaIndex (4,8,9),true,(10163/62500)⟩,
   .regular ⟨.polynomial 11,[3],⟨areaIndex (2,3,5),false,(343669/500000)⟩⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (2,4,5),false,(215691/250000)⟩⟩,
   .regular ⟨.polynomial 12,[18],⟨areaIndex (2,3,4),false,(59447/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[15, 274, 290, 14, 287, 18, 11],⟨areaIndex (4,7,8),true,(24617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 275, 291, 15, 286, 10, 264],⟨areaIndex (5,7,8),true,(51463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[3, 264, 11, 20, 12, 8],⟨areaIndex (3,4,8),true,(25353/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25353/200000)⟩, ⟨areaIndex (5,7,8),true,(51463/500000)⟩, ⟨areaIndex (4,7,8),true,(24617/200000)⟩,
   ⟨areaIndex (2,3,4),false,(59447/200000)⟩, ⟨areaIndex (2,4,5),false,(215691/250000)⟩, ⟨areaIndex (2,3,5),false,(343669/500000)⟩,
   ⟨areaIndex (4,8,9),true,(10163/62500)⟩, ⟨areaIndex (2,5,9),false,(616927/1000000)⟩, ⟨areaIndex (4,5,9),true,(383073/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(156331/500000)⟩, ⟨areaIndex (0,2,3),true,(155827/500000)⟩, ⟨areaIndex (5,8,9),true,(25579/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[252, 265, 266, 0, 10, 295, 241],⟨areaIndex (0,2,8),true,(155917/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[253, 266, 267, 1, 4, 6],⟨areaIndex (2,3,8),false,(257529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[254, 267, 268, 2, 15, 6],⟨areaIndex (2,4,8),false,(564913/1000000)⟩⟩, .regular ⟨.polynomial 13,[274, 4],⟨areaIndex (2,4,5),true,(87847/125000)⟩⟩,
   .regular ⟨.polynomial 15,[277, 275, 6],⟨areaIndex (2,4,8),true,(61817/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 271, 270],⟨areaIndex (3,4,5),true,(62553/200000)⟩⟩,
   .regular ⟨.polynomial 18,[304, 2, 247, 22, 268],⟨areaIndex (1,2,5),true,(57839/500000)⟩⟩, .regular ⟨.polynomial 19,[269, 12, 248, 20, 3],⟨areaIndex (0,2,3),false,(807729/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[303, 279, 7, 281, 5],⟨areaIndex (0,2,7),true,(1964/15625)⟩⟩, .regular ⟨.polynomial 34,[2, 24, 291, 5, 16],⟨areaIndex (1,2,4),true,(6577/50000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 59, 285, 5, 8],⟨areaIndex (2,4,9),true,(136727/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 276, 6, 5, 15],⟨areaIndex (3,4,8),true,(126841/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(126841/1000000)⟩, ⟨areaIndex (2,4,9),true,(136727/1000000)⟩, ⟨areaIndex (1,2,4),true,(6577/50000)⟩,
   ⟨areaIndex (0,2,7),true,(1964/15625)⟩, ⟨areaIndex (0,2,3),false,(807729/1000000)⟩, ⟨areaIndex (1,2,5),true,(57839/500000)⟩,
   ⟨areaIndex (3,4,5),true,(62553/200000)⟩, ⟨areaIndex (2,4,8),true,(61817/200000)⟩, ⟨areaIndex (2,4,5),true,(87847/125000)⟩,
   ⟨areaIndex (2,4,8),false,(564913/1000000)⟩, ⟨areaIndex (2,3,8),false,(257529/500000)⟩, ⟨areaIndex (0,2,8),true,(155917/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[8, 279, 1, 6, 254],⟨areaIndex (2,3,4),true,(1717/12500)⟩⟩, .regular ⟨.polynomial 3,[291, 278, 9, 279, 265],⟨areaIndex (2,5,8),true,(179269/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[281, 0, 3, 280, 289, 279, 17],⟨areaIndex (5,8,9),true,(3999/31250)⟩⟩, .regular ⟨.polynomial 30,[6, 308, 292],⟨areaIndex (0,2,3),true,(19481/62500)⟩⟩,
   .regular ⟨.polynomial 7,[4, 282, 281],⟨areaIndex (3,4,5),true,(312841/1000000)⟩⟩, .regular ⟨.polynomial 31,[282, 23, 2],⟨areaIndex (4,5,9),true,(47947/125000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(77053/125000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,3,5),false,(687159/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (2,4,5),false,(10783/12500)⟩⟩, .regular ⟨.polynomial 12,[17],⟨areaIndex (2,3,4),false,(37153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[14, 299, 315, 13, 312, 17, 10],⟨areaIndex (4,7,8),true,(24629/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[15, 300, 316, 14, 311, 9, 289],⟨areaIndex (5,7,8),true,(25733/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25733/250000)⟩, ⟨areaIndex (4,7,8),true,(24629/200000)⟩, ⟨areaIndex (2,3,4),false,(37153/125000)⟩,
   ⟨areaIndex (2,4,5),false,(10783/12500)⟩, ⟨areaIndex (2,3,5),false,(687159/1000000)⟩, ⟨areaIndex (2,5,9),false,(77053/125000)⟩,
   ⟨areaIndex (4,5,9),true,(47947/125000)⟩, ⟨areaIndex (3,4,5),true,(312841/1000000)⟩, ⟨areaIndex (0,2,3),true,(19481/62500)⟩,
   ⟨areaIndex (5,8,9),true,(3999/31250)⟩, ⟨areaIndex (2,5,8),true,(179269/1000000)⟩, ⟨areaIndex (2,3,4),true,(1717/12500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[3, 289, 10, 19, 11, 7],⟨areaIndex (3,4,8),true,(126899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[22, 2, 296, 298, 266, 316, 313],⟨areaIndex (0,5,7),true,(82083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[278, 291, 292, 1, 10, 321, 267],⟨areaIndex (0,2,8),true,(1949/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[279, 292, 293, 2, 5, 7],⟨areaIndex (2,3,8),false,(102987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[280, 293, 294, 3, 15, 7],⟨areaIndex (2,4,8),false,(564809/1000000)⟩⟩, .regular ⟨.polynomial 13,[300, 5],⟨areaIndex (2,4,5),true,(351391/500000)⟩⟩,
   .regular ⟨.polynomial 15,[303, 301, 7],⟨areaIndex (2,4,8),true,(61829/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 297, 296],⟨areaIndex (3,4,5),true,(312899/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[330, 2, 273, 22, 294],⟨areaIndex (1,2,5),true,(115767/1000000)⟩⟩, .regular ⟨.polynomial 19,[295, 13, 274, 20, 3],⟨areaIndex (0,2,3),false,(807449/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[329, 305, 7, 307, 5],⟨areaIndex (0,2,7),true,(3143/25000)⟩⟩, .regular ⟨.polynomial 34,[2, 24, 317, 5, 16],⟨areaIndex (1,2,4),true,(65853/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(65853/500000)⟩, ⟨areaIndex (0,2,7),true,(3143/25000)⟩, ⟨areaIndex (0,2,3),false,(807449/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(115767/1000000)⟩, ⟨areaIndex (3,4,5),true,(312899/1000000)⟩, ⟨areaIndex (2,4,8),true,(61829/200000)⟩,
   ⟨areaIndex (2,4,5),true,(351391/500000)⟩, ⟨areaIndex (2,4,8),false,(564809/1000000)⟩, ⟨areaIndex (2,3,8),false,(102987/200000)⟩,
   ⟨areaIndex (0,2,8),true,(1949/6250)⟩, ⟨areaIndex (0,5,7),true,(82083/500000)⟩, ⟨areaIndex (3,4,8),true,(126899/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[23, 85, 311, 5, 8],⟨areaIndex (2,4,9),true,(136843/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 302, 6, 5, 16],⟨areaIndex (3,4,8),true,(63471/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 305, 1, 6, 280],⟨areaIndex (2,3,4),true,(13743/100000)⟩⟩, .regular ⟨.polynomial 3,[317, 304, 9, 305, 291],⟨areaIndex (2,5,8),true,(17927/100000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 14, 8, 5, 10, 333, 20],⟨areaIndex (0,4,7),true,(185193/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 305, 3, 98, 10, 133, 13],⟨areaIndex (4,7,9),true,(30709/250000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 335, 319],⟨areaIndex (0,2,3),true,(7793/25000)⟩⟩, .regular ⟨.polynomial 7,[5, 309, 308],⟨areaIndex (3,4,5),true,(156471/500000)⟩⟩,
   .regular ⟨.polynomial 12,[5],⟨areaIndex (2,4,5),false,(86257/100000)⟩⟩, .regular ⟨.polynomial 12,[15],⟨areaIndex (2,3,4),false,(148609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[12, 323, 339, 11, 337, 16, 2],⟨areaIndex (4,5,7),true,(166547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[13, 324, 340, 12, 337, 16, 9],⟨areaIndex (4,7,8),true,(123179/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(123179/1000000)⟩, ⟨areaIndex (4,5,7),true,(166547/500000)⟩, ⟨areaIndex (2,3,4),false,(148609/500000)⟩,
   ⟨areaIndex (2,4,5),false,(86257/100000)⟩, ⟨areaIndex (3,4,5),true,(156471/500000)⟩, ⟨areaIndex (0,2,3),true,(7793/25000)⟩,
   ⟨areaIndex (4,7,9),true,(30709/250000)⟩, ⟨areaIndex (0,4,7),true,(185193/1000000)⟩, ⟨areaIndex (2,5,8),true,(17927/100000)⟩,
   ⟨areaIndex (2,3,4),true,(13743/100000)⟩, ⟨areaIndex (3,4,8),true,(63471/500000)⟩, ⟨areaIndex (2,4,9),true,(136843/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[308, 6, 334, 7, 346, 12, 330],⟨areaIndex (1,2,7),true,(97089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[4, 314, 9, 18, 10, 5],⟨areaIndex (3,4,8),true,(5079/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[21, 2, 321, 323, 291, 341, 338],⟨areaIndex (0,5,7),true,(16419/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[303, 316, 317, 1, 8, 346, 292],⟨areaIndex (0,2,8),true,(77961/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(77961/250000)⟩, ⟨areaIndex (0,5,7),true,(16419/100000)⟩, ⟨areaIndex (3,4,8),true,(5079/40000)⟩,
   ⟨areaIndex (1,2,7),true,(97089/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(77961/250000)⟩, ⟨areaIndex (0,3,9),true,(60187/200000)⟩, ⟨areaIndex (0,5,7),true,(16419/100000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(97089/1000000)⟩, ⟨areaIndex (2,3,4),false,(148609/500000)⟩,
   ⟨areaIndex (2,4,5),true,(351391/500000)⟩, ⟨areaIndex (2,4,8),true,(61829/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(166547/500000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppmmStage0
