module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((541/3125),(788577/1000000)), ((119863/1000000),(543/800)), ((21133/200000),(580613/1000000)), ((10339/31250),(448587/500000)), ((71/100),(1)), ((119863/1000000),(10856/15625))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95799283/100000000)⟩, ⟨areaIndex (1,8,9),false,(80236803759/100000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(45169/100000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95799283/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (80236803759/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (45169/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (1,3,5,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation13 : Relation := .fan (0,3,9) 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .fan (2,4,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,8,9) 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .fan (3,5,7) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 3 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 2 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 28, 22],⟨areaIndex (3,5,7),false,(771993/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 25, 23],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 23, 13],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[28, 23, 27, 24, 0],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 18, 38, 0, 5],⟨areaIndex (1,5,7),true,(103311/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 14, 0, 18, 4],⟨areaIndex (1,5,8),true,(96049/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 15, 2, 17, 4],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 1, 20],⟨areaIndex (1,3,8),false,(400561/500000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 1, 19],⟨areaIndex (2,4,8),false,(17043/25000)⟩⟩, .support 9 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [28, 0] ⟨areaIndex (2,4,9),true,(23269/250000)⟩,
   .regular ⟨.polynomial 10,[53],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 11,[29],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(23269/250000)⟩,
   ⟨areaIndex (2,4,8),false,(17043/25000)⟩, ⟨areaIndex (1,3,8),false,(400561/500000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(96049/1000000)⟩, ⟨areaIndex (1,5,7),true,(103311/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (3,5,7),false,(771993/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[20, 41, 58, 60, 54, 36, 29],⟨areaIndex (4,7,8),true,(28161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[20, 38, 56, 61, 58, 40, 29],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[20, 26, 55, 56, 60, 32, 29],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 0, 48, 49, 52, 42, 35],⟨areaIndex (2,7,9),true,(3581/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[19, 25, 48, 49, 52, 33, 32],⟨areaIndex (3,4,7),true,(99091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[6, 31, 11, 45, 56, 21],⟨areaIndex (1,3,8),false,(762451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 32, 12, 46, 7],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 33, 13, 47, 50, 20],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 5, 41, 49, 50, 14],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[22, 34, 0, 46, 22],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 9, 43, 47, 48, 16],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩,
   ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (1,3,8),false,(762451/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(99091/1000000)⟩, ⟨areaIndex (2,7,9),true,(3581/31250)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (4,7,8),true,(28161/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 33, 10, 35, 49, 0],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.polynomial 13,[70, 64, 10],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[26, 50, 2],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 14,[51, 47, 13],⟨areaIndex (2,4,8),true,(74661/250000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 11, 36],⟨areaIndex (2,8,9),true,(18787/62500)⟩⟩, .regular ⟨.polynomial 16,[42, 13, 38],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[79, 59, 19, 68, 37],⟨areaIndex (1,2,5),true,(20553/200000)⟩⟩, .regular ⟨.polynomial 3,[56, 51, 55, 6, 10],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 2, 65, 61, 35],⟨areaIndex (2,3,7),true,(93481/1000000)⟩⟩, .regular ⟨.polynomial 19,[58, 48, 23, 51, 20],⟨areaIndex (4,5,9),true,(239209/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 43, 2, 45, 7],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩, .regular ⟨.polynomial 20,[81, 3, 17, 24, 80, 60, 23],⟨areaIndex (0,4,7),true,(116257/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(116257/1000000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (4,5,9),true,(239209/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93481/1000000)⟩, ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (1,2,5),true,(20553/200000)⟩,
   ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(18787/62500)⟩, ⟨areaIndex (2,4,8),true,(74661/250000)⟩,
   ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (0,3,9),true,(298621/1000000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[74, 45, 70, 56, 5, 20, 24],⟨areaIndex (1,7,8),true,(46879/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 57, 21],⟨areaIndex (2,3,8),true,(150887/500000)⟩⟩,
   .regular ⟨.polynomial 23,[38, 62, 6],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,5,9),false,(760791/1000000)⟩⟩,
   .support 9 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [11, 19] ⟨areaIndex (2,4,9),true,(25683/250000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[48, 8, 86, 88, 82, 13, 57],⟨areaIndex (4,7,8),true,(114719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[48, 66, 6, 89, 16, 68, 57],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[48, 54, 83, 84, 88, 25, 13],⟨areaIndex (3,7,8),true,(23739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 0, 7, 77, 80, 70, 15],⟨areaIndex (2,7,9),true,(118321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[33, 58, 10, 7, 83, 48],⟨areaIndex (1,3,8),false,(758561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[34, 59, 11, 8, 76, 46],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 5, 67, 71, 72, 12],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(111751/1000000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (1,3,8),false,(758561/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(118321/1000000)⟩, ⟨areaIndex (3,7,8),true,(23739/200000)⟩, ⟨areaIndex (3,7,9),true,(114691/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(114719/1000000)⟩, ⟨areaIndex (2,4,9),true,(25683/250000)⟩, ⟨areaIndex (2,5,9),false,(760791/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(677603/1000000)⟩, ⟨areaIndex (2,3,8),true,(150887/500000)⟩, ⟨areaIndex (1,7,8),true,(46879/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[9, 57, 6, 59, 73, 0],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩, .regular ⟨.polynomial 13,[94, 88, 6],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[50, 74, 2],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩, .regular ⟨.polynomial 14,[75, 71, 9],⟨areaIndex (2,4,8),true,(300719/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[72, 7, 60],⟨areaIndex (2,8,9),true,(304321/1000000)⟩⟩, .regular ⟨.polynomial 16,[66, 9, 62],⟨areaIndex (3,5,7),true,(60939/200000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 80, 90, 83, 14],⟨areaIndex (1,2,3),true,(97397/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 14, 91, 80, 15],⟨areaIndex (1,2,4),true,(12339/125000)⟩⟩,
   .regular ⟨.polynomial 3,[81, 76, 80, 7, 9],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 3, 90, 86, 60],⟨areaIndex (2,3,7),true,(95153/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[83, 73, 17, 76, 45],⟨areaIndex (4,5,9),true,(7567/31250)⟩⟩, .regular ⟨.polynomial 6,[84, 68, 2, 70, 8],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (4,5,9),true,(7567/31250)⟩, ⟨areaIndex (2,3,7),true,(95153/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55887/500000)⟩, ⟨areaIndex (1,2,4),true,(12339/125000)⟩, ⟨areaIndex (1,2,3),true,(97397/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(60939/200000)⟩, ⟨areaIndex (2,8,9),true,(304321/1000000)⟩, ⟨areaIndex (2,4,8),true,(300719/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(338413/500000)⟩, ⟨areaIndex (0,3,9),true,(300691/1000000)⟩, ⟨areaIndex (2,5,8),true,(27647/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[106, 3, 42, 49, 105, 85, 48],⟨areaIndex (0,4,7),true,(116363/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 70, 95, 81, 30, 17, 49],⟨areaIndex (1,7,8),true,(47297/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 82, 18],⟨areaIndex (2,3,8),true,(9589/31250)⟩⟩, .regular ⟨.polynomial 23,[63, 87, 6],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,5,9),false,(23683/31250)⟩⟩, .support 9 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [12, 18] ⟨areaIndex (2,4,9),true,(13147/125000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[73, 8, 111, 113, 107, 14, 82],⟨areaIndex (4,7,8),true,(57469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[73, 91, 6, 114, 17, 93, 82],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[73, 79, 108, 109, 113, 50, 14],⟨areaIndex (3,7,8),true,(119103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[23, 0, 7, 102, 105, 95, 16],⟨areaIndex (2,7,9),true,(29727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[58, 83, 10, 7, 15, 73],⟨areaIndex (1,3,8),false,(378893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[59, 84, 11, 8, 101, 71],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(334557/500000)⟩, ⟨areaIndex (1,3,8),false,(378893/500000)⟩, ⟨areaIndex (2,7,9),true,(29727/250000)⟩,
   ⟨areaIndex (3,7,8),true,(119103/1000000)⟩, ⟨areaIndex (3,7,9),true,(114909/1000000)⟩, ⟨areaIndex (4,7,8),true,(57469/500000)⟩,
   ⟨areaIndex (2,4,9),true,(13147/125000)⟩, ⟨areaIndex (2,5,9),false,(23683/31250)⟩, ⟨areaIndex (4,5,7),false,(676803/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9589/31250)⟩, ⟨areaIndex (1,7,8),true,(47297/500000)⟩, ⟨areaIndex (0,4,7),true,(116363/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 5, 92, 96, 97, 12],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[9, 82, 6, 84, 98, 0],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 83],⟨areaIndex (1,3,5),true,(173611/250000)⟩⟩, .regular ⟨.polynomial 13,[120, 114, 7],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[76, 100, 3],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩, .regular ⟨.polynomial 14,[101, 97, 10],⟨areaIndex (2,4,8),true,(150469/500000)⟩⟩,
   .regular ⟨.polynomial 15,[98, 8, 86],⟨areaIndex (2,8,9),true,(76227/250000)⟩⟩, .regular ⟨.polynomial 16,[92, 10, 88],⟨areaIndex (3,5,7),true,(305103/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[129, 105, 69, 24, 86],⟨areaIndex (1,2,5),true,(26113/250000)⟩⟩, .regular ⟨.polynomial 25,[0, 107, 117, 110, 16],⟨areaIndex (1,2,3),true,(97981/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 16, 118, 107, 17],⟨areaIndex (1,2,4),true,(99659/1000000)⟩⟩, .regular ⟨.polynomial 3,[108, 103, 107, 9, 11],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(111849/1000000)⟩, ⟨areaIndex (1,2,4),true,(99659/1000000)⟩, ⟨areaIndex (1,2,3),true,(97981/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26113/250000)⟩, ⟨areaIndex (3,5,7),true,(305103/1000000)⟩, ⟨areaIndex (2,8,9),true,(76227/250000)⟩,
   ⟨areaIndex (2,4,8),true,(150469/500000)⟩, ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (0,3,9),true,(300909/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(173611/250000)⟩, ⟨areaIndex (2,5,8),true,(27683/250000)⟩, ⟨areaIndex (2,5,7),true,(111847/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[2, 4, 117, 113, 87],⟨areaIndex (2,3,7),true,(95373/1000000)⟩⟩, .regular ⟨.polynomial 19,[110, 100, 19, 103, 72],⟨areaIndex (4,5,9),true,(121443/500000)⟩⟩,
   .regular ⟨.polynomial 6,[111, 95, 2, 97, 9],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩, .regular ⟨.polynomial 20,[133, 3, 69, 76, 132, 112, 75],⟨areaIndex (0,4,7),true,(116373/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 97, 13, 108, 7, 19, 76],⟨areaIndex (1,7,8),true,(11871/125000)⟩⟩, .regular ⟨.polynomial 22,[4, 109, 20],⟨areaIndex (2,3,8),true,(76869/250000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,5,9),false,(378557/500000)⟩⟩, .support 9 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [12, 19] ⟨areaIndex (2,4,9),true,(26369/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[99, 7, 137, 139, 133, 14, 108],⟨areaIndex (4,7,8),true,(114961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[99, 117, 5, 140, 17, 119, 108],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[99, 105, 134, 135, 139, 76, 14],⟨areaIndex (3,7,8),true,(7447/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[24, 0, 6, 128, 131, 121, 16],⟨areaIndex (2,7,9),true,(59503/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(59503/500000)⟩, ⟨areaIndex (3,7,8),true,(7447/62500)⟩, ⟨areaIndex (3,7,9),true,(28733/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114961/1000000)⟩, ⟨areaIndex (2,4,9),true,(26369/250000)⟩, ⟨areaIndex (2,5,9),false,(378557/500000)⟩,
   ⟨areaIndex (2,3,8),true,(76869/250000)⟩, ⟨areaIndex (1,7,8),true,(11871/125000)⟩, ⟨areaIndex (0,4,7),true,(116373/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13843/125000)⟩, ⟨areaIndex (4,5,9),true,(121443/500000)⟩, ⟨areaIndex (2,3,7),true,(95373/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[84, 109, 9, 6, 126, 96],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 4, 117, 121, 122, 10],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩,
   .regular ⟨.polynomial 13,[143, 137, 4],⟨areaIndex (0,3,9),true,(75233/250000)⟩⟩, .regular ⟨.polynomial 14,[123, 119, 6],⟨areaIndex (2,4,8),true,(300961/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[120, 4, 108],⟨areaIndex (2,8,9),true,(152503/500000)⟩⟩, .regular ⟨.polynomial 16,[114, 6, 110],⟨areaIndex (3,5,7),true,(4768/15625)⟩⟩,
   .regular ⟨.polynomial 28,[151, 127, 91, 19, 108],⟨areaIndex (1,2,5),true,(104751/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 129, 139, 132, 12],⟨areaIndex (1,2,3),true,(49057/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 12, 140, 129, 13],⟨areaIndex (1,2,4),true,(312/3125)⟩⟩, .regular ⟨.polynomial 18,[1, 3, 138, 134, 108],⟨areaIndex (2,3,7),true,(95419/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[131, 121, 14, 124, 93],⟨areaIndex (4,5,9),true,(121489/500000)⟩⟩, .regular ⟨.polynomial 20,[153, 9, 89, 96, 152, 132, 95],⟨areaIndex (0,4,7),true,(58187/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(58187/500000)⟩, ⟨areaIndex (4,5,9),true,(121489/500000)⟩, ⟨areaIndex (2,3,7),true,(95419/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(312/3125)⟩, ⟨areaIndex (1,2,3),true,(49057/500000)⟩, ⟨areaIndex (1,2,5),true,(104751/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4768/15625)⟩, ⟨areaIndex (2,8,9),true,(152503/500000)⟩, ⟨areaIndex (2,4,8),true,(300961/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(75233/250000)⟩, ⟨areaIndex (2,5,7),true,(6991/62500)⟩, ⟨areaIndex (2,4,8),false,(133817/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (2,5,9),false,(378511/500000)⟩⟩, .support 9 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [8, 12] ⟨areaIndex (2,4,9),true,(105519/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[117, 4, 155, 157, 151, 10, 126],⟨areaIndex (4,7,8),true,(28741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[117, 135, 3, 158, 12, 137, 126],⟨areaIndex (3,7,9),true,(22987/200000)⟩⟩,
   .regular ⟨.polynomial 13,[157, 151, 0],⟨areaIndex (0,3,9),true,(60187/200000)⟩⟩, .regular ⟨.polynomial 28,[162, 138, 102, 8, 119],⟨areaIndex (1,2,5),true,(104809/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 4, 150, 139, 5],⟨areaIndex (1,2,4),true,(49933/500000)⟩⟩, .regular ⟨.polynomial 29,[163, 124, 158, 135, 104, 4, 115],⟨areaIndex (0,7,8),true,(56733/500000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 155, 124],⟨areaIndex (0,8,9),true,(149733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[121, 127, 156, 9, 166, 2, 153],⟨areaIndex (1,2,7),true,(3749/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3749/40000)⟩, ⟨areaIndex (0,8,9),true,(149733/500000)⟩, ⟨areaIndex (0,7,8),true,(56733/500000)⟩,
   ⟨areaIndex (1,2,4),true,(49933/500000)⟩, ⟨areaIndex (1,2,5),true,(104809/1000000)⟩, ⟨areaIndex (0,3,9),true,(60187/200000)⟩,
   ⟨areaIndex (3,7,9),true,(22987/200000)⟩, ⟨areaIndex (4,7,8),true,(28741/250000)⟩, ⟨areaIndex (2,4,9),true,(105519/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(378511/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(60187/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(149733/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3749/40000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmStage0
