module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((541/3125),(788577/1000000)), ((188467/1000000),(543/800)), ((21133/200000),(580613/1000000)), ((419329/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95799283/100000000)⟩, ⟨areaIndex (1,8,9),false,(40118268801/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(170566600263/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(30015327593/40000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (40118268801/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (170566600263/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30015327593/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 8 1 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,8,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (1,2,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (4,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 3 2 5 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 8 1 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,5,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (1,3,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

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
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 25],⟨areaIndex (3,5,7),false,(771993/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 17],⟨areaIndex (2,3,8),false,(771993/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 29, 27],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 27, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 39, 41, 40, 10],⟨areaIndex (1,5,7),true,(12059/100000)⟩⟩, .regular ⟨.polynomial 5,[33, 28, 32, 29, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 18, 1, 22, 5],⟨areaIndex (1,5,8),true,(98131/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 19, 1, 21, 4],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 54, 29, 60, 46, 55, 12],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 9,[47, 32, 26, 50, 46, 1, 7],⟨areaIndex (1,5,7),true,(130087/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 25, 60, 45, 64, 30, 15],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 57, 27],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (1,5,7),true,(130087/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(98131/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,5,7),true,(12059/100000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(771993/1000000)⟩, ⟨areaIndex (3,5,7),false,(771993/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 5, 28],⟨areaIndex (1,3,8),false,(2497/3125)⟩⟩, .regular ⟨.polynomial 13,[41],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 14,[62],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[48],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[28, 49, 67, 69, 65, 44, 37],⟨areaIndex (4,7,8),true,(28161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[27, 33, 65, 66, 72, 54, 9],⟨areaIndex (1,7,8),true,(19489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[28, 34, 66, 67, 69, 40, 37],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[28, 34, 66, 10, 77, 63, 61],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 1, 2, 59, 62, 51, 44],⟨areaIndex (2,7,9),true,(14331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[26, 36, 57, 58, 75, 70, 67],⟨areaIndex (0,7,8),true,(56641/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(56641/500000)⟩, ⟨areaIndex (2,7,9),true,(14331/125000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (1,7,8),true,(19489/200000)⟩, ⟨areaIndex (4,7,8),true,(28161/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,8),false,(2497/3125)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[26, 35, 58, 4, 63, 43, 42],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 41, 17, 55, 81, 80, 79],⟨areaIndex (0,1,8),true,(114913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[10, 42, 18, 56, 69, 31],⟨areaIndex (1,3,8),false,(762451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 43, 19, 57, 11],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 44, 20, 58, 61, 28],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 8, 52, 60, 85, 84, 3],⟨areaIndex (0,1,7),true,(120343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 9, 53, 61, 62, 22],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[31, 46, 0, 58, 15, 52],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[32, 47, 1, 59, 32],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[33, 47, 25, 59, 15, 16],⟨areaIndex (3,4,8),false,(26891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 15, 57, 61, 62, 26],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 16, 58, 62, 17, 1],⟨areaIndex (3,4,7),false,(32327/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(32327/125000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (3,4,8),false,(26891/100000)⟩,
   ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩,
   ⟨areaIndex (0,1,7),true,(120343/1000000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(762451/1000000)⟩, ⟨areaIndex (0,1,8),true,(114913/1000000)⟩, ⟨areaIndex (3,4,7),true,(57279/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 48, 15, 52, 91, 90, 6],⟨areaIndex (0,1,8),true,(60839/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 49, 18, 51, 65, 2],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 50, 19, 52, 21, 2],⟨areaIndex (3,4,8),false,(2579/10000)⟩⟩, .regular ⟨.polynomial 17,[19, 51],⟨areaIndex (1,3,5),true,(139459/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 89, 77],⟨areaIndex (0,1,3),true,(306343/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 86, 52],⟨areaIndex (0,8,9),true,(149641/500000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 77, 69],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 21,[80, 78, 18],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 71, 9],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 22,[72, 68, 26],⟨areaIndex (2,4,8),true,(74661/250000)⟩⟩,
   .regular ⟨.polynomial 23,[69, 23, 57],⟨areaIndex (2,8,9),true,(37581/125000)⟩⟩, .regular ⟨.polynomial 24,[63, 26, 59],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(37581/125000)⟩, ⟨areaIndex (2,4,8),true,(74661/250000)⟩,
   ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (1,3,4),true,(150279/500000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(149641/500000)⟩, ⟨areaIndex (0,1,3),true,(306343/1000000)⟩, ⟨areaIndex (1,3,5),true,(139459/200000)⟩,
   ⟨areaIndex (3,4,8),false,(2579/10000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (0,1,8),true,(60839/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[62, 29, 60],⟨areaIndex (4,5,7),true,(74661/250000)⟩⟩, .regular ⟨.polynomial 26,[105, 77, 34, 6, 58],⟨areaIndex (1,2,5),true,(167729/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 79, 90, 83, 36],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩, .regular ⟨.polynomial 5,[79, 74, 78, 13, 22],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 4, 89, 84, 57],⟨areaIndex (2,3,7),true,(103753/1000000)⟩⟩, .regular ⟨.polynomial 7,[81, 65, 1, 67, 8],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[91, 5, 89, 6, 18],⟨areaIndex (1,5,7),true,(215741/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 101, 76, 18, 15, 102, 59],⟨areaIndex (0,3,8),true,(59051/500000)⟩⟩,
   .regular ⟨.polynomial 30,[68, 5, 79, 16, 2, 93, 29],⟨areaIndex (2,5,7),true,(56991/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 8, 45, 92, 111, 32, 62],⟨areaIndex (0,4,7),true,(131187/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 70, 93, 74, 95, 72, 22],⟨areaIndex (1,5,8),true,(174969/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 105, 75],⟨areaIndex (0,3,5),true,(152051/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(152051/500000)⟩, ⟨areaIndex (1,5,8),true,(174969/1000000)⟩, ⟨areaIndex (0,4,7),true,(131187/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(56991/500000)⟩, ⟨areaIndex (0,3,8),true,(59051/500000)⟩, ⟨areaIndex (1,5,7),true,(215741/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (2,3,7),true,(103753/1000000)⟩, ⟨areaIndex (2,5,7),true,(55487/500000)⟩,
   ⟨areaIndex (1,2,3),true,(63379/500000)⟩, ⟨areaIndex (1,2,5),true,(167729/1000000)⟩, ⟨areaIndex (4,5,7),true,(74661/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[65, 97, 5],⟨areaIndex (3,5,7),false,(68143/100000)⟩⟩, .regular ⟨.polynomial 12,[66, 2, 77],⟨areaIndex (1,3,8),false,(361101/500000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 8, 78],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 86, 42],⟨areaIndex (2,3,8),true,(156023/500000)⟩⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 35] ⟨areaIndex (2,4,9),true,(102751/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[75, 12, 114, 116, 112, 19, 84],⟨areaIndex (4,7,8),true,(114719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[74, 80, 112, 113, 36, 101, 11],⟨areaIndex (1,7,8),true,(27747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[75, 81, 113, 114, 116, 42, 19],⟨areaIndex (3,7,8),true,(120549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[75, 81, 113, 10, 124, 25, 108],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[74, 21, 14, 106, 73, 52],⟨areaIndex (4,5,7),false,(673369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 2, 3, 107, 110, 99, 23],⟨areaIndex (2,7,9),true,(119739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[74, 84, 105, 106, 34, 118, 29],⟨areaIndex (0,7,8),true,(118621/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(118621/1000000)⟩, ⟨areaIndex (2,7,9),true,(119739/1000000)⟩, ⟨areaIndex (4,5,7),false,(673369/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(120549/1000000)⟩, ⟨areaIndex (1,7,8),true,(27747/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114719/1000000)⟩, ⟨areaIndex (2,4,9),true,(102751/1000000)⟩, ⟨areaIndex (2,3,8),true,(156023/500000)⟩,
   ⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,3,8),false,(361101/500000)⟩, ⟨areaIndex (3,5,7),false,(68143/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[74, 83, 106, 5, 28, 91, 90],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[57, 89, 19, 9, 106, 73],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 6, 97, 21, 130, 33, 37],⟨areaIndex (0,1,7),true,(31357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 7, 98, 22, 25, 35, 16],⟨areaIndex (1,5,7),true,(47759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 10, 99, 103, 58, 37],⟨areaIndex (3,4,7),false,(32101/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[16, 89, 9, 93, 36, 131, 2],⟨areaIndex (0,1,8),true,(63271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 90, 12, 92, 61, 1],⟨areaIndex (3,4,8),false,(16059/62500)⟩⟩, .regular ⟨.polynomial 17,[12, 91],⟨areaIndex (1,3,5),true,(355419/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 129, 117],⟨areaIndex (0,1,3),true,(77857/250000)⟩⟩, .regular ⟨.polynomial 19,[9, 126, 92],⟨areaIndex (0,8,9),true,(304621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 117, 109],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 21,[120, 118, 10],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(303057/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(304621/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(77857/250000)⟩, ⟨areaIndex (1,3,5),true,(355419/500000)⟩, ⟨areaIndex (3,4,8),false,(16059/62500)⟩,
   ⟨areaIndex (0,1,8),true,(63271/500000)⟩, ⟨areaIndex (3,4,7),false,(32101/125000)⟩, ⟨areaIndex (1,5,7),true,(47759/200000)⟩,
   ⟨areaIndex (0,1,7),true,(31357/250000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (3,4,7),true,(117057/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[89, 121, 8],⟨areaIndex (3,5,7),false,(82297/125000)⟩⟩, .regular ⟨.polynomial 22,[112, 108, 19],⟨areaIndex (2,4,8),true,(300719/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[109, 15, 97],⟨areaIndex (2,8,9),true,(305739/1000000)⟩⟩, .regular ⟨.polynomial 24,[103, 19, 99],⟨areaIndex (3,5,7),true,(306549/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[102, 22, 100],⟨areaIndex (4,5,7),true,(300719/1000000)⟩⟩, .regular ⟨.polynomial 26,[145, 117, 74, 6, 98],⟨areaIndex (1,2,5),true,(84193/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 119, 130, 123, 76],⟨areaIndex (1,2,3),true,(127389/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 3, 128, 123, 96],⟨areaIndex (2,3,7),true,(104621/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[124, 104, 35, 108, 7],⟨areaIndex (2,5,8),true,(28533/250000)⟩⟩, .regular ⟨.polynomial 8,[9, 139, 114, 15, 13, 140, 97],⟨areaIndex (0,3,8),true,(120307/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[106, 3, 117, 14, 1, 131, 32],⟨areaIndex (2,5,7),true,(122637/1000000)⟩⟩, .regular ⟨.polynomial 38,[113, 26, 30, 132, 124, 130, 77],⟨areaIndex (1,7,9),true,(94361/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(94361/1000000)⟩, ⟨areaIndex (2,5,7),true,(122637/1000000)⟩, ⟨areaIndex (0,3,8),true,(120307/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(28533/250000)⟩, ⟨areaIndex (2,3,7),true,(104621/1000000)⟩, ⟨areaIndex (1,2,3),true,(127389/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84193/500000)⟩, ⟨areaIndex (4,5,7),true,(300719/1000000)⟩, ⟨areaIndex (3,5,7),true,(306549/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(305739/1000000)⟩, ⟨areaIndex (2,4,8),true,(300719/1000000)⟩, ⟨areaIndex (3,5,7),false,(82297/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[15, 7, 36, 131, 150, 23, 101],⟨areaIndex (0,4,7),true,(67069/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 109, 132, 113, 134, 111, 20],⟨areaIndex (1,5,8),true,(88553/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 144, 114],⟨areaIndex (0,3,5),true,(306307/1000000)⟩⟩, .regular ⟨.polynomial 12,[104, 1, 115],⟨areaIndex (1,3,8),false,(144013/200000)⟩⟩,
   .regular ⟨.polynomial 33,[84, 7, 116],⟨areaIndex (2,3,8),false,(174967/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 124, 33],⟨areaIndex (2,3,8),true,(31817/100000)⟩⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 28] ⟨areaIndex (2,4,9),true,(52833/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[113, 11, 152, 154, 150, 17, 122],⟨areaIndex (4,7,8),true,(57469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[112, 118, 150, 151, 29, 139, 28],⟨areaIndex (1,7,8),true,(114361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[113, 119, 151, 152, 154, 32, 17],⟨areaIndex (3,7,8),true,(121479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[113, 119, 151, 9, 162, 23, 146],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 144, 147, 136, 20],⟨areaIndex (2,7,9),true,(30119/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30119/250000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(121479/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(114361/1000000)⟩, ⟨areaIndex (4,7,8),true,(57469/500000)⟩, ⟨areaIndex (2,4,9),true,(52833/500000)⟩,
   ⟨areaIndex (2,3,8),true,(31817/100000)⟩, ⟨areaIndex (2,3,8),false,(174967/250000)⟩, ⟨areaIndex (1,3,8),false,(144013/200000)⟩,
   ⟨areaIndex (0,3,5),true,(306307/1000000)⟩, ⟨areaIndex (1,5,8),true,(88553/500000)⟩, ⟨areaIndex (0,4,7),true,(67069/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[111, 121, 12, 143, 30, 155, 26],⟨areaIndex (0,7,8),true,(59867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[111, 120, 13, 4, 25, 128, 127],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[94, 126, 17, 8, 143, 110],⟨areaIndex (2,4,8),false,(13307/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 134, 19, 167, 30, 33],⟨areaIndex (0,1,7),true,(127039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 135, 20, 22, 32, 14],⟨areaIndex (1,5,7),true,(241771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 9, 136, 140, 95, 34],⟨areaIndex (3,4,7),false,(64093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[29, 126, 8, 130, 33, 168, 2],⟨areaIndex (0,1,8),true,(64331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[30, 127, 9, 131, 98, 1],⟨areaIndex (3,4,8),false,(127883/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 128],⟨areaIndex (1,3,5),true,(714211/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 166, 154],⟨areaIndex (0,1,3),true,(313039/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 163, 129],⟨areaIndex (0,8,9),true,(152867/500000)⟩⟩, .regular ⟨.polynomial 20,[12, 154, 146],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(152867/500000)⟩, ⟨areaIndex (0,1,3),true,(313039/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(714211/1000000)⟩, ⟨areaIndex (3,4,8),false,(127883/500000)⟩, ⟨areaIndex (0,1,8),true,(64331/500000)⟩,
   ⟨areaIndex (3,4,7),false,(64093/250000)⟩, ⟨areaIndex (1,5,7),true,(241771/1000000)⟩, ⟨areaIndex (0,1,7),true,(127039/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(13307/20000)⟩, ⟨areaIndex (3,4,7),true,(117347/1000000)⟩, ⟨areaIndex (0,7,8),true,(59867/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[157, 155, 10],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩, .regular ⟨.polynomial 36,[126, 158, 8],⟨areaIndex (3,5,7),false,(3277/5000)⟩⟩,
   .regular ⟨.polynomial 22,[149, 145, 18],⟨areaIndex (2,4,8),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 23,[146, 15, 134],⟨areaIndex (2,8,9),true,(76619/250000)⟩⟩,
   .regular ⟨.polynomial 24,[140, 18, 136],⟨areaIndex (3,5,7),true,(307479/1000000)⟩⟩, .regular ⟨.polynomial 25,[139, 21, 137],⟨areaIndex (4,5,7),true,(150469/500000)⟩⟩,
   .regular ⟨.polynomial 26,[182, 154, 111, 6, 135],⟨areaIndex (1,2,5),true,(33691/200000)⟩⟩, .regular ⟨.polynomial 27,[7, 156, 167, 160, 113],⟨areaIndex (1,2,3),true,(3983/31250)⟩⟩,
   .regular ⟨.polynomial 28,[0, 3, 165, 160, 133],⟨areaIndex (2,3,7),true,(104761/1000000)⟩⟩, .regular ⟨.polynomial 37,[161, 141, 34, 145, 7],⟨areaIndex (2,5,8),true,(115879/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 176, 151, 15, 13, 177, 134],⟨areaIndex (0,3,8),true,(120917/1000000)⟩⟩, .regular ⟨.polynomial 30,[143, 3, 154, 14, 1, 168, 31],⟨areaIndex (2,5,7),true,(123671/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(123671/1000000)⟩, ⟨areaIndex (0,3,8),true,(120917/1000000)⟩, ⟨areaIndex (2,5,8),true,(115879/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(104761/1000000)⟩, ⟨areaIndex (1,2,3),true,(3983/31250)⟩, ⟨areaIndex (1,2,5),true,(33691/200000)⟩,
   ⟨areaIndex (4,5,7),true,(150469/500000)⟩, ⟨areaIndex (3,5,7),true,(307479/1000000)⟩, ⟨areaIndex (2,8,9),true,(76619/250000)⟩,
   ⟨areaIndex (2,4,8),true,(150469/500000)⟩, ⟨areaIndex (3,5,7),false,(3277/5000)⟩, ⟨areaIndex (1,3,4),true,(303347/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[150, 25, 29, 169, 161, 167, 114],⟨areaIndex (1,7,9),true,(47657/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 7, 34, 168, 187, 23, 138],⟨areaIndex (0,4,7),true,(134931/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 146, 169, 150, 171, 148, 20],⟨areaIndex (1,5,8),true,(22189/125000)⟩⟩, .regular ⟨.polynomial 11,[4, 181, 151],⟨areaIndex (0,3,5),true,(306917/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[141, 1, 152],⟨areaIndex (1,3,8),false,(719659/1000000)⟩⟩, .regular ⟨.polynomial 33,[121, 7, 153],⟨areaIndex (2,3,8),false,(698121/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 161, 32],⟨areaIndex (2,3,8),true,(7981/25000)⟩⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 28] ⟨areaIndex (2,4,9),true,(53573/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[150, 11, 189, 191, 187, 17, 159],⟨areaIndex (4,7,8),true,(114961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[149, 155, 187, 188, 29, 176, 28],⟨areaIndex (1,7,8),true,(114911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[150, 156, 188, 189, 191, 32, 17],⟨areaIndex (3,7,8),true,(973/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[150, 156, 188, 9, 199, 23, 183],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(973/8000)⟩, ⟨areaIndex (1,7,8),true,(114911/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(114961/1000000)⟩, ⟨areaIndex (2,4,9),true,(53573/500000)⟩, ⟨areaIndex (2,3,8),true,(7981/25000)⟩,
   ⟨areaIndex (2,3,8),false,(698121/1000000)⟩, ⟨areaIndex (1,3,8),false,(719659/1000000)⟩, ⟨areaIndex (0,3,5),true,(306917/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(22189/125000)⟩, ⟨areaIndex (0,4,7),true,(134931/1000000)⟩, ⟨areaIndex (1,7,9),true,(47657/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 181, 184, 173, 20],⟨areaIndex (2,7,9),true,(120587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[148, 158, 12, 180, 30, 192, 26],⟨areaIndex (0,7,8),true,(120087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[148, 157, 13, 4, 25, 165, 164],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[131, 163, 17, 8, 180, 147],⟨areaIndex (2,4,8),false,(10366/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 171, 19, 204, 30, 33],⟨areaIndex (0,1,7),true,(127663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 172, 20, 22, 32, 14],⟨areaIndex (1,5,7),true,(60629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 9, 173, 177, 132, 34],⟨areaIndex (3,4,7),false,(256063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[29, 163, 8, 167, 33, 205, 2],⟨areaIndex (0,1,8),true,(129141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[30, 164, 9, 168, 135, 1],⟨areaIndex (3,4,8),false,(127747/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 165],⟨areaIndex (1,3,5),true,(714761/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 203, 191],⟨areaIndex (0,1,3),true,(313663/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 200, 166],⟨areaIndex (0,8,9),true,(306087/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(306087/1000000)⟩, ⟨areaIndex (0,1,3),true,(313663/1000000)⟩, ⟨areaIndex (1,3,5),true,(714761/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(127747/500000)⟩, ⟨areaIndex (0,1,8),true,(129141/1000000)⟩, ⟨areaIndex (3,4,7),false,(256063/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(60629/250000)⟩, ⟨areaIndex (0,1,7),true,(127663/1000000)⟩, ⟨areaIndex (2,4,8),false,(10366/15625)⟩,
   ⟨areaIndex (3,4,7),true,(5869/50000)⟩, ⟨areaIndex (0,7,8),true,(120087/1000000)⟩, ⟨areaIndex (2,7,9),true,(120587/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[12, 191, 183],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 21,[194, 192, 10],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩,
   .regular ⟨.polynomial 36,[163, 195, 8],⟨areaIndex (3,5,7),false,(130931/200000)⟩⟩, .regular ⟨.polynomial 22,[186, 182, 18],⟨areaIndex (2,4,8),true,(300961/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[183, 15, 171],⟨areaIndex (2,8,9),true,(306587/1000000)⟩⟩, .regular ⟨.polynomial 24,[177, 18, 173],⟨areaIndex (3,5,7),true,(2461/8000)⟩⟩,
   .regular ⟨.polynomial 25,[176, 21, 174],⟨areaIndex (4,5,7),true,(300961/1000000)⟩⟩, .regular ⟨.polynomial 26,[219, 191, 148, 6, 172],⟨areaIndex (1,2,5),true,(168463/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 193, 204, 197, 150],⟨areaIndex (1,2,3),true,(127463/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 3, 202, 197, 170],⟨areaIndex (2,3,7),true,(52391/500000)⟩⟩,
   .regular ⟨.polynomial 37,[198, 178, 34, 182, 7],⟨areaIndex (2,5,8),true,(116157/1000000)⟩⟩, .regular ⟨.polynomial 30,[179, 2, 190, 13, 0, 204, 30],⟨areaIndex (2,5,7),true,(123849/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(123849/1000000)⟩, ⟨areaIndex (2,5,8),true,(116157/1000000)⟩, ⟨areaIndex (2,3,7),true,(52391/500000)⟩,
   ⟨areaIndex (1,2,3),true,(127463/1000000)⟩, ⟨areaIndex (1,2,5),true,(168463/1000000)⟩, ⟨areaIndex (4,5,7),true,(300961/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2461/8000)⟩, ⟨areaIndex (2,8,9),true,(306587/1000000)⟩, ⟨areaIndex (2,4,8),true,(300961/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(130931/200000)⟩, ⟨areaIndex (1,3,4),true,(15169/50000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[186, 24, 28, 205, 197, 203, 150],⟨areaIndex (1,7,9),true,(95771/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 6, 33, 204, 223, 22, 174],⟨areaIndex (0,4,7),true,(33797/250000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 182, 205, 186, 207, 184, 19],⟨areaIndex (1,5,8),true,(88869/500000)⟩⟩, .regular ⟨.polynomial 12,[176, 0, 187],⟨areaIndex (1,3,8),false,(719433/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[156, 5, 188],⟨areaIndex (2,3,8),false,(697843/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 196, 30],⟨areaIndex (2,3,8),true,(319407/1000000)⟩⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 26] ⟨areaIndex (2,4,9),true,(53881/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[185, 9, 224, 226, 222, 15, 194],⟨areaIndex (4,7,8),true,(28741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[184, 190, 222, 223, 27, 211, 26],⟨areaIndex (1,7,8),true,(4603/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 191, 223, 224, 226, 30, 15],⟨areaIndex (3,7,8),true,(121647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[185, 191, 223, 8, 234, 21, 218],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 216, 219, 208, 18],⟨areaIndex (2,7,9),true,(12061/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(12061/100000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,8),true,(121647/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4603/40000)⟩, ⟨areaIndex (4,7,8),true,(28741/250000)⟩, ⟨areaIndex (2,4,9),true,(53881/500000)⟩,
   ⟨areaIndex (2,3,8),true,(319407/1000000)⟩, ⟨areaIndex (2,3,8),false,(697843/1000000)⟩, ⟨areaIndex (1,3,8),false,(719433/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(88869/500000)⟩, ⟨areaIndex (0,4,7),true,(33797/250000)⟩, ⟨areaIndex (1,7,9),true,(95771/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[183, 193, 11, 215, 28, 227, 24],⟨areaIndex (0,7,8),true,(120177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[183, 192, 12, 4, 23, 200, 199],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[166, 198, 15, 8, 215, 182],⟨areaIndex (2,4,8),false,(663117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 206, 17, 239, 28, 31],⟨areaIndex (0,1,7),true,(127833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 207, 18, 20, 30, 13],⟨areaIndex (1,5,7),true,(242659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 9, 208, 212, 167, 32],⟨areaIndex (3,4,7),false,(128001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[27, 198, 8, 202, 31, 240, 2],⟨areaIndex (0,1,8),true,(25859/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[28, 199, 9, 203, 170, 1],⟨areaIndex (3,4,8),false,(63857/250000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 200],⟨areaIndex (1,3,5),true,(28597/40000)⟩⟩, .regular ⟨.polynomial 18,[5, 238, 226],⟨areaIndex (0,1,3),true,(313833/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 235, 201],⟨areaIndex (0,8,9),true,(306177/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 226, 218],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(306177/1000000)⟩, ⟨areaIndex (0,1,3),true,(313833/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(28597/40000)⟩, ⟨areaIndex (3,4,8),false,(63857/250000)⟩, ⟨areaIndex (0,1,8),true,(25859/200000)⟩,
   ⟨areaIndex (3,4,7),false,(128001/500000)⟩, ⟨areaIndex (1,5,7),true,(242659/1000000)⟩, ⟨areaIndex (0,1,7),true,(127833/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(663117/1000000)⟩, ⟨areaIndex (3,4,7),true,(14673/125000)⟩, ⟨areaIndex (0,7,8),true,(120177/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[229, 227, 10],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩, .regular ⟨.polynomial 36,[198, 230, 8],⟨areaIndex (3,5,7),false,(40907/62500)⟩⟩,
   .regular ⟨.polynomial 23,[217, 14, 205],⟨areaIndex (2,8,9),true,(30661/100000)⟩⟩, .regular ⟨.polynomial 24,[211, 17, 207],⟨areaIndex (3,5,7),true,(307647/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[252, 224, 181, 4, 205],⟨areaIndex (1,2,5),true,(10529/62500)⟩⟩, .regular ⟨.polynomial 27,[5, 226, 237, 230, 183],⟨areaIndex (1,2,3),true,(15933/125000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 2, 235, 230, 203],⟨areaIndex (2,3,7),true,(20957/200000)⟩⟩, .regular ⟨.polynomial 37,[231, 211, 31, 215, 5],⟨areaIndex (2,5,8),true,(7263/62500)⟩⟩,
   .regular ⟨.polynomial 30,[212, 2, 223, 11, 0, 237, 28],⟨areaIndex (2,5,7),true,(30979/250000)⟩⟩, .regular ⟨.polynomial 38,[219, 22, 26, 238, 230, 236, 183],⟨areaIndex (1,7,9),true,(95959/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 214, 237, 218, 239, 216, 16],⟨areaIndex (1,5,8),true,(88891/500000)⟩⟩, .regular ⟨.polynomial 12,[208, 0, 219],⟨areaIndex (1,3,8),false,(719389/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(719389/1000000)⟩, ⟨areaIndex (1,5,8),true,(88891/500000)⟩, ⟨areaIndex (1,7,9),true,(95959/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(30979/250000)⟩, ⟨areaIndex (2,5,8),true,(7263/62500)⟩, ⟨areaIndex (2,3,7),true,(20957/200000)⟩,
   ⟨areaIndex (1,2,3),true,(15933/125000)⟩, ⟨areaIndex (1,2,5),true,(10529/62500)⟩, ⟨areaIndex (3,5,7),true,(307647/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(30661/100000)⟩, ⟨areaIndex (3,5,7),false,(40907/62500)⟩, ⟨areaIndex (1,3,4),true,(37923/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[188, 4, 220],⟨areaIndex (2,3,8),false,(10903/15625)⟩⟩, .regular ⟨.polynomial 34,[6, 228, 27],⟨areaIndex (2,3,8),true,(39929/125000)⟩⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [11, 23] ⟨areaIndex (2,4,9),true,(53931/500000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[215, 221, 253, 254, 23, 242, 22],⟨areaIndex (1,7,8),true,(115113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[216, 222, 254, 255, 257, 26, 12],⟨areaIndex (3,7,8),true,(2433/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 0, 1, 246, 249, 238, 14],⟨areaIndex (2,7,9),true,(60307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[213, 223, 8, 245, 23, 257, 19],⟨areaIndex (0,7,8),true,(30051/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[213, 222, 9, 3, 18, 230, 229],⟨areaIndex (3,4,7),true,(23477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[196, 228, 12, 6, 245, 212],⟨areaIndex (2,4,8),false,(663061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 4, 236, 14, 269, 23, 26],⟨areaIndex (0,1,7),true,(63941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 5, 237, 15, 17, 25, 11],⟨areaIndex (1,5,7),true,(121347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 39, 238, 242, 197, 27],⟨areaIndex (3,4,7),false,(63997/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(63997/250000)⟩, ⟨areaIndex (1,5,7),true,(121347/500000)⟩, ⟨areaIndex (0,1,7),true,(63941/500000)⟩,
   ⟨areaIndex (2,4,8),false,(663061/1000000)⟩, ⟨areaIndex (3,4,7),true,(23477/200000)⟩, ⟨areaIndex (0,7,8),true,(30051/250000)⟩,
   ⟨areaIndex (2,7,9),true,(60307/500000)⟩, ⟨areaIndex (3,7,8),true,(2433/20000)⟩, ⟨areaIndex (1,7,8),true,(115113/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(53931/500000)⟩, ⟨areaIndex (2,3,8),true,(39929/125000)⟩, ⟨areaIndex (2,3,8),false,(10903/15625)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[22, 228, 7, 232, 26, 270, 2],⟨areaIndex (0,1,8),true,(64667/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[23, 229, 8, 233, 200, 1],⟨areaIndex (3,4,8),false,(51083/200000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 230],⟨areaIndex (1,3,5),true,(714963/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 268, 256],⟨areaIndex (0,1,3),true,(156941/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 265, 231],⟨areaIndex (0,8,9),true,(76551/250000)⟩⟩, .regular ⟨.polynomial 21,[258, 256, 9],⟨areaIndex (1,3,4),true,(60677/200000)⟩⟩,
   .regular ⟨.polynomial 36,[227, 259, 7],⟨areaIndex (3,5,7),false,(654477/1000000)⟩⟩, .regular ⟨.polynomial 23,[246, 13, 234],⟨areaIndex (2,8,9),true,(153307/500000)⟩⟩,
   .regular ⟨.polynomial 24,[240, 15, 236],⟨areaIndex (3,5,7),true,(6153/20000)⟩⟩, .regular ⟨.polynomial 28,[27, 0, 262, 257, 230],⟨areaIndex (2,3,7),true,(52393/500000)⟩⟩,
   .regular ⟨.polynomial 37,[258, 238, 25, 242, 3],⟨areaIndex (2,5,8),true,(1816/15625)⟩⟩, .regular ⟨.polynomial 30,[239, 29, 250, 8, 0, 264, 23],⟨areaIndex (2,5,7),true,(12393/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(12393/100000)⟩, ⟨areaIndex (2,5,8),true,(1816/15625)⟩, ⟨areaIndex (2,3,7),true,(52393/500000)⟩,
   ⟨areaIndex (3,5,7),true,(6153/20000)⟩, ⟨areaIndex (2,8,9),true,(153307/500000)⟩, ⟨areaIndex (3,5,7),false,(654477/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(60677/200000)⟩, ⟨areaIndex (0,8,9),true,(76551/250000)⟩, ⟨areaIndex (0,1,3),true,(156941/500000)⟩,
   ⟨areaIndex (1,3,5),true,(714963/1000000)⟩, ⟨areaIndex (3,4,8),false,(51083/200000)⟩, ⟨areaIndex (0,1,8),true,(64667/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[246, 49, 21, 265, 257, 263, 210],⟨areaIndex (1,7,9),true,(95989/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 241, 264, 245, 266, 243, 13],⟨areaIndex (1,5,8),true,(2778/15625)⟩⟩,
   .regular ⟨.polynomial 12,[235, 0, 246],⟨areaIndex (1,3,8),false,(719379/1000000)⟩⟩, .regular ⟨.polynomial 33,[215, 4, 247],⟨areaIndex (2,3,8),false,(43611/62500)⟩⟩,
   .regular ⟨.polynomial 34,[6, 255, 23],⟨areaIndex (2,3,8),true,(79859/250000)⟩⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [9, 20] ⟨areaIndex (2,4,9),true,(107881/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[242, 248, 280, 281, 20, 269, 19],⟨areaIndex (1,7,8),true,(115123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 26, 0, 272, 275, 264, 11],⟨areaIndex (2,7,9),true,(24123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[239, 249, 7, 271, 19, 283, 15],⟨areaIndex (0,7,8),true,(120211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[221, 253, 10, 4, 270, 237],⟨areaIndex (2,4,8),false,(663043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 29, 261, 12, 294, 18, 21],⟨areaIndex (0,1,7),true,(25579/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 30, 262, 13, 42, 20, 9],⟨areaIndex (1,5,7),true,(121351/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(121351/500000)⟩, ⟨areaIndex (0,1,7),true,(25579/200000)⟩, ⟨areaIndex (2,4,8),false,(663043/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120211/1000000)⟩, ⟨areaIndex (2,7,9),true,(24123/200000)⟩, ⟨areaIndex (1,7,8),true,(115123/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(107881/1000000)⟩, ⟨areaIndex (2,3,8),true,(79859/250000)⟩, ⟨areaIndex (2,3,8),false,(43611/62500)⟩,
   ⟨areaIndex (1,3,8),false,(719379/1000000)⟩, ⟨areaIndex (1,5,8),true,(2778/15625)⟩, ⟨areaIndex (1,7,9),true,(95989/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 64, 263, 267, 222, 22],⟨areaIndex (3,4,7),false,(51197/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[18, 253, 32, 257, 21, 295, 2],⟨areaIndex (0,1,8),true,(25869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[19, 254, 33, 258, 225, 1],⟨areaIndex (3,4,8),false,(255411/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 255],⟨areaIndex (1,3,5),true,(714973/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 293, 281],⟨areaIndex (0,1,3),true,(62779/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 290, 256],⟨areaIndex (0,8,9),true,(306211/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[251, 283, 6],⟨areaIndex (3,5,7),false,(654469/1000000)⟩⟩, .regular ⟨.polynomial 23,[270, 11, 258],⟨areaIndex (2,8,9),true,(61323/200000)⟩⟩,
   .regular ⟨.polynomial 37,[280, 260, 20, 264, 1],⟨areaIndex (2,5,8),true,(116227/1000000)⟩⟩, .regular ⟨.polynomial 8,[27, 295, 270, 7, 5, 296, 253],⟨areaIndex (0,3,8),true,(60537/500000)⟩⟩,
   .regular ⟨.polynomial 30,[262, 52, 273, 6, 1, 287, 19],⟨areaIndex (2,5,7),true,(61967/500000)⟩⟩, .regular ⟨.polynomial 38,[269, 72, 17, 288, 280, 286, 233],⟨areaIndex (1,7,9),true,(19199/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(19199/200000)⟩, ⟨areaIndex (2,5,7),true,(61967/500000)⟩, ⟨areaIndex (0,3,8),true,(60537/500000)⟩,
   ⟨areaIndex (2,5,8),true,(116227/1000000)⟩, ⟨areaIndex (2,8,9),true,(61323/200000)⟩, ⟨areaIndex (3,5,7),false,(654469/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(306211/1000000)⟩, ⟨areaIndex (0,1,3),true,(62779/200000)⟩, ⟨areaIndex (1,3,5),true,(714973/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(255411/1000000)⟩, ⟨areaIndex (0,1,8),true,(25869/200000)⟩, ⟨areaIndex (3,4,7),false,(51197/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[30, 264, 287, 268, 289, 266, 11],⟨areaIndex (1,5,8),true,(88897/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 299, 269],⟨areaIndex (0,3,5),true,(153537/500000)⟩⟩,
   .regular ⟨.polynomial 33,[238, 5, 270],⟨areaIndex (2,3,8),false,(697773/1000000)⟩⟩, .support 35 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 17] ⟨areaIndex (2,4,9),true,(53943/500000)⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[259, 269, 4, 291, 14, 303, 10],⟨areaIndex (0,7,8),true,(120213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[241, 273, 8, 24, 290, 257],⟨areaIndex (2,4,8),false,(2072/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 49, 281, 32, 314, 13, 16],⟨areaIndex (0,1,7),true,(127899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 50, 282, 33, 244, 5, 305],⟨areaIndex (0,5,7),true,(153959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 51, 283, 34, 63, 16, 7],⟨areaIndex (1,5,7),true,(15169/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 85, 284, 288, 243, 18],⟨areaIndex (3,4,7),false,(15999/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[15, 274, 53, 278, 17, 316, 3],⟨areaIndex (0,1,8),true,(32337/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 275, 54, 279, 295, 12],⟨areaIndex (2,5,8),true,(29057/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(29057/250000)⟩, ⟨areaIndex (0,1,8),true,(32337/250000)⟩, ⟨areaIndex (3,4,7),false,(15999/62500)⟩,
   ⟨areaIndex (1,5,7),true,(15169/62500)⟩, ⟨areaIndex (0,5,7),true,(153959/1000000)⟩, ⟨areaIndex (0,1,7),true,(127899/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(2072/3125)⟩, ⟨areaIndex (0,7,8),true,(120213/1000000)⟩, ⟨areaIndex (2,4,9),true,(53943/500000)⟩,
   ⟨areaIndex (2,3,8),false,(697773/1000000)⟩, ⟨areaIndex (0,3,5),true,(153537/500000)⟩, ⟨areaIndex (1,5,8),true,(88897/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[7, 309, 275],⟨areaIndex (0,8,9),true,(306213/1000000)⟩⟩, .regular ⟨.polynomial 1,[249, 1, 281],⟨areaIndex (2,3,8),false,(174443/250000)⟩⟩,
   .regular ⟨.polynomial 38,[284, 87, 10, 303, 295, 301, 248],⟨areaIndex (1,7,9),true,(23999/250000)⟩⟩, .regular ⟨.polynomial 31,[45, 279, 302, 283, 304, 281, 5],⟨areaIndex (1,5,8),true,(35559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[276, 282, 314, 315, 9, 303, 7],⟨areaIndex (1,7,8),true,(57563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[272, 282, 2, 304, 6, 316, 4],⟨areaIndex (0,7,8),true,(60107/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 282],⟨areaIndex (1,3,5),true,(22343/31250)⟩⟩, .regular ⟨.polynomial 19,[1, 316, 282],⟨areaIndex (0,8,9),true,(153107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[6, 63, 295, 46, 75, 1, 4],⟨areaIndex (1,5,7),true,(48541/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(48541/200000)⟩, ⟨areaIndex (0,8,9),true,(153107/500000)⟩, ⟨areaIndex (1,3,5),true,(22343/31250)⟩,
   ⟨areaIndex (0,7,8),true,(60107/500000)⟩, ⟨areaIndex (1,7,8),true,(57563/500000)⟩, ⟨areaIndex (1,5,8),true,(35559/200000)⟩,
   ⟨areaIndex (1,7,9),true,(23999/250000)⟩, ⟨areaIndex (2,3,8),false,(174443/250000)⟩, ⟨areaIndex (0,8,9),true,(306213/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(153959/1000000)⟩, ⟨areaIndex (0,8,9),true,(153107/500000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (1,3,5),true,(22343/31250)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(48541/200000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(6153/20000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmStage0
