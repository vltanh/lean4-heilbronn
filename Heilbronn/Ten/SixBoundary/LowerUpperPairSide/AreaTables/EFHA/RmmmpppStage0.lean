module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(143593/500000)), ((21139/200000),(278873/500000)), ((214763/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((73049/500000),(5029/8000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((196069/500000),(907/1000)), ((394377/1000000),(217633/250000)), ((22601/125000),(69567/100000)), ((350769/1000000),(140837/200000)), ((71/100),(1)), ((119863/1000000),(371989/500000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(39525991/62500000)⟩, ⟨areaIndex (3,4,8),false,(275575809681/500000000000)⟩, ⟨areaIndex (2,5,9),false,(222507973607/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(84463590803/125000000000)⟩, ⟨areaIndex (2,3,5),false,(480027041/500000000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(209219272501/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩, ⟨areaIndex (0,1,4),false,(289050728247/500000000000)⟩, ⟨areaIndex (0,1,3),false,(158221194811/250000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(377966747/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(113110732551/500000000000)⟩, ⟨areaIndex (0,2,3),true,(61761626913/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (39525991/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (275575809681/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (222507973607/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (84463590803/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480027041/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (5029/8000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (209219272501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (106407176803/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (289050728247/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (158221194811/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (377966747/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (113110732551/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61761626913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 0 3 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 4 2 3 5 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 4 3 5 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 1 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 0 1 2 3

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 4 3 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 0 1 3 4

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 3 7 2 4 5 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,3,4,5)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,4,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,7⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 0 1 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 7 0 2 5 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,1,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,4,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 1 2 3 4 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 7 1 2 3 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 7 2 3 5 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 7 3 4 5 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 2 0 3 5 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 2 0 5 7 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 8 0 1 3 4

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 8 0 1 3 4

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,3,4,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 36, 19],⟨areaIndex (0,4,7),false,(325439/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 25, 18],⟨areaIndex (2,5,7),false,(154811/200000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 40, 44, 42, 11],⟨areaIndex (0,1,3),true,(156789/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 35, 39, 36, 2],⟨areaIndex (0,3,8),true,(112449/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 32, 45, 35, 15],⟨areaIndex (1,2,5),true,(57823/500000)⟩⟩, .regular ⟨.polynomial 5,[34, 31, 33, 32, 10],⟨areaIndex (1,3,8),true,(39647/250000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 21, 2, 25, 7],⟨areaIndex (0,3,7),true,(68039/500000)⟩⟩, .regular ⟨.polynomial 7,[35, 22, 1, 24, 7],⟨areaIndex (1,3,7),true,(125377/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 24, 45, 29, 12],⟨areaIndex (0,5,8),true,(132969/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 25, 37, 30, 13],⟨areaIndex (1,5,8),true,(20167/200000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 31, 25, 49, 42, 35, 8],⟨areaIndex (0,3,8),true,(12691/100000)⟩⟩, .regular ⟨.polynomial 11,[42, 25, 36, 38, 6, 29, 17],⟨areaIndex (2,4,8),true,(106503/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(106503/1000000)⟩, ⟨areaIndex (0,3,8),true,(12691/100000)⟩, ⟨areaIndex (1,5,8),true,(20167/200000)⟩,
   ⟨areaIndex (0,5,8),true,(132969/1000000)⟩, ⟨areaIndex (1,3,7),true,(125377/1000000)⟩, ⟨areaIndex (0,3,7),true,(68039/500000)⟩,
   ⟨areaIndex (1,3,8),true,(39647/250000)⟩, ⟨areaIndex (1,2,5),true,(57823/500000)⟩, ⟨areaIndex (0,3,8),true,(112449/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(156789/1000000)⟩, ⟨areaIndex (2,5,7),false,(154811/200000)⟩, ⟨areaIndex (0,4,7),false,(325439/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 24, 37, 44, 51, 27, 19],⟨areaIndex (2,7,8),true,(123339/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 6, 30],⟨areaIndex (0,5,7),false,(651059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 46, 26],⟨areaIndex (0,5,7),true,(318969/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 36, 29],⟨areaIndex (2,4,5),true,(292503/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 3, 28],⟨areaIndex (2,5,7),true,(309339/1000000)⟩⟩, .regular ⟨.polynomial 17,[55],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[60],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .support 19 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [53, 29] ⟨areaIndex (1,4,7),true,(24267/200000)⟩,
   .regular ⟨.polynomial 20,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(707497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[31, 41, 56, 12, 5, 4],⟨areaIndex (1,3,8),false,(125631/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(125631/250000)⟩, ⟨areaIndex (2,3,4),false,(707497/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,4,7),true,(24267/200000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(309339/1000000)⟩, ⟨areaIndex (2,4,5),true,(292503/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(318969/1000000)⟩, ⟨areaIndex (0,5,7),false,(651059/1000000)⟩, ⟨areaIndex (2,7,8),true,(123339/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[31, 41, 9, 17, 32, 59],⟨areaIndex (0,4,7),false,(15117/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[32, 42, 10, 18, 68, 56, 20],⟨areaIndex (1,2,7),true,(96501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[33, 43, 11, 19, 66, 51],⟨areaIndex (2,3,7),true,(133403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[34, 44, 12, 20, 66, 6],⟨areaIndex (2,5,7),false,(647027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[3, 41, 60, 61, 66, 21],⟨areaIndex (0,3,8),true,(63833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[15, 41, 61, 20, 72, 24, 3],⟨areaIndex (1,2,8),true,(96949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[16, 42, 62, 21, 27, 58, 22],⟨areaIndex (1,3,8),true,(13193/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[17, 43, 63, 22, 71, 56, 4],⟨areaIndex (2,3,8),true,(114857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 46, 22, 59, 6, 54, 15],⟨areaIndex (2,7,8),true,(125523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 52, 55, 6, 3, 2, 60],⟨areaIndex (1,7,8),true,(109041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[13, 50, 55, 2, 73, 71],⟨areaIndex (0,5,8),true,(140747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 51, 56, 3, 14],⟨areaIndex (2,3,8),false,(107/200)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (0,5,8),true,(140747/1000000)⟩, ⟨areaIndex (1,7,8),true,(109041/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(125523/1000000)⟩, ⟨areaIndex (2,3,8),true,(114857/500000)⟩, ⟨areaIndex (1,3,8),true,(13193/62500)⟩,
   ⟨areaIndex (1,2,8),true,(96949/1000000)⟩, ⟨areaIndex (0,3,8),true,(63833/500000)⟩, ⟨areaIndex (2,5,7),false,(647027/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(133403/1000000)⟩, ⟨areaIndex (1,2,7),true,(96501/1000000)⟩, ⟨areaIndex (0,4,7),false,(15117/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[15, 52, 57, 4, 13, 14],⟨areaIndex (3,4,8),false,(533267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[16, 53, 58, 5, 16],⟨areaIndex (3,5,8),false,(292143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 54, 59, 6, 22, 58],⟨areaIndex (4,5,8),true,(99511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[42, 0, 60, 27, 82, 81, 80],⟨areaIndex (0,1,8),true,(118599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[3, 53, 55, 59, 78, 11],⟨areaIndex (0,3,7),true,(28659/200000)⟩⟩, .support 22 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [79, 51] ⟨areaIndex (1,3,4),true,(383109/1000000)⟩,
   .regular ⟨.polynomial 23,[8, 57],⟨areaIndex (1,3,5),true,(708891/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 58],⟨areaIndex (2,3,5),true,(725373/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 77, 71],⟨areaIndex (0,1,4),true,(304599/1000000)⟩⟩, .regular ⟨.polynomial 26,[52, 4, 62],⟨areaIndex (0,5,7),false,(321921/500000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 55, 89, 84, 1],⟨areaIndex (0,2,3),false,(321641/500000)⟩⟩, .regular ⟨.polynomial 27,[90, 84, 88, 87, 29],⟨areaIndex (0,2,5),true,(71501/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(71501/250000)⟩, ⟨areaIndex (0,2,3),false,(321641/500000)⟩, ⟨areaIndex (0,5,7),false,(321921/500000)⟩,
   ⟨areaIndex (0,1,4),true,(304599/1000000)⟩, ⟨areaIndex (2,3,5),true,(725373/1000000)⟩, ⟨areaIndex (1,3,5),true,(708891/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(383109/1000000)⟩, ⟨areaIndex (0,3,7),true,(28659/200000)⟩, ⟨areaIndex (0,1,8),true,(118599/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(99511/1000000)⟩, ⟨areaIndex (3,5,8),false,(292143/500000)⟩, ⟨areaIndex (3,4,8),false,(533267/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[85, 80, 7, 13, 2],⟨areaIndex (0,3,8),true,(13157/100000)⟩⟩, .regular ⟨.polynomial 29,[92, 7, 4, 80, 31],⟨areaIndex (1,2,4),true,(209009/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[93, 7, 91, 81, 32],⟨areaIndex (1,2,5),true,(243711/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 74, 81, 7, 53],⟨areaIndex (1,2,3),true,(5063/50000)⟩⟩,
   .regular ⟨.polynomial 31,[90, 9, 34, 30, 59],⟨areaIndex (1,3,4),true,(226291/500000)⟩⟩, .regular ⟨.polynomial 32,[91, 9, 6, 31, 60],⟨areaIndex (2,3,4),true,(174157/500000)⟩⟩,
   .regular ⟨.polynomial 6,[92, 69, 5, 73, 17],⟨areaIndex (0,3,7),true,(17997/125000)⟩⟩, .regular ⟨.polynomial 33,[11, 70, 23, 72, 17],⟨areaIndex (2,3,7),true,(152019/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 72, 93, 77, 35],⟨areaIndex (0,5,8),true,(4973/31250)⟩⟩, .regular ⟨.polynomial 9,[6, 73, 14, 78, 36],⟨areaIndex (1,5,8),true,(73827/500000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 74, 0, 76, 34],⟨areaIndex (4,5,8),true,(13361/100000)⟩⟩, .regular ⟨.polynomial 35,[15, 86, 75, 9, 80, 6, 64],⟨areaIndex (2,3,8),true,(33379/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(33379/125000)⟩, ⟨areaIndex (4,5,8),true,(13361/100000)⟩, ⟨areaIndex (1,5,8),true,(73827/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4973/31250)⟩, ⟨areaIndex (2,3,7),true,(152019/1000000)⟩, ⟨areaIndex (0,3,7),true,(17997/125000)⟩,
   ⟨areaIndex (2,3,4),true,(174157/500000)⟩, ⟨areaIndex (1,3,4),true,(226291/500000)⟩, ⟨areaIndex (1,2,3),true,(5063/50000)⟩,
   ⟨areaIndex (1,2,5),true,(243711/1000000)⟩, ⟨areaIndex (1,2,4),true,(209009/1000000)⟩, ⟨areaIndex (0,3,8),true,(13157/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[16, 87, 76, 10, 81, 7, 24],⟨areaIndex (1,4,5),true,(313763/1000000)⟩⟩, .regular ⟨.polynomial 36,[78, 88, 76, 0, 77, 41, 42],⟨areaIndex (5,7,8),true,(99419/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 83, 77, 14, 94, 18, 34],⟨areaIndex (0,3,8),true,(166063/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 84, 81, 12, 90, 19, 66],⟨areaIndex (1,3,8),true,(131377/500000)⟩⟩,
   .regular ⟨.polynomial 38,[107, 82, 12, 97, 104, 91, 46],⟨areaIndex (2,4,8),true,(190651/1000000)⟩⟩, .regular ⟨.polynomial 12,[105, 3, 21, 97, 17, 80, 72],⟨areaIndex (2,7,8),true,(134773/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 87, 7],⟨areaIndex (2,4,5),true,(417261/1000000)⟩⟩, .regular ⟨.polynomial 39,[84, 82, 5],⟨areaIndex (3,5,8),true,(285419/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23],⟨areaIndex (1,3,4),false,(695401/1000000)⟩⟩, .regular ⟨.polynomial 20,[25],⟨areaIndex (3,4,5),false,(274627/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16],⟨areaIndex (2,4,5),false,(325843/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(582739/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(582739/1000000)⟩, ⟨areaIndex (2,4,5),false,(325843/500000)⟩, ⟨areaIndex (3,4,5),false,(274627/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(695401/1000000)⟩, ⟨areaIndex (3,5,8),true,(285419/1000000)⟩, ⟨areaIndex (2,4,5),true,(417261/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(134773/1000000)⟩, ⟨areaIndex (2,4,8),true,(190651/1000000)⟩, ⟨areaIndex (1,3,8),true,(131377/500000)⟩,
   ⟨areaIndex (0,3,8),true,(166063/1000000)⟩, ⟨areaIndex (5,7,8),true,(99419/1000000)⟩, ⟨areaIndex (1,4,5),true,(313763/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[79, 4, 15, 9, 115, 20, 21],⟨areaIndex (1,2,8),true,(122929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[1, 92, 95, 17, 0, 9, 100],⟨areaIndex (1,7,8),true,(124867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[2, 93, 96, 18, 2],⟨areaIndex (2,3,7),false,(396739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[54, 7, 96, 15, 27, 112],⟨areaIndex (0,5,8),true,(4029/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[55, 8, 97, 16, 22, 5],⟨areaIndex (2,4,8),false,(13763/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[56, 9, 98, 17, 10, 97],⟨areaIndex (4,5,8),true,(140841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 0, 99, 13, 121, 33, 119],⟨areaIndex (0,1,8),true,(30799/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 1, 100, 14, 8],⟨areaIndex (2,5,8),false,(160097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 2, 101, 15, 8, 10],⟨areaIndex (3,4,8),false,(2559/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[10, 3, 102, 16, 60, 101],⟨areaIndex (3,5,8),false,(498951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 95, 97, 101, 120, 19],⟨areaIndex (0,3,7),true,(97677/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,5, false⟩,[1, 21, 98, 100, 62, 3],⟨areaIndex (2,5,7),false,(78571/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(78571/125000)⟩, ⟨areaIndex (0,3,7),true,(97677/500000)⟩, ⟨areaIndex (3,5,8),false,(498951/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(2559/6250)⟩, ⟨areaIndex (2,5,8),false,(160097/500000)⟩, ⟨areaIndex (0,1,8),true,(30799/250000)⟩,
   ⟨areaIndex (4,5,8),true,(140841/1000000)⟩, ⟨areaIndex (2,4,8),false,(13763/40000)⟩, ⟨areaIndex (0,5,8),true,(4029/25000)⟩,
   ⟨areaIndex (2,3,7),false,(396739/1000000)⟩, ⟨areaIndex (1,7,8),true,(124867/1000000)⟩, ⟨areaIndex (1,2,8),true,(122929/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[10, 99],⟨areaIndex (1,3,5),true,(724717/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 100],⟨areaIndex (2,3,5),true,(734623/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 119, 113],⟨areaIndex (0,1,4),true,(77299/250000)⟩⟩, .regular ⟨.polynomial 40,[22, 108, 9],⟨areaIndex (2,4,5),true,(106123/250000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 97, 131, 126, 1],⟨areaIndex (0,2,3),false,(316859/500000)⟩⟩, .regular ⟨.polynomial 4,[132, 4, 130, 37, 71],⟨areaIndex (1,2,5),true,(31379/125000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 113, 120, 4, 92],⟨areaIndex (1,2,3),true,(102991/1000000)⟩⟩, .regular ⟨.polynomial 31,[129, 6, 73, 21, 98],⟨areaIndex (1,3,4),true,(7437/15625)⟩⟩,
   .regular ⟨.polynomial 32,[130, 6, 3, 22, 99],⟨areaIndex (2,3,4),true,(190761/500000)⟩⟩, .regular ⟨.polynomial 41,[131, 110, 10, 113, 100],⟨areaIndex (3,4,7),true,(93973/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[132, 109, 31, 0, 13],⟨areaIndex (0,3,7),true,(48937/250000)⟩⟩, .regular ⟨.polynomial 42,[112, 30, 110, 7, 27, 117, 23],⟨areaIndex (5,7,8),true,(143721/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(143721/1000000)⟩, ⟨areaIndex (0,3,7),true,(48937/250000)⟩, ⟨areaIndex (3,4,7),true,(93973/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(190761/500000)⟩, ⟨areaIndex (1,3,4),true,(7437/15625)⟩, ⟨areaIndex (1,2,3),true,(102991/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(31379/125000)⟩, ⟨areaIndex (0,2,3),false,(316859/500000)⟩, ⟨areaIndex (2,4,5),true,(106123/250000)⟩,
   ⟨areaIndex (0,1,4),true,(77299/250000)⟩, ⟨areaIndex (2,3,5),true,(734623/1000000)⟩, ⟨areaIndex (1,3,5),true,(724717/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 43,[134, 6, 9, 10, 78, 25, 27],⟨areaIndex (0,2,5),true,(290397/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 118, 112, 0, 129, 11, 13],⟨areaIndex (0,3,8),true,(180619/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 119, 116, 8, 125, 12, 27],⟨areaIndex (1,3,8),true,(280231/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 114, 120, 5, 34, 116, 24],⟨areaIndex (4,5,8),true,(10389/62500)⟩⟩,
   .regular ⟨.polynomial 38,[143, 118, 9, 133, 140, 127, 23],⟨areaIndex (0,1,3),true,(85011/500000)⟩⟩, .regular ⟨.polynomial 38,[144, 119, 10, 134, 141, 128, 83],⟨areaIndex (2,4,8),true,(95589/500000)⟩⟩,
   .regular ⟨.polynomial 12,[142, 6, 16, 134, 5, 117, 109],⟨areaIndex (2,7,8),true,(2973/20000)⟩⟩, .regular ⟨.polynomial 45,[141, 110, 33],⟨areaIndex (0,4,5),false,(115191/250000)⟩⟩,
   .regular ⟨.polynomial 13,[111, 9, 121],⟨areaIndex (0,5,7),false,(591389/1000000)⟩⟩, .regular ⟨.polynomial 14,[29, 137, 9],⟨areaIndex (0,5,7),true,(397881/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 127, 6],⟨areaIndex (2,4,5),true,(225201/500000)⟩⟩, .regular ⟨.polynomial 39,[124, 122, 11],⟨areaIndex (3,5,8),true,(329721/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(329721/1000000)⟩, ⟨areaIndex (2,4,5),true,(225201/500000)⟩, ⟨areaIndex (0,5,7),true,(397881/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(591389/1000000)⟩, ⟨areaIndex (0,4,5),false,(115191/250000)⟩, ⟨areaIndex (2,7,8),true,(2973/20000)⟩,
   ⟨areaIndex (2,4,8),true,(95589/500000)⟩, ⟨areaIndex (0,1,3),true,(85011/500000)⟩, ⟨areaIndex (4,5,8),true,(10389/62500)⟩,
   ⟨areaIndex (1,3,8),true,(280231/1000000)⟩, ⟨areaIndex (0,3,8),true,(180619/1000000)⟩, ⟨areaIndex (0,2,5),true,(290397/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[7],⟨areaIndex (0,3,4),false,(414989/500000)⟩⟩, .regular ⟨.polynomial 18,[22],⟨areaIndex (1,3,4),false,(172701/250000)⟩⟩,
   .regular ⟨.polynomial 46,[3],⟨areaIndex (2,4,9),false,(274799/500000)⟩⟩, .regular ⟨.polynomial 20,[25],⟨areaIndex (3,4,5),false,(265377/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (2,4,5),false,(309239/500000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(274799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[121, 131, 8, 19, 154, 28],⟨areaIndex (2,3,7),true,(189489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[122, 132, 9, 20, 18, 94],⟨areaIndex (2,5,7),false,(115751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[123, 133, 10, 21, 154, 136],⟨areaIndex (3,4,7),true,(18803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 21, 149, 41, 157, 31, 2],⟨areaIndex (2,3,8),true,(144601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[4, 1, 140, 3, 4],⟨areaIndex (2,3,7),false,(362583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[98, 11, 140, 1, 22, 156],⟨areaIndex (0,5,8),true,(176727/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(176727/1000000)⟩, ⟨areaIndex (2,3,7),false,(362583/1000000)⟩, ⟨areaIndex (2,3,8),true,(144601/500000)⟩,
   ⟨areaIndex (3,4,7),true,(18803/200000)⟩, ⟨areaIndex (2,5,7),false,(115751/200000)⟩, ⟨areaIndex (2,3,7),true,(189489/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(274799/500000)⟩, ⟨areaIndex (2,4,5),false,(309239/500000)⟩, ⟨areaIndex (3,4,5),false,(265377/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(274799/500000)⟩, ⟨areaIndex (1,3,4),false,(172701/250000)⟩, ⟨areaIndex (0,3,4),false,(414989/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[99, 12, 141, 2, 30, 35],⟨areaIndex (1,5,8),true,(82783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[100, 13, 142, 3, 28, 8],⟨areaIndex (2,4,8),false,(72777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[101, 14, 143, 4, 15, 142],⟨areaIndex (4,5,8),true,(17327/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 0, 144, 21, 166, 36, 164],⟨areaIndex (0,1,8),true,(125509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[11, 1, 145, 22, 10, 12],⟨areaIndex (3,4,8),false,(3791/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[12, 2, 146, 23, 104, 145],⟨areaIndex (3,5,8),false,(119067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 139, 141, 9, 164, 28],⟨areaIndex (0,3,7),true,(215043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,8, true⟩,[2, 140, 142, 10, 2],⟨areaIndex (4,7,8),false,(38417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[2, 32, 143, 145, 42, 10],⟨areaIndex (2,3,7),true,(2499/12500)⟩⟩, .regular ⟨.polynomial 24,[26, 144],⟨areaIndex (2,3,5),true,(1497/2000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 163, 157],⟨areaIndex (0,1,4),true,(311509/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 25, 148],⟨areaIndex (0,3,5),true,(176481/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(176481/250000)⟩, ⟨areaIndex (0,1,4),true,(311509/1000000)⟩, ⟨areaIndex (2,3,5),true,(1497/2000)⟩,
   ⟨areaIndex (2,3,7),true,(2499/12500)⟩, ⟨areaIndex (4,7,8),false,(38417/200000)⟩, ⟨areaIndex (0,3,7),true,(215043/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(119067/250000)⟩, ⟨areaIndex (3,4,8),false,(3791/10000)⟩, ⟨areaIndex (0,1,8),true,(125509/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(17327/100000)⟩, ⟨areaIndex (2,4,8),false,(72777/250000)⟩, ⟨areaIndex (1,5,8),true,(82783/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[139, 5, 149],⟨areaIndex (0,5,7),false,(286047/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 165, 37],⟨areaIndex (0,5,7),true,(51681/125000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 13, 26],⟨areaIndex (1,3,5),true,(387759/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 157, 18],⟨areaIndex (2,3,4),true,(77387/200000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 157, 13],⟨areaIndex (2,4,5),true,(57181/125000)⟩⟩, .regular ⟨.polynomial 50,[20, 152, 150],⟨areaIndex (3,4,8),true,(56003/200000)⟩⟩,
   .regular ⟨.polynomial 2,[120, 147, 181, 176, 7],⟨areaIndex (0,2,3),false,(157253/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 7, 121, 35, 30],⟨areaIndex (0,1,5),true,(2971/31250)⟩⟩,
   .regular ⟨.polynomial 28,[8, 172, 13, 20, 7],⟨areaIndex (0,3,8),true,(2831/15625)⟩⟩, .regular ⟨.polynomial 29,[184, 49, 10, 50, 123],⟨areaIndex (1,2,4),true,(124751/500000)⟩⟩,
   .regular ⟨.polynomial 4,[185, 7, 2, 51, 124],⟨areaIndex (1,2,5),true,(53539/200000)⟩⟩, .regular ⟨.polynomial 52,[1, 166, 173, 7, 32],⟨areaIndex (1,2,3),true,(53847/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(53847/500000)⟩, ⟨areaIndex (1,2,5),true,(53539/200000)⟩, ⟨areaIndex (1,2,4),true,(124751/500000)⟩,
   ⟨areaIndex (0,3,8),true,(2831/15625)⟩, ⟨areaIndex (0,1,5),true,(2971/31250)⟩, ⟨areaIndex (0,2,3),false,(157253/250000)⟩,
   ⟨areaIndex (3,4,8),true,(56003/200000)⟩, ⟨areaIndex (2,4,5),true,(57181/125000)⟩, ⟨areaIndex (2,3,4),true,(77387/200000)⟩,
   ⟨areaIndex (1,3,5),true,(387759/500000)⟩, ⟨areaIndex (0,5,7),true,(51681/125000)⟩, ⟨areaIndex (0,5,7),false,(286047/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[182, 9, 126, 32, 151],⟨areaIndex (1,3,4),true,(259621/500000)⟩⟩, .regular ⟨.polynomial 32,[183, 15, 6, 33, 152],⟨areaIndex (2,3,4),true,(12517/31250)⟩⟩,
   .regular ⟨.polynomial 41,[184, 163, 19, 166, 153],⟨areaIndex (3,4,7),true,(48027/500000)⟩⟩, .regular ⟨.polynomial 53,[154, 22, 6, 167, 185],⟨areaIndex (3,5,8),false,(456499/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[186, 163, 7, 1, 23],⟨areaIndex (0,3,7),true,(216157/1000000)⟩⟩, .regular ⟨.polynomial 54,[12, 2, 171, 169, 35],⟨areaIndex (4,5,7),true,(19137/200000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 42, 15, 171, 129],⟨areaIndex (1,5,8),true,(176833/1000000)⟩⟩, .regular ⟨.polynomial 55,[184, 48, 183, 49, 23],⟨areaIndex (0,2,8),true,(164531/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 179, 44, 10, 173, 7, 157],⟨areaIndex (2,3,8),true,(159209/500000)⟩⟩, .regular ⟨.polynomial 42,[170, 51, 168, 16, 45, 175, 39],⟨areaIndex (5,7,8),true,(3311/20000)⟩⟩,
   .regular ⟨.polynomial 43,[192, 11, 23, 24, 136, 41, 44],⟨areaIndex (0,2,5),true,(332497/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 176, 182, 0, 188, 12, 42],⟨areaIndex (0,1,8),true,(137091/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(137091/1000000)⟩, ⟨areaIndex (0,2,5),true,(332497/1000000)⟩, ⟨areaIndex (5,7,8),true,(3311/20000)⟩,
   ⟨areaIndex (2,3,8),true,(159209/500000)⟩, ⟨areaIndex (0,2,8),true,(164531/1000000)⟩, ⟨areaIndex (1,5,8),true,(176833/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(19137/200000)⟩, ⟨areaIndex (0,3,7),true,(216157/1000000)⟩, ⟨areaIndex (3,5,8),false,(456499/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(48027/500000)⟩, ⟨areaIndex (2,3,4),true,(12517/31250)⟩, ⟨areaIndex (1,3,4),true,(259621/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 10,[7, 177, 171, 1, 188, 26, 40],⟨areaIndex (0,3,8),true,(208439/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 178, 19, 14, 184, 27, 44],⟨areaIndex (1,3,8),true,(311827/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 173, 179, 9, 6, 175, 39],⟨areaIndex (0,5,8),true,(91463/500000)⟩⟩, .regular ⟨.polynomial 44,[22, 174, 180, 12, 57, 176, 40],⟨areaIndex (4,5,8),true,(38201/200000)⟩⟩,
   .regular ⟨.polynomial 38,[142, 38, 203, 22, 16, 193, 187],⟨areaIndex (0,2,3),false,(570131/1000000)⟩⟩, .regular ⟨.polynomial 38,[204, 23, 17, 194, 201, 188, 39],⟨areaIndex (0,1,3),true,(6337/31250)⟩⟩,
   .regular ⟨.polynomial 38,[205, 24, 18, 195, 202, 189, 144],⟨areaIndex (2,4,8),true,(38583/200000)⟩⟩, .regular ⟨.polynomial 58,[7, 196, 190],⟨areaIndex (0,1,4),true,(323091/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[202, 171, 52],⟨areaIndex (0,4,5),false,(225757/500000)⟩⟩, .regular ⟨.polynomial 13,[16, 31, 182],⟨areaIndex (0,3,5),true,(144521/200000)⟩⟩,
   .regular ⟨.polynomial 13,[173, 17, 183],⟨areaIndex (0,5,7),false,(28549/50000)⟩⟩, .regular ⟨.polynomial 14,[8, 199, 13],⟨areaIndex (0,5,7),true,(110369/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(110369/250000)⟩, ⟨areaIndex (0,5,7),false,(28549/50000)⟩, ⟨areaIndex (0,3,5),true,(144521/200000)⟩,
   ⟨areaIndex (0,4,5),false,(225757/500000)⟩, ⟨areaIndex (0,1,4),true,(323091/1000000)⟩, ⟨areaIndex (2,4,8),true,(38583/200000)⟩,
   ⟨areaIndex (0,1,3),true,(6337/31250)⟩, ⟨areaIndex (0,2,3),false,(570131/1000000)⟩, ⟨areaIndex (4,5,8),true,(38201/200000)⟩,
   ⟨areaIndex (0,5,8),true,(91463/500000)⟩, ⟨areaIndex (1,3,8),true,(311827/1000000)⟩, ⟨areaIndex (0,3,8),true,(208439/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[10, 17, 60],⟨areaIndex (1,3,5),true,(818381/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 190, 9],⟨areaIndex (2,4,5),true,(11923/25000)⟩⟩,
   .regular ⟨.polynomial 39,[187, 185, 16],⟨areaIndex (3,5,8),true,(7031/20000)⟩⟩, .regular ⟨.polynomial 17,[9],⟨areaIndex (0,3,4),false,(24913/31250)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (1,3,4),false,(676909/1000000)⟩⟩, .regular ⟨.polynomial 46,[3],⟨areaIndex (2,4,9),false,(13077/25000)⟩⟩,
   .regular ⟨.polynomial 20,[44],⟨areaIndex (3,4,5),false,(503/2000)⟩⟩, .regular ⟨.polynomial 21,[29],⟨areaIndex (2,4,5),false,(18733/31250)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(13077/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[184, 194, 9, 28, 215, 197],⟨areaIndex (3,4,7),true,(24043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,7, true⟩,[11, 24, 210, 19, 212, 28],⟨areaIndex (4,7,8),true,(48239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[158, 8, 200, 26, 24, 13],⟨areaIndex (0,5,8),true,(202967/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(202967/1000000)⟩, ⟨areaIndex (4,7,8),true,(48239/500000)⟩, ⟨areaIndex (3,4,7),true,(24043/250000)⟩,
   ⟨areaIndex (2,3,4),false,(13077/25000)⟩, ⟨areaIndex (2,4,5),false,(18733/31250)⟩, ⟨areaIndex (3,4,5),false,(503/2000)⟩,
   ⟨areaIndex (2,4,9),false,(13077/25000)⟩, ⟨areaIndex (1,3,4),false,(676909/1000000)⟩, ⟨areaIndex (0,3,4),false,(24913/31250)⟩,
   ⟨areaIndex (3,5,8),true,(7031/20000)⟩, ⟨areaIndex (2,4,5),true,(11923/25000)⟩, ⟨areaIndex (1,3,5),true,(818381/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[159, 9, 201, 27, 37, 11],⟨areaIndex (1,5,8),true,(187671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[160, 10, 202, 28, 35, 5],⟨areaIndex (2,4,8),false,(132287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[161, 11, 203, 29, 12, 202],⟨areaIndex (4,5,8),true,(48597/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[7, 0, 204, 20, 6, 8],⟨areaIndex (3,4,8),false,(354531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 5, 199, 6, 222, 27],⟨areaIndex (0,3,7),true,(238591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[37, 31, 200, 202, 55, 32],⟨areaIndex (2,3,7),true,(217357/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 18, 203],⟨areaIndex (0,3,5),true,(773067/1000000)⟩⟩, .regular ⟨.polynomial 26,[194, 2, 204],⟨areaIndex (0,5,7),false,(274273/500000)⟩⟩,
   .regular ⟨.polynomial 60,[221, 220, 9],⟨areaIndex (0,4,7),true,(141239/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 221, 35],⟨areaIndex (0,5,7),true,(461517/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 222, 36],⟨areaIndex (0,5,8),false,(72499/250000)⟩⟩, .regular ⟨.polynomial 48,[33, 10, 20],⟨areaIndex (1,3,5),true,(106381/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(106381/125000)⟩, ⟨areaIndex (0,5,8),false,(72499/250000)⟩, ⟨areaIndex (0,5,7),true,(461517/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(141239/500000)⟩, ⟨areaIndex (0,5,7),false,(274273/500000)⟩, ⟨areaIndex (0,3,5),true,(773067/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(217357/1000000)⟩, ⟨areaIndex (0,3,7),true,(238591/1000000)⟩, ⟨areaIndex (3,4,8),false,(354531/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(48597/250000)⟩, ⟨areaIndex (2,4,8),false,(132287/500000)⟩, ⟨areaIndex (1,5,8),true,(187671/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[198, 11, 21],⟨areaIndex (1,3,8),false,(9019/20000)⟩⟩, .regular ⟨.polynomial 49,[7, 215, 15],⟨areaIndex (2,3,4),true,(406529/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[41, 215, 23],⟨areaIndex (2,3,5),true,(95371/125000)⟩⟩, .regular ⟨.polynomial 40,[32, 216, 12],⟨areaIndex (2,4,5),true,(480303/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 9, 178, 31, 24],⟨areaIndex (0,1,5),true,(34999/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 229, 12, 17, 9],⟨areaIndex (0,3,8),true,(43869/200000)⟩⟩,
   .regular ⟨.polynomial 29,[241, 53, 34, 54, 180],⟨areaIndex (1,2,4),true,(271517/1000000)⟩⟩, .regular ⟨.polynomial 4,[242, 7, 2, 55, 181],⟨areaIndex (1,2,5),true,(153961/500000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 223, 230, 6, 26],⟨areaIndex (1,2,3),true,(120551/1000000)⟩⟩, .regular ⟨.polynomial 31,[183, 26, 208, 28, 239],⟨areaIndex (1,3,5),false,(484677/500000)⟩⟩,
   .regular ⟨.polynomial 31,[240, 10, 184, 27, 209],⟨areaIndex (1,3,4),true,(583623/1000000)⟩⟩, .regular ⟨.polynomial 32,[42, 28, 210, 26, 241],⟨areaIndex (2,3,5),false,(434993/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(434993/500000)⟩, ⟨areaIndex (1,3,4),true,(583623/1000000)⟩, ⟨areaIndex (1,3,5),false,(484677/500000)⟩,
   ⟨areaIndex (1,2,3),true,(120551/1000000)⟩, ⟨areaIndex (1,2,5),true,(153961/500000)⟩, ⟨areaIndex (1,2,4),true,(271517/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(43869/200000)⟩, ⟨areaIndex (0,1,5),true,(34999/250000)⟩, ⟨areaIndex (2,4,5),true,(480303/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(95371/125000)⟩, ⟨areaIndex (2,3,4),true,(406529/1000000)⟩, ⟨areaIndex (1,3,8),false,(9019/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[242, 9, 211, 27, 29],⟨areaIndex (0,2,3),true,(274821/1000000)⟩⟩, .regular ⟨.polynomial 32,[243, 10, 212, 28, 44],⟨areaIndex (3,4,5),true,(121231/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[244, 223, 21, 0, 213],⟨areaIndex (3,4,7),true,(21239/200000)⟩⟩, .regular ⟨.polynomial 53,[245, 36, 9, 1, 214],⟨areaIndex (3,4,8),true,(153707/500000)⟩⟩,
   .regular ⟨.polynomial 53,[215, 24, 10, 2, 246],⟨areaIndex (3,5,8),false,(51413/125000)⟩⟩, .regular ⟨.polynomial 6,[247, 224, 11, 2, 25],⟨areaIndex (0,3,7),true,(991/4000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 225, 57, 227, 1],⟨areaIndex (2,3,7),true,(7641/31250)⟩⟩, .regular ⟨.polynomial 62,[249, 238, 244, 8, 27],⟨areaIndex (0,1,4),true,(41893/125000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 17, 25, 12, 10],⟨areaIndex (0,2,5),true,(355759/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 42, 26, 234, 9],⟨areaIndex (0,5,8),true,(226397/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 43, 22, 235, 10],⟨areaIndex (1,5,8),true,(107701/500000)⟩⟩, .regular ⟨.polynomial 64,[19, 44, 236, 9, 11],⟨areaIndex (4,5,8),true,(207043/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(207043/1000000)⟩, ⟨areaIndex (1,5,8),true,(107701/500000)⟩, ⟨areaIndex (0,5,8),true,(226397/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(355759/1000000)⟩, ⟨areaIndex (0,1,4),true,(41893/125000)⟩, ⟨areaIndex (2,3,7),true,(7641/31250)⟩,
   ⟨areaIndex (0,3,7),true,(991/4000)⟩, ⟨areaIndex (3,5,8),false,(51413/125000)⟩, ⟨areaIndex (3,4,8),true,(153707/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21239/200000)⟩, ⟨areaIndex (3,4,5),true,(121231/1000000)⟩, ⟨areaIndex (0,2,3),true,(274821/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 65,[249, 62, 248, 0, 25],⟨areaIndex (4,7,8),true,(1867/15625)⟩⟩, .regular ⟨.polynomial 34,[244, 46, 2, 9, 24],⟨areaIndex (4,5,8),true,(10967/50000)⟩⟩,
   .regular ⟨.polynomial 66,[47, 1, 233, 0, 34],⟨areaIndex (5,7,8),true,(8801/50000)⟩⟩, .regular ⟨.polynomial 67,[12, 262, 241, 57, 8, 7, 42],⟨areaIndex (0,1,7),true,(52899/250000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 30, 25, 0, 20, 10, 18],⟨areaIndex (0,2,7),true,(302639/1000000)⟩⟩, .regular ⟨.polynomial 69,[26, 253, 50, 0, 242, 11, 33],⟨areaIndex (2,3,8),true,(36531/100000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 254, 4, 12, 51, 33, 38],⟨areaIndex (0,5,7),true,(465181/1000000)⟩⟩, .regular ⟨.polynomial 71,[240, 266, 0, 22, 13, 23, 230],⟨areaIndex (1,2,7),true,(160219/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[5, 267, 256, 24, 10, 0, 36],⟨areaIndex (1,2,8),true,(148173/1000000)⟩⟩, .regular ⟨.polynomial 43,[263, 25, 13, 30, 207, 49, 52],⟨areaIndex (0,2,5),true,(211231/500000)⟩⟩,
   .regular ⟨.polynomial 73,[264, 1, 14, 4, 208, 44, 53],⟨areaIndex (0,2,8),true,(10659/50000)⟩⟩, .regular ⟨.polynomial 57,[1, 242, 248, 17, 0, 244, 36],⟨areaIndex (2,3,7),true,(141649/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(141649/500000)⟩, ⟨areaIndex (0,2,8),true,(10659/50000)⟩, ⟨areaIndex (0,2,5),true,(211231/500000)⟩,
   ⟨areaIndex (1,2,8),true,(148173/1000000)⟩, ⟨areaIndex (1,2,7),true,(160219/1000000)⟩, ⟨areaIndex (0,5,7),true,(465181/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(36531/100000)⟩, ⟨areaIndex (0,2,7),true,(302639/1000000)⟩, ⟨areaIndex (0,1,7),true,(52899/250000)⟩,
   ⟨areaIndex (5,7,8),true,(8801/50000)⟩, ⟨areaIndex (4,5,8),true,(10967/50000)⟩, ⟨areaIndex (4,7,8),true,(1867/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[271, 20, 27, 261, 23, 255, 210],⟨areaIndex (2,4,8),true,(213591/1000000)⟩⟩, .regular ⟨.polynomial 74,[267, 14, 17, 58, 56, 38, 211],⟨areaIndex (4,5,8),true,(58013/250000)⟩⟩,
   .regular ⟨.polynomial 75,[2, 252, 23],⟨areaIndex (2,3,4),true,(482493/1000000)⟩⟩, .regular ⟨.polynomial 15,[2, 252, 1],⟨areaIndex (2,4,5),true,(538643/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(517507/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(517507/1000000)⟩, ⟨areaIndex (2,4,5),true,(538643/1000000)⟩, ⟨areaIndex (2,3,4),true,(482493/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(58013/250000)⟩, ⟨areaIndex (2,4,8),true,(213591/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,5)) (low := (538643/1000000))
    (high := (517507/1000000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpppStage0
