module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(140527/250000)), ((651099/1000000),(881577/1000000)), ((21201/40000),(907/1000)), ((651099/1000000),(881577/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((202603/500000),(788577/1000000)), ((378639/1000000),(196057/250000)), ((135799/1000000),(109089/200000)), ((60319/125000),(844909/1000000)), ((799743/1000000),(1)), ((119863/1000000),(137131/250000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(162022016643/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(939447793/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(6052272449/10000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,8),false,(334673205281/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(306540465981/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(137394783913/250000000000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(330669091437/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(651099/1000000)⟩, ⟨areaIndex (0,2,3),true,(193459534019/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(42767189913/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(16321507259/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (162022016643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (939447793/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (6052272449/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (334673205281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (306540465981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (137394783913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (330669091437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (651099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (193459534019/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (42767189913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (16321507259/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 2 4 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 3 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,5,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,3,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,8,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 0 1 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 2 3 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (2,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 22, 14],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[42, 19, 38, 28, 9],⟨areaIndex (2,3,7),true,(22843/200000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 18, 39, 19, 9],⟨areaIndex (3,5,7),true,(54673/500000)⟩⟩, .regular ⟨.polynomial 3,[47, 27, 43, 32, 8],⟨areaIndex (0,4,7),true,(98547/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 28, 33, 29, 9],⟨areaIndex (4,5,7),true,(149059/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 22, 43, 27, 7],⟨areaIndex (0,5,8),true,(25359/250000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 18, 28, 3, 6],⟨areaIndex (3,5,8),true,(115279/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 19, 29, 2, 7],⟨areaIndex (4,5,8),true,(60489/500000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 45, 32, 53, 37, 49, 17],⟨areaIndex (1,2,7),true,(125773/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 44, 21, 49, 31, 5, 15],⟨areaIndex (2,7,8),true,(30823/250000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 38, 26, 35, 3, 34, 9],⟨areaIndex (3,5,7),true,(24807/200000)⟩⟩, .regular ⟨.polynomial 11,[19, 48, 0],⟨areaIndex (0,5,7),false,(331551/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(331551/500000)⟩, ⟨areaIndex (3,5,7),true,(24807/200000)⟩, ⟨areaIndex (2,7,8),true,(30823/250000)⟩,
   ⟨areaIndex (1,2,7),true,(125773/1000000)⟩, ⟨areaIndex (4,5,8),true,(60489/500000)⟩, ⟨areaIndex (3,5,8),true,(115279/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25359/250000)⟩, ⟨areaIndex (4,5,7),true,(149059/1000000)⟩, ⟨areaIndex (0,4,7),true,(98547/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(54673/500000)⟩, ⟨areaIndex (2,3,7),true,(22843/200000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 46, 24],⟨areaIndex (0,5,7),true,(71859/250000)⟩⟩, .regular ⟨.polynomial 13,[4, 42, 37],⟨areaIndex (1,2,4),true,(311773/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 4, 30],⟨areaIndex (2,3,8),true,(330507/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 5, 28],⟨areaIndex (2,4,8),true,(77323/250000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 6, 28],⟨areaIndex (2,5,7),true,(77323/250000)⟩⟩, .regular ⟨.polynomial 17,[42],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 18 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 22] ⟨areaIndex (1,2,3),true,(127321/1000000)⟩, .regular ⟨.polynomial 19,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[30, 41, 17, 58, 67, 2, 7],⟨areaIndex (1,2,7),true,(131703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[30, 11, 9, 59, 67, 53],⟨areaIndex (1,3,7),true,(96333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[31, 12, 10, 60, 64, 50],⟨areaIndex (2,3,7),true,(127859/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(127859/1000000)⟩, ⟨areaIndex (1,3,7),true,(96333/1000000)⟩, ⟨areaIndex (1,2,7),true,(131703/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(127321/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(77323/250000)⟩, ⟨areaIndex (2,4,8),true,(77323/250000)⟩,
   ⟨areaIndex (2,3,8),true,(330507/1000000)⟩, ⟨areaIndex (1,2,4),true,(311773/1000000)⟩, ⟨areaIndex (0,5,7),true,(71859/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[12, 36, 58, 18, 62, 13],⟨areaIndex (3,5,8),true,(116307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[29, 45, 54, 2, 67, 61, 60],⟨areaIndex (0,7,8),true,(121581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[6, 1, 48, 11, 67, 34],⟨areaIndex (0,3,8),false,(313707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 2, 49, 12, 7],⟨areaIndex (2,3,8),false,(697693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 3, 50, 13, 56, 29],⟨areaIndex (2,4,8),false,(133199/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[1, 45, 19, 5, 70, 2],⟨areaIndex (0,3,7),false,(76267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[2, 46, 20, 6, 55, 51, 22],⟨areaIndex (4,5,7),true,(89119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[32, 0, 14, 55, 32],⟨areaIndex (2,5,7),false,(610339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[33, 24, 54, 16, 78, 76, 75],⟨areaIndex (0,1,8),true,(20247/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[4, 46, 23, 57, 59, 52, 48],⟨areaIndex (3,7,9),true,(118973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[2, 46, 24, 56, 75, 42, 4],⟨areaIndex (0,3,8),false,(305533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 47, 25, 57, 62, 24],⟨areaIndex (3,5,8),true,(124647/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(124647/1000000)⟩, ⟨areaIndex (0,3,8),false,(305533/500000)⟩, ⟨areaIndex (3,7,9),true,(118973/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(20247/200000)⟩, ⟨areaIndex (2,5,7),false,(610339/1000000)⟩, ⟨areaIndex (4,5,7),true,(89119/500000)⟩,
   ⟨areaIndex (0,3,7),false,(76267/200000)⟩, ⟨areaIndex (2,4,8),false,(133199/200000)⟩, ⟨areaIndex (2,3,8),false,(697693/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(313707/500000)⟩, ⟨areaIndex (0,7,8),true,(121581/1000000)⟩, ⟨areaIndex (3,5,8),true,(116307/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 48, 26, 58, 61, 5],⟨areaIndex (4,5,8),true,(66453/500000)⟩⟩, .regular ⟨.polynomial 20,[74, 11, 53],⟨areaIndex (0,3,8),true,(307581/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 67, 62],⟨areaIndex (1,2,4),true,(317703/1000000)⟩⟩, .regular ⟨.polynomial 0,[40, 61, 2],⟨areaIndex (2,4,8),false,(655671/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 6, 51],⟨areaIndex (3,8,9),true,(304973/1000000)⟩⟩, .regular ⟨.polynomial 23,[87, 66, 80, 2, 51],⟨areaIndex (1,2,5),true,(96189/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 68, 74, 70, 24],⟨areaIndex (1,2,3),true,(33137/250000)⟩⟩, .regular ⟨.polynomial 25,[4, 26, 1, 67, 44],⟨areaIndex (1,2,7),true,(131757/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[82, 60, 81, 8, 9],⟨areaIndex (3,5,7),true,(7787/62500)⟩⟩, .regular ⟨.polynomial 5,[84, 9, 83, 67, 25],⟨areaIndex (0,5,8),true,(58301/500000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 58, 68, 1, 14],⟨areaIndex (3,5,8),true,(31183/250000)⟩⟩, .regular ⟨.polynomial 9,[30, 82, 59, 87, 69, 43, 53],⟨areaIndex (2,7,8),true,(126923/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(126923/1000000)⟩, ⟨areaIndex (3,5,8),true,(31183/250000)⟩, ⟨areaIndex (0,5,8),true,(58301/500000)⟩,
   ⟨areaIndex (3,5,7),true,(7787/62500)⟩, ⟨areaIndex (1,2,7),true,(131757/1000000)⟩, ⟨areaIndex (1,2,3),true,(33137/250000)⟩,
   ⟨areaIndex (1,2,5),true,(96189/500000)⟩, ⟨areaIndex (3,8,9),true,(304973/1000000)⟩, ⟨areaIndex (2,4,8),false,(655671/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(317703/1000000)⟩, ⟨areaIndex (0,3,8),true,(307581/1000000)⟩, ⟨areaIndex (4,5,8),true,(66453/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[60, 76, 64, 73, 1, 72, 8],⟨areaIndex (3,5,7),true,(5317/40000)⟩⟩, .regular ⟨.polynomial 26,[94, 18, 87, 78, 92, 69, 52],⟨areaIndex (0,4,7),true,(103297/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[78, 62, 71, 2, 75, 66, 30],⟨areaIndex (4,7,8),true,(24079/250000)⟩⟩, .regular ⟨.polynomial 28,[86, 5, 14],⟨areaIndex (0,4,5),true,(85627/250000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 26, 64],⟨areaIndex (0,5,7),true,(331183/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 82, 77],⟨areaIndex (1,2,4),true,(317757/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 76, 7],⟨areaIndex (2,3,8),false,(172317/250000)⟩⟩, .regular ⟨.polynomial 16,[77, 7, 67],⟨areaIndex (2,5,7),true,(312923/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(85627/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[66, 77, 7, 94, 103, 14, 3],⟨areaIndex (1,2,7),true,(133757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[66, 9, 5, 95, 103, 89],⟨areaIndex (1,3,7),true,(97981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[67, 10, 6, 96, 100, 86],⟨areaIndex (2,3,7),true,(131767/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(131767/1000000)⟩, ⟨areaIndex (1,3,7),true,(97981/1000000)⟩, ⟨areaIndex (1,2,7),true,(133757/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(85627/250000)⟩, ⟨areaIndex (2,5,7),true,(312923/1000000)⟩, ⟨areaIndex (2,3,8),false,(172317/250000)⟩,
   ⟨areaIndex (1,2,4),true,(317757/1000000)⟩, ⟨areaIndex (0,5,7),true,(331183/1000000)⟩, ⟨areaIndex (0,4,5),true,(85627/250000)⟩,
   ⟨areaIndex (4,7,8),true,(24079/250000)⟩, ⟨areaIndex (0,4,7),true,(103297/1000000)⟩, ⟨areaIndex (3,5,7),true,(5317/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[64, 80, 89, 1, 27, 22, 95],⟨areaIndex (0,7,8),true,(63619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 77, 13, 1, 86, 82, 24],⟨areaIndex (4,5,7),true,(181719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[63, 0, 6, 86, 63],⟨areaIndex (2,5,7),false,(303429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[23, 12, 15, 87, 89, 82, 22],⟨areaIndex (3,7,9),true,(61533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 76, 16, 86, 91, 15],⟨areaIndex (3,5,8),true,(31681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 77, 17, 87, 90, 3],⟨areaIndex (4,5,8),true,(67101/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 78],⟨areaIndex (2,4,5),true,(348083/500000)⟩⟩, .regular ⟨.polynomial 20,[104, 6, 83],⟨areaIndex (0,3,8),true,(156619/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 97, 92],⟨areaIndex (1,2,4),true,(319757/1000000)⟩⟩, .regular ⟨.polynomial 32,[49, 91, 4],⟨areaIndex (2,3,8),false,(171819/250000)⟩⟩,
   .regular ⟨.polynomial 0,[71, 92, 4],⟨areaIndex (2,4,8),false,(1047/1600)⟩⟩, .regular ⟨.polynomial 22,[87, 7, 82],⟨areaIndex (3,8,9),true,(154533/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(154533/500000)⟩, ⟨areaIndex (2,4,8),false,(1047/1600)⟩, ⟨areaIndex (2,3,8),false,(171819/250000)⟩,
   ⟨areaIndex (1,2,4),true,(319757/1000000)⟩, ⟨areaIndex (0,3,8),true,(156619/500000)⟩, ⟨areaIndex (2,4,5),true,(348083/500000)⟩,
   ⟨areaIndex (4,5,8),true,(67101/500000)⟩, ⟨areaIndex (3,5,8),true,(31681/250000)⟩, ⟨areaIndex (3,7,9),true,(61533/500000)⟩,
   ⟨areaIndex (2,5,7),false,(303429/500000)⟩, ⟨areaIndex (4,5,7),true,(181719/1000000)⟩, ⟨areaIndex (0,7,8),true,(63619/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[118, 5, 15, 3, 82],⟨areaIndex (1,2,5),true,(197671/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 17, 0, 97, 74],⟨areaIndex (1,2,7),true,(134353/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 9, 112, 96, 54],⟨areaIndex (0,5,8),true,(59507/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 87, 97, 13, 12],⟨areaIndex (4,5,8),true,(67267/500000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 111, 88, 116, 98, 26, 82],⟨areaIndex (2,7,8),true,(15991/125000)⟩⟩, .regular ⟨.polynomial 10,[89, 105, 93, 10, 12, 101, 6],⟨areaIndex (3,5,7),true,(133779/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[123, 16, 116, 107, 121, 98, 81],⟨areaIndex (0,4,7),true,(103871/1000000)⟩⟩, .regular ⟨.polynomial 27,[107, 91, 100, 2, 12, 95, 59],⟨areaIndex (4,7,8),true,(96641/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[115, 5, 4],⟨areaIndex (0,4,5),true,(86637/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 20, 93],⟨areaIndex (0,5,7),true,(84813/250000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 111, 106],⟨areaIndex (1,2,4),true,(320353/1000000)⟩⟩, .regular ⟨.polynomial 33,[84, 105, 7],⟨areaIndex (2,4,8),false,(654043/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(654043/1000000)⟩, ⟨areaIndex (1,2,4),true,(320353/1000000)⟩, ⟨areaIndex (0,5,7),true,(84813/250000)⟩,
   ⟨areaIndex (0,4,5),true,(86637/250000)⟩, ⟨areaIndex (4,7,8),true,(96641/1000000)⟩, ⟨areaIndex (0,4,7),true,(103871/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(133779/1000000)⟩, ⟨areaIndex (2,7,8),true,(15991/125000)⟩, ⟨areaIndex (4,5,8),true,(67267/500000)⟩,
   ⟨areaIndex (0,5,8),true,(59507/500000)⟩, ⟨areaIndex (1,2,7),true,(134353/1000000)⟩, ⟨areaIndex (1,2,5),true,(197671/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[106, 7, 96],⟨areaIndex (2,5,7),true,(39241/125000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(86637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[94, 8, 4, 123, 131, 117],⟨areaIndex (1,3,7),true,(4907/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[95, 9, 5, 124, 128, 114],⟨areaIndex (2,3,7),true,(66071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[92, 108, 117, 1, 55, 20, 123],⟨areaIndex (0,7,8),true,(128107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 105, 12, 1, 22, 110, 13],⟨areaIndex (4,5,7),true,(45651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[91, 0, 5, 114, 7, 17],⟨areaIndex (1,2,7),true,(134929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[92, 1, 6, 115, 92],⟨areaIndex (2,5,7),false,(605973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 12, 15, 116, 118, 111, 20],⟨areaIndex (3,7,9),true,(61861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 105, 16, 115, 120, 15],⟨areaIndex (3,5,8),true,(127041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 106, 17, 116, 27, 4],⟨areaIndex (4,5,8),true,(67433/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 107],⟨areaIndex (2,4,5),true,(696491/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(696491/1000000)⟩, ⟨areaIndex (4,5,8),true,(67433/500000)⟩, ⟨areaIndex (3,5,8),true,(127041/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(61861/500000)⟩, ⟨areaIndex (2,5,7),false,(605973/1000000)⟩, ⟨areaIndex (1,2,7),true,(134929/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(45651/250000)⟩, ⟨areaIndex (0,7,8),true,(128107/1000000)⟩, ⟨areaIndex (2,3,7),true,(66071/500000)⟩,
   ⟨areaIndex (1,3,7),true,(4907/50000)⟩, ⟨areaIndex (0,2,5),true,(86637/250000)⟩, ⟨areaIndex (2,5,7),true,(39241/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[133, 7, 112],⟨areaIndex (0,3,8),true,(314107/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 126, 121],⟨areaIndex (1,2,4),true,(320929/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[78, 120, 4],⟨areaIndex (2,3,8),false,(686959/1000000)⟩⟩, .regular ⟨.polynomial 0,[100, 121, 4],⟨areaIndex (2,4,8),false,(653711/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[116, 7, 111],⟨areaIndex (3,8,9),true,(154861/500000)⟩⟩, .regular ⟨.polynomial 23,[147, 5, 15, 3, 111],⟨areaIndex (1,2,5),true,(199631/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 17, 0, 126, 103],⟨areaIndex (1,2,7),true,(135341/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 9, 141, 125, 83],⟨areaIndex (0,5,8),true,(119699/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 116, 126, 14, 12],⟨areaIndex (4,5,8),true,(33729/250000)⟩⟩, .regular ⟨.polynomial 9,[20, 140, 117, 145, 127, 26, 111],⟨areaIndex (2,7,8),true,(128117/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[118, 134, 122, 10, 12, 130, 6],⟨areaIndex (3,5,7),true,(67003/500000)⟩⟩, .regular ⟨.polynomial 26,[152, 17, 145, 136, 150, 127, 110],⟨areaIndex (0,4,7),true,(104017/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(104017/1000000)⟩, ⟨areaIndex (3,5,7),true,(67003/500000)⟩, ⟨areaIndex (2,7,8),true,(128117/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(33729/250000)⟩, ⟨areaIndex (0,5,8),true,(119699/1000000)⟩, ⟨areaIndex (1,2,7),true,(135341/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(199631/1000000)⟩, ⟨areaIndex (3,8,9),true,(154861/500000)⟩, ⟨areaIndex (2,4,8),false,(653711/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(686959/1000000)⟩, ⟨areaIndex (1,2,4),true,(320929/1000000)⟩, ⟨areaIndex (0,3,8),true,(314107/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[136, 120, 129, 2, 12, 124, 88],⟨areaIndex (4,7,8),true,(48347/500000)⟩⟩, .regular ⟨.polynomial 28,[144, 5, 4],⟨areaIndex (0,4,5),true,(69523/200000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 21, 122],⟨areaIndex (0,5,7),true,(170403/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 140, 135],⟨areaIndex (1,2,4),true,(321341/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[113, 134, 7],⟨areaIndex (2,4,8),false,(653661/1000000)⟩⟩, .regular ⟨.polynomial 16,[135, 7, 125],⟨areaIndex (2,5,7),true,(314117/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(69523/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[123, 8, 4, 152, 160, 146],⟨areaIndex (1,3,7),true,(49091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[124, 9, 5, 153, 157, 143],⟨areaIndex (2,3,7),true,(66121/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[121, 137, 146, 1, 84, 20, 152],⟨areaIndex (0,7,8),true,(1603/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 134, 12, 1, 22, 139, 13],⟨areaIndex (4,5,7),true,(182769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[120, 0, 5, 143, 7, 17],⟨areaIndex (1,2,7),true,(135557/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(135557/1000000)⟩, ⟨areaIndex (4,5,7),true,(182769/1000000)⟩, ⟨areaIndex (0,7,8),true,(1603/12500)⟩,
   ⟨areaIndex (2,3,7),true,(66121/500000)⟩, ⟨areaIndex (1,3,7),true,(49091/500000)⟩, ⟨areaIndex (0,2,5),true,(69523/200000)⟩,
   ⟨areaIndex (2,5,7),true,(314117/1000000)⟩, ⟨areaIndex (2,4,8),false,(653661/1000000)⟩, ⟨areaIndex (1,2,4),true,(321341/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(170403/500000)⟩, ⟨areaIndex (0,4,5),true,(69523/200000)⟩, ⟨areaIndex (4,7,8),true,(48347/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[121, 1, 6, 144, 121],⟨areaIndex (2,5,7),false,(37863/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 12, 15, 145, 147, 140, 20],⟨areaIndex (3,7,9),true,(61917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 134, 16, 144, 149, 15],⟨areaIndex (3,5,8),true,(12711/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 135, 17, 145, 27, 4],⟨areaIndex (4,5,8),true,(67489/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 136],⟨areaIndex (2,4,5),true,(21767/31250)⟩⟩, .regular ⟨.polynomial 20,[162, 7, 141],⟨areaIndex (0,3,8),true,(982/3125)⟩⟩,
   .regular ⟨.polynomial 21,[6, 155, 150],⟨areaIndex (1,2,4),true,(321557/1000000)⟩⟩, .regular ⟨.polynomial 32,[107, 149, 4],⟨areaIndex (2,3,8),false,(68689/100000)⟩⟩,
   .regular ⟨.polynomial 0,[129, 150, 4],⟨areaIndex (2,4,8),false,(653599/1000000)⟩⟩, .regular ⟨.polynomial 22,[145, 7, 140],⟨areaIndex (3,8,9),true,(154917/500000)⟩⟩,
   .regular ⟨.polynomial 23,[176, 5, 15, 3, 140],⟨areaIndex (1,2,5),true,(200273/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 17, 0, 155, 132],⟨areaIndex (1,2,7),true,(67851/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(67851/500000)⟩, ⟨areaIndex (1,2,5),true,(200273/1000000)⟩, ⟨areaIndex (3,8,9),true,(154917/500000)⟩,
   ⟨areaIndex (2,4,8),false,(653599/1000000)⟩, ⟨areaIndex (2,3,8),false,(68689/100000)⟩, ⟨areaIndex (1,2,4),true,(321557/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(982/3125)⟩, ⟨areaIndex (2,4,5),true,(21767/31250)⟩, ⟨areaIndex (4,5,8),true,(67489/500000)⟩,
   ⟨areaIndex (3,5,8),true,(12711/100000)⟩, ⟨areaIndex (3,7,9),true,(61917/500000)⟩, ⟨areaIndex (2,5,7),false,(37863/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[17, 9, 170, 154, 112],⟨areaIndex (0,5,8),true,(959/8000)⟩⟩, .regular ⟨.polynomial 7,[8, 145, 155, 14, 12],⟨areaIndex (4,5,8),true,(67493/500000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 169, 146, 174, 156, 26, 140],⟨areaIndex (2,7,8),true,(128157/1000000)⟩⟩, .regular ⟨.polynomial 10,[147, 163, 151, 10, 12, 159, 6],⟨areaIndex (3,5,7),true,(134047/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[181, 17, 174, 165, 179, 156, 139],⟨areaIndex (0,4,7),true,(26011/250000)⟩⟩, .regular ⟨.polynomial 27,[165, 149, 158, 2, 12, 153, 117],⟨areaIndex (4,7,8),true,(1511/15625)⟩⟩,
   .regular ⟨.polynomial 28,[173, 5, 4],⟨areaIndex (0,4,5),true,(347861/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 21, 151],⟨areaIndex (0,5,7),true,(68223/200000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 169, 164],⟨areaIndex (1,2,4),true,(160851/500000)⟩⟩, .regular ⟨.polynomial 33,[142, 163, 7],⟨areaIndex (2,4,8),false,(653591/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[164, 7, 154],⟨areaIndex (2,5,7),true,(314157/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(347861/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(347861/1000000)⟩, ⟨areaIndex (2,5,7),true,(314157/1000000)⟩, ⟨areaIndex (2,4,8),false,(653591/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(160851/500000)⟩, ⟨areaIndex (0,5,7),true,(68223/200000)⟩, ⟨areaIndex (0,4,5),true,(347861/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1511/15625)⟩, ⟨areaIndex (0,4,7),true,(26011/250000)⟩, ⟨areaIndex (3,5,7),true,(134047/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(128157/1000000)⟩, ⟨areaIndex (4,5,8),true,(67493/500000)⟩, ⟨areaIndex (0,5,8),true,(959/8000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[152, 8, 4, 181, 189, 175],⟨areaIndex (1,3,7),true,(98189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[153, 9, 5, 182, 186, 172],⟨areaIndex (2,3,7),true,(6613/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[150, 166, 175, 1, 113, 20, 181],⟨areaIndex (0,7,8),true,(128261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 163, 12, 1, 22, 168, 13],⟨areaIndex (4,5,7),true,(182799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[149, 0, 5, 172, 7, 17],⟨areaIndex (1,2,7),true,(16971/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[150, 1, 6, 173, 150],⟨areaIndex (2,5,7),false,(302889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 12, 15, 174, 176, 169, 20],⟨areaIndex (3,7,9),true,(123853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 163, 16, 173, 178, 15],⟨areaIndex (3,5,8),true,(127123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 164, 17, 174, 27, 4],⟨areaIndex (4,5,8),true,(67499/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 165],⟨areaIndex (2,4,5),true,(348277/500000)⟩⟩,
   .regular ⟨.polynomial 20,[191, 7, 170],⟨areaIndex (0,3,8),true,(314261/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 184, 179],⟨areaIndex (1,2,4),true,(40221/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(40221/125000)⟩, ⟨areaIndex (0,3,8),true,(314261/1000000)⟩, ⟨areaIndex (2,4,5),true,(348277/500000)⟩,
   ⟨areaIndex (4,5,8),true,(67499/500000)⟩, ⟨areaIndex (3,5,8),true,(127123/1000000)⟩, ⟨areaIndex (3,7,9),true,(123853/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(302889/500000)⟩, ⟨areaIndex (1,2,7),true,(16971/125000)⟩, ⟨areaIndex (4,5,7),true,(182799/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128261/1000000)⟩, ⟨areaIndex (2,3,7),true,(6613/50000)⟩, ⟨areaIndex (1,3,7),true,(98189/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[136, 178, 4],⟨areaIndex (2,3,8),false,(686877/1000000)⟩⟩, .regular ⟨.polynomial 0,[158, 179, 4],⟨areaIndex (2,4,8),false,(653579/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[174, 7, 169],⟨areaIndex (3,8,9),true,(309853/1000000)⟩⟩, .regular ⟨.polynomial 23,[205, 5, 15, 3, 169],⟨areaIndex (1,2,5),true,(200447/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 17, 0, 184, 161],⟨areaIndex (1,2,7),true,(13581/100000)⟩⟩, .regular ⟨.polynomial 5,[17, 9, 199, 183, 141],⟨areaIndex (0,5,8),true,(23983/200000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 174, 184, 14, 12],⟨areaIndex (4,5,8),true,(134999/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 198, 175, 203, 185, 26, 169],⟨areaIndex (2,7,8),true,(25633/200000)⟩⟩,
   .regular ⟨.polynomial 10,[176, 192, 180, 10, 12, 188, 6],⟨areaIndex (3,5,7),true,(67027/500000)⟩⟩, .regular ⟨.polynomial 26,[210, 17, 203, 194, 208, 185, 168],⟨areaIndex (0,4,7),true,(104049/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[194, 178, 187, 2, 12, 182, 146],⟨areaIndex (4,7,8),true,(19341/200000)⟩⟩, .regular ⟨.polynomial 28,[202, 5, 4],⟨areaIndex (0,4,5),true,(173957/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(173957/500000)⟩, ⟨areaIndex (4,7,8),true,(19341/200000)⟩, ⟨areaIndex (0,4,7),true,(104049/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(67027/500000)⟩, ⟨areaIndex (2,7,8),true,(25633/200000)⟩, ⟨areaIndex (4,5,8),true,(134999/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23983/200000)⟩, ⟨areaIndex (1,2,7),true,(13581/100000)⟩, ⟨areaIndex (1,2,5),true,(200447/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(309853/1000000)⟩, ⟨areaIndex (2,4,8),false,(653579/1000000)⟩, ⟨areaIndex (2,3,8),false,(686877/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[6, 21, 180],⟨areaIndex (0,5,7),true,(42647/125000)⟩⟩, .regular ⟨.polynomial 13,[8, 198, 193],⟨areaIndex (1,2,4),true,(32181/100000)⟩⟩,
   .regular ⟨.polynomial 33,[171, 192, 7],⟨areaIndex (2,4,8),false,(326789/500000)⟩⟩, .regular ⟨.polynomial 16,[193, 7, 183],⟨areaIndex (2,5,7),true,(62833/200000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(173957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[181, 8, 4, 210, 218, 204],⟨areaIndex (1,3,7),true,(98191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[182, 9, 5, 211, 215, 201],⟨areaIndex (2,3,7),true,(132263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[179, 195, 204, 1, 142, 20, 210],⟨areaIndex (0,7,8),true,(16033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[19, 192, 12, 1, 22, 197, 13],⟨areaIndex (4,5,7),true,(36561/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[178, 0, 5, 201, 7, 17],⟨areaIndex (1,2,7),true,(33957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[179, 1, 6, 202, 179],⟨areaIndex (2,5,7),false,(151443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 12, 15, 203, 205, 198, 20],⟨areaIndex (3,7,9),true,(7741/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(7741/62500)⟩, ⟨areaIndex (2,5,7),false,(151443/250000)⟩, ⟨areaIndex (1,2,7),true,(33957/250000)⟩,
   ⟨areaIndex (4,5,7),true,(36561/200000)⟩, ⟨areaIndex (0,7,8),true,(16033/125000)⟩, ⟨areaIndex (2,3,7),true,(132263/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(98191/1000000)⟩, ⟨areaIndex (0,2,5),true,(173957/500000)⟩, ⟨areaIndex (2,5,7),true,(62833/200000)⟩,
   ⟨areaIndex (2,4,8),false,(326789/500000)⟩, ⟨areaIndex (1,2,4),true,(32181/100000)⟩, ⟨areaIndex (0,5,7),true,(42647/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 192, 16, 202, 207, 15],⟨areaIndex (3,5,8),true,(1017/8000)⟩⟩, .regular ⟨.polynomial 31,[14, 193],⟨areaIndex (2,4,5),true,(139311/200000)⟩⟩,
   .regular ⟨.polynomial 20,[219, 6, 198],⟨areaIndex (0,3,8),true,(39283/125000)⟩⟩, .regular ⟨.polynomial 21,[5, 212, 207],⟨areaIndex (1,2,4),true,(80457/250000)⟩⟩,
   .regular ⟨.polynomial 32,[164, 206, 3],⟨areaIndex (2,3,8),false,(1099/1600)⟩⟩, .regular ⟨.polynomial 22,[201, 5, 196],⟨areaIndex (3,8,9),true,(9683/31250)⟩⟩,
   .regular ⟨.polynomial 23,[232, 4, 13, 2, 196],⟨areaIndex (1,2,5),true,(20049/100000)⟩⟩, .regular ⟨.polynomial 25,[3, 15, 0, 211, 188],⟨areaIndex (1,2,7),true,(135839/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 7, 226, 210, 168],⟨areaIndex (0,5,8),true,(119923/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 201, 211, 12, 10],⟨areaIndex (4,5,8),true,(67501/500000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 225, 202, 230, 212, 24, 196],⟨areaIndex (2,7,8),true,(128167/1000000)⟩⟩, .regular ⟨.polynomial 27,[219, 203, 212, 0, 9, 207, 171],⟨areaIndex (4,7,8),true,(48353/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(48353/500000)⟩, ⟨areaIndex (2,7,8),true,(128167/1000000)⟩, ⟨areaIndex (4,5,8),true,(67501/500000)⟩,
   ⟨areaIndex (0,5,8),true,(119923/1000000)⟩, ⟨areaIndex (1,2,7),true,(135839/1000000)⟩, ⟨areaIndex (1,2,5),true,(20049/100000)⟩,
   ⟨areaIndex (3,8,9),true,(9683/31250)⟩, ⟨areaIndex (2,3,8),false,(1099/1600)⟩, ⟨areaIndex (1,2,4),true,(80457/250000)⟩,
   ⟨areaIndex (0,3,8),true,(39283/125000)⟩, ⟨areaIndex (2,4,5),true,(139311/200000)⟩, ⟨areaIndex (3,5,8),true,(1017/8000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[227, 3, 2],⟨areaIndex (0,4,5),true,(13917/40000)⟩⟩, .regular ⟨.polynomial 13,[5, 222, 217],⟨areaIndex (1,2,4),true,(321839/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 3, 210],⟨areaIndex (2,3,8),true,(35343/100000)⟩⟩, .regular ⟨.polynomial 33,[196, 217, 5],⟨areaIndex (2,4,8),false,(26143/40000)⟩⟩,
   .regular ⟨.polynomial 16,[218, 5, 208],⟨areaIndex (2,5,7),true,(314167/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(13917/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[202, 218, 227, 24, 165, 15, 233],⟨areaIndex (0,7,8),true,(25653/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[179, 18, 221, 4, 1, 237],⟨areaIndex (0,5,8),true,(29981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 216, 9, 25, 18, 221, 10],⟨areaIndex (4,5,7),true,(91403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[202, 0, 4, 225, 7, 14],⟨areaIndex (1,2,7),true,(135843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[6, 10, 11, 226, 228, 221, 16],⟨areaIndex (3,7,9),true,(123857/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 215],⟨areaIndex (2,4,5),true,(174139/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(174139/250000)⟩, ⟨areaIndex (3,7,9),true,(123857/1000000)⟩, ⟨areaIndex (1,2,7),true,(135843/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(91403/500000)⟩, ⟨areaIndex (0,5,8),true,(29981/250000)⟩, ⟨areaIndex (0,7,8),true,(25653/200000)⟩,
   ⟨areaIndex (0,2,5),true,(13917/40000)⟩, ⟨areaIndex (2,5,7),true,(314167/1000000)⟩, ⟨areaIndex (2,4,8),false,(26143/40000)⟩,
   ⟨areaIndex (2,3,8),true,(35343/100000)⟩, ⟨areaIndex (1,2,4),true,(321839/1000000)⟩, ⟨areaIndex (0,4,5),true,(13917/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[241, 5, 220],⟨areaIndex (0,3,8),true,(62853/200000)⟩⟩, .regular ⟨.polynomial 34,[240, 5, 15],⟨areaIndex (0,4,5),true,(173963/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 235, 230],⟨areaIndex (1,2,4),true,(321843/1000000)⟩⟩, .regular ⟨.polynomial 22,[223, 4, 218],⟨areaIndex (3,8,9),true,(309857/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[254, 4, 10, 1, 218],⟨areaIndex (1,2,5),true,(401/2000)⟩⟩, .regular ⟨.polynomial 25,[2, 12, 0, 233, 210],⟨areaIndex (1,2,7),true,(67923/500000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 239, 234],⟨areaIndex (1,2,4),true,(160923/500000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(173963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[192, 31, 234, 17, 0, 250],⟨areaIndex (0,5,8),true,(4797/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[214, 12, 16, 237, 2, 4],⟨areaIndex (1,2,7),true,(135847/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[249, 1, 24],⟨areaIndex (0,4,5),true,(347927/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 244, 239],⟨areaIndex (1,2,4),true,(321847/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(321847/1000000)⟩, ⟨areaIndex (0,4,5),true,(347927/1000000)⟩, ⟨areaIndex (1,2,7),true,(135847/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4797/40000)⟩, ⟨areaIndex (0,2,5),true,(173963/500000)⟩, ⟨areaIndex (1,2,4),true,(160923/500000)⟩,
   ⟨areaIndex (1,2,7),true,(67923/500000)⟩, ⟨areaIndex (1,2,5),true,(401/2000)⟩, ⟨areaIndex (3,8,9),true,(309857/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(321843/1000000)⟩, ⟨areaIndex (0,4,5),true,(173963/500000)⟩, ⟨areaIndex (0,3,8),true,(62853/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[1],⟨areaIndex (0,2,5),true,(347927/1000000)⟩⟩, .regular ⟨.polynomial 23,[263, 13, 0, 1, 227],⟨areaIndex (1,2,5),true,(200503/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 21, 0, 242, 219],⟨areaIndex (1,2,7),true,(16981/125000)⟩⟩, .regular ⟨.polynomial 13,[0, 248, 243],⟨areaIndex (1,2,4),true,(40231/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(40231/125000)⟩, ⟨areaIndex (1,2,7),true,(16981/125000)⟩, ⟨areaIndex (1,2,5),true,(200503/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(347927/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(62853/200000)⟩,
   ⟨areaIndex (0,5,8),true,(4797/40000)⟩, ⟨areaIndex (0,7,8),true,(25653/200000)⟩, ⟨areaIndex (1,2,4),true,(40231/125000)⟩,
   ⟨areaIndex (2,4,5),true,(174139/250000)⟩, ⟨areaIndex (2,5,7),true,(314167/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(309857/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmStage1
