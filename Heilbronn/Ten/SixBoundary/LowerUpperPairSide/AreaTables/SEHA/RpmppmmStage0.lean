module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(559729/1000000)), ((4089/6250),(881577/1000000)), ((532281/1000000),(907/1000)), ((4089/6250),(881577/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((102487/250000),(788577/1000000)), ((95483/250000),(24503/31250)), ((136257/1000000),(537179/1000000)), ((245161/500000),(844767/1000000)), ((802469/1000000),(1)), ((119863/1000000),(548263/1000000))]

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
   Bracket.fact (5,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(2022887397/3125000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(5869723/6250000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(120464983771/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,8),false,(334354580287/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(476809881/781250000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(110427095867/200000000000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(2076651807/6250000000)⟩, ⟨areaIndex (0,2,4),true,(4089/6250)⟩, ⟨areaIndex (0,2,3),true,(304440119/781250000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(34289049867/200000000000)⟩,
   ⟨areaIndex (0,1,3),true,(16345352051/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (2022887397/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (5869723/6250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (120464983771/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (334354580287/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (476809881/781250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (110427095867/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 5]), ((1),[0, 2])] (2076651807/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4089/6250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (304440119/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (34289049867/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (16345352051/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation22 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 7 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 2 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (2,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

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
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 13],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[39, 17, 35, 25, 9],⟨areaIndex (2,3,7),true,(114507/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 16, 36, 17, 9],⟨areaIndex (3,5,7),true,(109451/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 24, 40, 29, 8],⟨areaIndex (0,4,7),true,(98969/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 25, 30, 26, 9],⟨areaIndex (4,5,7),true,(74683/500000)⟩⟩, .regular ⟨.polynomial 5,[41, 20, 40, 24, 7],⟨areaIndex (0,5,8),true,(813/8000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 17, 25, 3, 6],⟨areaIndex (3,5,8),true,(11543/100000)⟩⟩, .regular ⟨.polynomial 7,[29, 18, 26, 2, 7],⟨areaIndex (4,5,8),true,(24233/200000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 42, 29, 50, 34, 46, 17],⟨areaIndex (1,2,7),true,(317/2500)⟩⟩, .regular ⟨.polynomial 9,[29, 41, 20, 46, 28, 5, 15],⟨areaIndex (2,7,8),true,(3093/25000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 35, 24, 32, 3, 31, 9],⟨areaIndex (3,5,7),true,(24811/200000)⟩⟩, .regular ⟨.polynomial 11,[19, 45, 0],⟨areaIndex (0,5,7),false,(331541/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(331541/500000)⟩, ⟨areaIndex (3,5,7),true,(24811/200000)⟩, ⟨areaIndex (2,7,8),true,(3093/25000)⟩,
   ⟨areaIndex (1,2,7),true,(317/2500)⟩, ⟨areaIndex (4,5,8),true,(24233/200000)⟩, ⟨areaIndex (3,5,8),true,(11543/100000)⟩,
   ⟨areaIndex (0,5,8),true,(813/8000)⟩, ⟨areaIndex (4,5,7),true,(74683/500000)⟩, ⟨areaIndex (0,4,7),true,(98969/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(109451/1000000)⟩, ⟨areaIndex (2,3,7),true,(114507/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 43, 23],⟨areaIndex (0,5,7),true,(2301/8000)⟩⟩, .regular ⟨.polynomial 13,[4, 39, 34],⟨areaIndex (1,2,4),true,(391/1250)⟩⟩,
   .regular ⟨.polynomial 14,[12, 4, 28],⟨areaIndex (2,3,8),true,(331227/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 5, 27],⟨areaIndex (2,4,8),true,(7743/25000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 6, 27],⟨areaIndex (2,5,7),true,(7743/25000)⟩⟩, .regular ⟨.polynomial 17,[39],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 18 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 22] ⟨areaIndex (1,2,3),true,(32157/250000)⟩, .regular ⟨.polynomial 19,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[44],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[30, 38, 17, 55, 64, 2, 7],⟨areaIndex (1,2,7),true,(13227/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[30, 11, 9, 56, 64, 50],⟨areaIndex (1,3,7),true,(9637/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[31, 12, 10, 57, 61, 47],⟨areaIndex (2,3,7),true,(128257/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(128257/1000000)⟩, ⟨areaIndex (1,3,7),true,(9637/100000)⟩, ⟨areaIndex (1,2,7),true,(13227/100000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(32157/250000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(7743/25000)⟩, ⟨areaIndex (2,4,8),true,(7743/25000)⟩,
   ⟨areaIndex (2,3,8),true,(331227/1000000)⟩, ⟨areaIndex (1,2,4),true,(391/1250)⟩, ⟨areaIndex (0,5,7),true,(2301/8000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[12, 35, 55, 18, 59, 13],⟨areaIndex (3,5,8),true,(116349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[29, 42, 51, 2, 64, 58, 57],⟨areaIndex (0,7,8),true,(60859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[6, 1, 45, 11, 64, 34],⟨areaIndex (0,3,8),false,(627001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 2, 46, 12, 7],⟨areaIndex (2,3,8),false,(697651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[0, 42, 18, 4, 66, 1],⟨areaIndex (0,3,7),false,(190141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 43, 19, 5, 51, 47, 21],⟨areaIndex (4,5,7),true,(178293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[31, 0, 13, 51, 31],⟨areaIndex (2,5,7),false,(152571/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[32, 23, 50, 15, 74, 72, 71],⟨areaIndex (0,1,8),true,(4051/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[1, 43, 22, 51, 70, 40, 3],⟨areaIndex (0,3,8),false,(30523/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 44, 23, 52, 57, 22],⟨areaIndex (3,5,8),true,(124661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 45, 24, 53, 56, 4],⟨areaIndex (4,5,8),true,(132927/1000000)⟩⟩, .regular ⟨.polynomial 20,[69, 9, 49],⟨areaIndex (0,3,8),true,(153859/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(153859/500000)⟩, ⟨areaIndex (4,5,8),true,(132927/1000000)⟩, ⟨areaIndex (3,5,8),true,(124661/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(30523/50000)⟩, ⟨areaIndex (0,1,8),true,(4051/40000)⟩, ⟨areaIndex (2,5,7),false,(152571/250000)⟩,
   ⟨areaIndex (4,5,7),true,(178293/1000000)⟩, ⟨areaIndex (0,3,7),false,(190141/500000)⟩, ⟨areaIndex (2,3,8),false,(697651/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(627001/1000000)⟩, ⟨areaIndex (0,7,8),true,(60859/500000)⟩, ⟨areaIndex (3,5,8),true,(116349/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[14, 62, 57],⟨areaIndex (1,2,4),true,(31827/100000)⟩⟩, .regular ⟨.polynomial 0,[38, 56, 2],⟨areaIndex (2,4,8),false,(13113/20000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 61, 67, 63, 20],⟨areaIndex (1,2,3),true,(1659/12500)⟩⟩, .regular ⟨.polynomial 2,[74, 53, 73, 5, 6],⟨areaIndex (3,5,7),true,(62359/500000)⟩⟩,
   .regular ⟨.polynomial 5,[76, 6, 75, 59, 20],⟨areaIndex (0,5,8),true,(116827/1000000)⟩⟩, .regular ⟨.polynomial 6,[65, 52, 60, 1, 10],⟨areaIndex (3,5,8),true,(62381/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 76, 63, 84, 68, 80, 51],⟨areaIndex (1,2,7),true,(8299/62500)⟩⟩, .regular ⟨.polynomial 9,[26, 75, 54, 80, 62, 39, 49],⟨areaIndex (2,7,8),true,(63701/500000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 69, 58, 66, 2, 65, 6],⟨areaIndex (3,5,7),true,(66467/500000)⟩⟩, .regular ⟨.polynomial 23,[87, 15, 80, 71, 85, 62, 48],⟨areaIndex (0,4,7),true,(103349/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[71, 57, 64, 2, 68, 60, 26],⟨areaIndex (4,7,8),true,(19273/200000)⟩⟩, .regular ⟨.polynomial 25,[79, 6, 12],⟨areaIndex (0,4,5),true,(171377/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(171377/500000)⟩, ⟨areaIndex (4,7,8),true,(19273/200000)⟩, ⟨areaIndex (0,4,7),true,(103349/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(66467/500000)⟩, ⟨areaIndex (2,7,8),true,(63701/500000)⟩, ⟨areaIndex (1,2,7),true,(8299/62500)⟩,
   ⟨areaIndex (3,5,8),true,(62381/500000)⟩, ⟨areaIndex (0,5,8),true,(116827/1000000)⟩, ⟨areaIndex (3,5,7),true,(62359/500000)⟩,
   ⟨areaIndex (1,2,3),true,(1659/12500)⟩, ⟨areaIndex (2,4,8),false,(13113/20000)⟩, ⟨areaIndex (1,2,4),true,(31827/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[7, 22, 59],⟨areaIndex (0,5,7),true,(66309/200000)⟩⟩, .regular ⟨.polynomial 13,[6, 75, 70],⟨areaIndex (1,2,4),true,(4981/15625)⟩⟩,
   .regular ⟨.polynomial 26,[30, 69, 8],⟨areaIndex (2,3,8),false,(344619/500000)⟩⟩, .regular ⟨.polynomial 16,[70, 7, 62],⟨areaIndex (2,5,7),true,(156701/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(171377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[62, 70, 7, 87, 96, 14, 3],⟨areaIndex (1,2,7),true,(134131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[62, 9, 5, 88, 96, 82],⟨areaIndex (1,3,7),true,(98019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[63, 10, 6, 89, 93, 79],⟨areaIndex (2,3,7),true,(33047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[60, 73, 82, 1, 24, 20, 88],⟨areaIndex (0,7,8),true,(12743/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 71, 13, 1, 79, 75, 22],⟨areaIndex (4,5,7),true,(181751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[59, 0, 6, 79, 59],⟨areaIndex (2,5,7),false,(303413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 70, 15, 78, 83, 14],⟨areaIndex (3,5,8),true,(31683/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(31683/250000)⟩, ⟨areaIndex (2,5,7),false,(303413/500000)⟩, ⟨areaIndex (4,5,7),true,(181751/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12743/100000)⟩, ⟨areaIndex (2,3,7),true,(33047/250000)⟩, ⟨areaIndex (1,3,7),true,(98019/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(134131/1000000)⟩, ⟨areaIndex (0,2,5),true,(171377/500000)⟩, ⟨areaIndex (2,5,7),true,(156701/500000)⟩,
   ⟨areaIndex (2,3,8),false,(344619/500000)⟩, ⟨areaIndex (1,2,4),true,(4981/15625)⟩, ⟨areaIndex (0,5,7),true,(66309/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 71, 16, 79, 82, 2],⟨areaIndex (4,5,8),true,(67107/500000)⟩⟩, .regular ⟨.polynomial 28,[14, 72],⟨areaIndex (2,4,5),true,(139243/200000)⟩⟩,
   .regular ⟨.polynomial 20,[96, 5, 76],⟨areaIndex (0,3,8),true,(31343/100000)⟩⟩, .regular ⟨.polynomial 21,[9, 89, 84],⟨areaIndex (1,2,4),true,(320131/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[44, 83, 4],⟨areaIndex (2,3,8),false,(171817/250000)⟩⟩, .regular ⟨.polynomial 0,[66, 84, 4],⟨areaIndex (2,4,8),false,(654363/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[109, 4, 13, 2, 76],⟨areaIndex (1,2,5),true,(197911/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 15, 0, 88, 68],⟨areaIndex (1,2,7),true,(26937/200000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 8, 103, 87, 48],⟨areaIndex (0,5,8),true,(119051/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 80, 88, 11, 10],⟨areaIndex (4,5,8),true,(134553/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 102, 81, 107, 89, 24, 76],⟨areaIndex (2,7,8),true,(8023/62500)⟩⟩, .regular ⟨.polynomial 10,[82, 96, 85, 9, 11, 92, 5],⟨areaIndex (3,5,7),true,(13379/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(13379/100000)⟩, ⟨areaIndex (2,7,8),true,(8023/62500)⟩, ⟨areaIndex (4,5,8),true,(134553/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(119051/1000000)⟩, ⟨areaIndex (1,2,7),true,(26937/200000)⟩, ⟨areaIndex (1,2,5),true,(197911/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(654363/1000000)⟩, ⟨areaIndex (2,3,8),false,(171817/250000)⟩, ⟨areaIndex (1,2,4),true,(320131/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(31343/100000)⟩, ⟨areaIndex (2,4,5),true,(139243/200000)⟩, ⟨areaIndex (4,5,8),true,(67107/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[114, 14, 107, 98, 112, 89, 75],⟨areaIndex (0,4,7),true,(1299/12500)⟩⟩, .regular ⟨.polynomial 24,[98, 84, 91, 2, 11, 87, 53],⟨areaIndex (4,7,8),true,(96691/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[106, 5, 4],⟨areaIndex (0,4,5),true,(86651/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 18, 86],⟨areaIndex (0,5,7),true,(339481/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 102, 97],⟨areaIndex (1,2,4),true,(64137/200000)⟩⟩, .regular ⟨.polynomial 16,[96, 6, 88],⟨areaIndex (2,5,7),true,(4912/15625)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (0,2,5),true,(86651/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[87, 7, 3, 113, 121, 107],⟨areaIndex (1,3,7),true,(49089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[88, 8, 4, 114, 118, 104],⟨areaIndex (2,3,7),true,(132567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[85, 98, 107, 1, 49, 18, 113],⟨areaIndex (0,7,8),true,(16039/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 96, 11, 1, 20, 100, 12],⟨areaIndex (4,5,7),true,(182641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[84, 0, 5, 104, 6, 16],⟨areaIndex (1,2,7),true,(135233/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(135233/1000000)⟩, ⟨areaIndex (4,5,7),true,(182641/1000000)⟩, ⟨areaIndex (0,7,8),true,(16039/125000)⟩,
   ⟨areaIndex (2,3,7),true,(132567/1000000)⟩, ⟨areaIndex (1,3,7),true,(49089/500000)⟩, ⟨areaIndex (0,2,5),true,(86651/250000)⟩,
   ⟨areaIndex (2,5,7),true,(4912/15625)⟩, ⟨areaIndex (1,2,4),true,(64137/200000)⟩, ⟨areaIndex (0,5,7),true,(339481/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(86651/250000)⟩, ⟨areaIndex (4,7,8),true,(96691/1000000)⟩, ⟨areaIndex (0,4,7),true,(1299/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[85, 1, 6, 105, 85],⟨areaIndex (2,5,7),false,(37871/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 96, 14, 104, 109, 13],⟨areaIndex (3,5,8),true,(2541/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 97, 15, 105, 24, 3],⟨areaIndex (4,5,8),true,(16861/125000)⟩⟩, .regular ⟨.polynomial 28,[13, 98],⟨areaIndex (2,4,5),true,(696541/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[122, 6, 102],⟨areaIndex (0,3,8),true,(39289/125000)⟩⟩, .regular ⟨.polynomial 21,[5, 115, 110],⟨areaIndex (1,2,4),true,(321233/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[70, 109, 4],⟨areaIndex (2,3,8),false,(13739/20000)⟩⟩, .regular ⟨.polynomial 0,[92, 110, 4],⟨areaIndex (2,4,8),false,(653689/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[135, 4, 13, 2, 102],⟨areaIndex (1,2,5),true,(199777/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 15, 0, 114, 94],⟨areaIndex (1,2,7),true,(217/1600)⟩⟩,
   .regular ⟨.polynomial 5,[15, 8, 129, 113, 74],⟨areaIndex (0,5,8),true,(119711/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 106, 114, 12, 10],⟨areaIndex (4,5,8),true,(67469/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(67469/500000)⟩, ⟨areaIndex (0,5,8),true,(119711/1000000)⟩, ⟨areaIndex (1,2,7),true,(217/1600)⟩,
   ⟨areaIndex (1,2,5),true,(199777/1000000)⟩, ⟨areaIndex (2,4,8),false,(653689/1000000)⟩, ⟨areaIndex (2,3,8),false,(13739/20000)⟩,
   ⟨areaIndex (1,2,4),true,(321233/1000000)⟩, ⟨areaIndex (0,3,8),true,(39289/125000)⟩, ⟨areaIndex (2,4,5),true,(696541/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(16861/125000)⟩, ⟨areaIndex (3,5,8),true,(2541/20000)⟩, ⟨areaIndex (2,5,7),false,(37871/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[18, 128, 107, 133, 115, 23, 102],⟨areaIndex (2,7,8),true,(16069/125000)⟩⟩, .regular ⟨.polynomial 10,[108, 122, 111, 9, 11, 118, 5],⟨areaIndex (3,5,7),true,(134019/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[140, 15, 133, 124, 138, 115, 101],⟨areaIndex (0,4,7),true,(104067/1000000)⟩⟩, .regular ⟨.polynomial 24,[124, 110, 117, 2, 11, 113, 79],⟨areaIndex (4,7,8),true,(12093/125000)⟩⟩,
   .regular ⟨.polynomial 25,[132, 5, 4],⟨areaIndex (0,4,5),true,(347649/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 19, 112],⟨areaIndex (0,5,7),true,(341023/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 128, 123],⟨areaIndex (1,2,4),true,(2573/8000)⟩⟩, .regular ⟨.polynomial 16,[122, 6, 114],⟨areaIndex (2,5,7),true,(39319/125000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (0,2,5),true,(347649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[113, 7, 3, 139, 147, 133],⟨areaIndex (1,3,7),true,(4911/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[114, 8, 4, 140, 144, 130],⟨areaIndex (2,3,7),true,(132669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[111, 124, 133, 1, 75, 18, 139],⟨areaIndex (0,7,8),true,(2007/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2007/15625)⟩, ⟨areaIndex (2,3,7),true,(132669/1000000)⟩, ⟨areaIndex (1,3,7),true,(4911/50000)⟩,
   ⟨areaIndex (0,2,5),true,(347649/1000000)⟩, ⟨areaIndex (2,5,7),true,(39319/125000)⟩, ⟨areaIndex (1,2,4),true,(2573/8000)⟩,
   ⟨areaIndex (0,5,7),true,(341023/1000000)⟩, ⟨areaIndex (0,4,5),true,(347649/1000000)⟩, ⟨areaIndex (4,7,8),true,(12093/125000)⟩,
   ⟨areaIndex (0,4,7),true,(104067/1000000)⟩, ⟨areaIndex (3,5,7),true,(134019/1000000)⟩, ⟨areaIndex (2,7,8),true,(16069/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 122, 11, 1, 20, 126, 12],⟨areaIndex (4,5,7),true,(182807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[110, 0, 5, 130, 6, 16],⟨areaIndex (1,2,7),true,(16979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[111, 1, 6, 131, 111],⟨areaIndex (2,5,7),false,(60577/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 122, 14, 130, 135, 13],⟨areaIndex (3,5,8),true,(1589/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 123, 15, 131, 24, 3],⟨areaIndex (4,5,8),true,(27/200)⟩⟩, .regular ⟨.polynomial 28,[13, 124],⟨areaIndex (2,4,5),true,(348297/500000)⟩⟩,
   .regular ⟨.polynomial 20,[148, 6, 128],⟨areaIndex (0,3,8),true,(19653/62500)⟩⟩, .regular ⟨.polynomial 21,[5, 141, 136],⟨areaIndex (1,2,4),true,(40229/125000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 135, 4],⟨areaIndex (2,3,8),false,(4293/6250)⟩⟩, .regular ⟨.polynomial 0,[118, 136, 4],⟨areaIndex (2,4,8),false,(653577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[161, 4, 13, 2, 128],⟨areaIndex (1,2,5),true,(200399/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 15, 0, 140, 120],⟨areaIndex (1,2,7),true,(33993/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(33993/250000)⟩, ⟨areaIndex (1,2,5),true,(200399/1000000)⟩, ⟨areaIndex (2,4,8),false,(653577/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(4293/6250)⟩, ⟨areaIndex (1,2,4),true,(40229/125000)⟩, ⟨areaIndex (0,3,8),true,(19653/62500)⟩,
   ⟨areaIndex (2,4,5),true,(348297/500000)⟩, ⟨areaIndex (4,5,8),true,(27/200)⟩, ⟨areaIndex (3,5,8),true,(1589/12500)⟩,
   ⟨areaIndex (2,5,7),false,(60577/100000)⟩, ⟨areaIndex (1,2,7),true,(16979/125000)⟩, ⟨areaIndex (4,5,7),true,(182807/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[15, 8, 155, 139, 100],⟨areaIndex (0,5,8),true,(29971/250000)⟩⟩, .regular ⟨.polynomial 7,[7, 132, 140, 12, 10],⟨areaIndex (4,5,8),true,(4219/31250)⟩⟩,
   .regular ⟨.polynomial 9,[18, 154, 133, 159, 141, 23, 128],⟨areaIndex (2,7,8),true,(8037/62500)⟩⟩, .regular ⟨.polynomial 10,[134, 148, 137, 9, 11, 144, 5],⟨areaIndex (3,5,7),true,(6703/50000)⟩⟩,
   .regular ⟨.polynomial 23,[166, 15, 159, 150, 164, 141, 127],⟨areaIndex (0,4,7),true,(52047/500000)⟩⟩, .regular ⟨.polynomial 24,[150, 136, 143, 2, 11, 139, 105],⟨areaIndex (4,7,8),true,(96753/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[158, 5, 4],⟨areaIndex (0,4,5),true,(86973/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 19, 138],⟨areaIndex (0,5,7),true,(85333/250000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 154, 149],⟨areaIndex (1,2,4),true,(80493/250000)⟩⟩, .regular ⟨.polynomial 16,[148, 6, 140],⟨areaIndex (2,5,7),true,(9831/31250)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (0,2,5),true,(86973/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[139, 7, 3, 165, 173, 159],⟨areaIndex (1,3,7),true,(24557/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(24557/250000)⟩, ⟨areaIndex (0,2,5),true,(86973/250000)⟩, ⟨areaIndex (2,5,7),true,(9831/31250)⟩,
   ⟨areaIndex (1,2,4),true,(80493/250000)⟩, ⟨areaIndex (0,5,7),true,(85333/250000)⟩, ⟨areaIndex (0,4,5),true,(86973/250000)⟩,
   ⟨areaIndex (4,7,8),true,(96753/1000000)⟩, ⟨areaIndex (0,4,7),true,(52047/500000)⟩, ⟨areaIndex (3,5,7),true,(6703/50000)⟩,
   ⟨areaIndex (2,7,8),true,(8037/62500)⟩, ⟨areaIndex (4,5,8),true,(4219/31250)⟩, ⟨areaIndex (0,5,8),true,(29971/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[140, 8, 4, 166, 170, 156],⟨areaIndex (2,3,7),true,(132687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[137, 150, 159, 1, 101, 18, 165],⟨areaIndex (0,7,8),true,(128469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 148, 11, 1, 20, 152, 12],⟨areaIndex (4,5,7),true,(91419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[136, 0, 5, 156, 6, 16],⟨areaIndex (1,2,7),true,(34009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[137, 1, 6, 157, 137],⟨areaIndex (2,5,7),false,(605739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 148, 14, 156, 161, 13],⟨areaIndex (3,5,8),true,(127133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 149, 15, 157, 24, 3],⟨areaIndex (4,5,8),true,(6751/50000)⟩⟩, .regular ⟨.polynomial 28,[13, 150],⟨areaIndex (2,4,5),true,(696603/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[174, 6, 154],⟨areaIndex (0,3,8),true,(314469/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 167, 162],⟨areaIndex (1,2,4),true,(80509/250000)⟩⟩,
   .regular ⟨.polynomial 29,[122, 161, 4],⟨areaIndex (2,3,8),false,(686867/1000000)⟩⟩, .regular ⟨.polynomial 0,[144, 162, 4],⟨areaIndex (2,4,8),false,(653557/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(653557/1000000)⟩, ⟨areaIndex (2,3,8),false,(686867/1000000)⟩, ⟨areaIndex (1,2,4),true,(80509/250000)⟩,
   ⟨areaIndex (0,3,8),true,(314469/1000000)⟩, ⟨areaIndex (2,4,5),true,(696603/1000000)⟩, ⟨areaIndex (4,5,8),true,(6751/50000)⟩,
   ⟨areaIndex (3,5,8),true,(127133/1000000)⟩, ⟨areaIndex (2,5,7),false,(605739/1000000)⟩, ⟨areaIndex (1,2,7),true,(34009/250000)⟩,
   ⟨areaIndex (4,5,7),true,(91419/500000)⟩, ⟨areaIndex (0,7,8),true,(128469/1000000)⟩, ⟨areaIndex (2,3,7),true,(132687/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[187, 4, 13, 2, 154],⟨areaIndex (1,2,5),true,(200569/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 15, 0, 166, 146],⟨areaIndex (1,2,7),true,(136077/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 8, 181, 165, 126],⟨areaIndex (0,5,8),true,(119923/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 158, 166, 12, 10],⟨areaIndex (4,5,8),true,(135021/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 180, 159, 185, 167, 23, 154],⟨areaIndex (2,7,8),true,(643/5000)⟩⟩, .regular ⟨.polynomial 10,[160, 174, 163, 9, 11, 170, 5],⟨areaIndex (3,5,7),true,(134067/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[192, 15, 185, 176, 190, 167, 153],⟨areaIndex (0,4,7),true,(104099/1000000)⟩⟩, .regular ⟨.polynomial 24,[176, 162, 169, 2, 11, 165, 131],⟨areaIndex (4,7,8),true,(19351/200000)⟩⟩,
   .regular ⟨.polynomial 25,[184, 5, 4],⟨areaIndex (0,4,5),true,(43493/125000)⟩⟩, .regular ⟨.polynomial 12,[6, 19, 164],⟨areaIndex (0,5,7),true,(21337/62500)⟩⟩,
   .regular ⟨.polynomial 13,[8, 180, 175],⟨areaIndex (1,2,4),true,(322077/1000000)⟩⟩, .regular ⟨.polynomial 16,[174, 6, 166],⟨areaIndex (2,5,7),true,(1573/5000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1573/5000)⟩, ⟨areaIndex (1,2,4),true,(322077/1000000)⟩, ⟨areaIndex (0,5,7),true,(21337/62500)⟩,
   ⟨areaIndex (0,4,5),true,(43493/125000)⟩, ⟨areaIndex (4,7,8),true,(19351/200000)⟩, ⟨areaIndex (0,4,7),true,(104099/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(134067/1000000)⟩, ⟨areaIndex (2,7,8),true,(643/5000)⟩, ⟨areaIndex (4,5,8),true,(135021/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(119923/1000000)⟩, ⟨areaIndex (1,2,7),true,(136077/1000000)⟩, ⟨areaIndex (1,2,5),true,(200569/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (0,2,5),true,(43493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[165, 7, 3, 191, 199, 185],⟨areaIndex (1,3,7),true,(98229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[166, 8, 4, 192, 196, 182],⟨areaIndex (2,3,7),true,(13269/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[163, 176, 185, 1, 127, 18, 191],⟨areaIndex (0,7,8),true,(16059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 174, 11, 1, 20, 178, 12],⟨areaIndex (4,5,7),true,(182843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[162, 0, 5, 182, 6, 16],⟨areaIndex (1,2,7),true,(27219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[163, 1, 6, 183, 163],⟨areaIndex (2,5,7),false,(302867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 174, 14, 182, 187, 13],⟨areaIndex (3,5,8),true,(25427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 175, 15, 183, 24, 3],⟨areaIndex (4,5,8),true,(135023/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 176],⟨areaIndex (2,4,5),true,(139321/200000)⟩⟩,
   .regular ⟨.polynomial 20,[200, 6, 180],⟨areaIndex (0,3,8),true,(39309/125000)⟩⟩, .regular ⟨.polynomial 21,[5, 193, 188],⟨areaIndex (1,2,4),true,(64419/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(64419/200000)⟩, ⟨areaIndex (0,3,8),true,(39309/125000)⟩, ⟨areaIndex (2,4,5),true,(139321/200000)⟩,
   ⟨areaIndex (4,5,8),true,(135023/1000000)⟩, ⟨areaIndex (3,5,8),true,(25427/200000)⟩, ⟨areaIndex (2,5,7),false,(302867/500000)⟩,
   ⟨areaIndex (1,2,7),true,(27219/200000)⟩, ⟨areaIndex (4,5,7),true,(182843/1000000)⟩, ⟨areaIndex (0,7,8),true,(16059/125000)⟩,
   ⟨areaIndex (2,3,7),true,(13269/100000)⟩, ⟨areaIndex (1,3,7),true,(98229/1000000)⟩, ⟨areaIndex (0,2,5),true,(43493/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[148, 187, 4],⟨areaIndex (2,3,8),false,(137373/200000)⟩⟩, .regular ⟨.polynomial 0,[170, 188, 4],⟨areaIndex (2,4,8),false,(326777/500000)⟩⟩,
   .regular ⟨.polynomial 30,[213, 4, 13, 2, 180],⟨areaIndex (1,2,5),true,(50153/250000)⟩⟩, .regular ⟨.polynomial 31,[3, 15, 0, 192, 172],⟨areaIndex (1,2,7),true,(68053/500000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 8, 207, 191, 152],⟨areaIndex (0,5,8),true,(119931/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 184, 192, 12, 10],⟨areaIndex (4,5,8),true,(8439/62500)⟩⟩,
   .regular ⟨.polynomial 9,[18, 206, 185, 211, 193, 23, 180],⟨areaIndex (2,7,8),true,(128601/1000000)⟩⟩, .regular ⟨.polynomial 10,[186, 200, 189, 9, 11, 196, 5],⟨areaIndex (3,5,7),true,(33517/250000)⟩⟩,
   .regular ⟨.polynomial 23,[218, 15, 211, 202, 216, 193, 179],⟨areaIndex (0,4,7),true,(1041/10000)⟩⟩, .regular ⟨.polynomial 25,[209, 4, 3],⟨areaIndex (0,4,5),true,(69591/200000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 18, 189],⟨areaIndex (0,5,7),true,(341403/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 205, 200],⟨areaIndex (1,2,4),true,(161053/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(161053/500000)⟩, ⟨areaIndex (0,5,7),true,(341403/1000000)⟩, ⟨areaIndex (0,4,5),true,(69591/200000)⟩,
   ⟨areaIndex (0,4,7),true,(1041/10000)⟩, ⟨areaIndex (3,5,7),true,(33517/250000)⟩, ⟨areaIndex (2,7,8),true,(128601/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(8439/62500)⟩, ⟨areaIndex (0,5,8),true,(119931/1000000)⟩, ⟨areaIndex (1,2,7),true,(68053/500000)⟩,
   ⟨areaIndex (1,2,5),true,(50153/250000)⟩, ⟨areaIndex (2,4,8),false,(326777/500000)⟩, ⟨areaIndex (2,3,8),false,(137373/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[21, 5, 194],⟨areaIndex (2,3,8),true,(354291/1000000)⟩⟩, .regular ⟨.polynomial 16,[200, 6, 192],⟨areaIndex (2,5,7),true,(314601/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(69591/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[191, 7, 4, 217, 225, 211],⟨areaIndex (1,3,7),true,(9823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[188, 201, 210, 0, 152, 17, 216],⟨areaIndex (0,7,8),true,(128473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[165, 21, 204, 4, 2, 220],⟨areaIndex (0,5,8),true,(119933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 200, 11, 27, 20, 204, 12],⟨areaIndex (4,5,7),true,(36569/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[188, 0, 5, 208, 7, 16],⟨areaIndex (1,2,7),true,(13611/100000)⟩⟩,
   .regular ⟨.polynomial 20,[222, 3, 202],⟨areaIndex (0,3,8),true,(314473/1000000)⟩⟩, .regular ⟨.polynomial 32,[221, 3, 15],⟨areaIndex (0,4,5),true,(347957/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 216, 211],⟨areaIndex (1,2,4),true,(32211/100000)⟩⟩, .regular ⟨.polynomial 30,[234, 25, 8, 0, 201],⟨areaIndex (1,2,5),true,(100311/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(100311/500000)⟩, ⟨areaIndex (1,2,4),true,(32211/100000)⟩, ⟨areaIndex (0,4,5),true,(347957/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(314473/1000000)⟩, ⟨areaIndex (1,2,7),true,(13611/100000)⟩, ⟨areaIndex (4,5,7),true,(36569/200000)⟩,
   ⟨areaIndex (0,5,8),true,(119933/1000000)⟩, ⟨areaIndex (0,7,8),true,(128473/1000000)⟩, ⟨areaIndex (1,3,7),true,(9823/100000)⟩,
   ⟨areaIndex (0,2,5),true,(69591/200000)⟩, ⟨areaIndex (2,5,7),true,(314601/1000000)⟩, ⟨areaIndex (2,3,8),true,(354291/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[1, 10, 0, 213, 193],⟨areaIndex (1,2,7),true,(8507/62500)⟩⟩, .regular ⟨.polynomial 9,[11, 225, 204, 230, 212, 16, 199],⟨areaIndex (2,7,8),true,(64301/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 220, 215],⟨areaIndex (1,2,4),true,(5033/15625)⟩⟩, .regular ⟨.polynomial 16,[214, 1, 206],⟨areaIndex (2,5,7),true,(157301/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(347957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[198, 10, 1, 218, 2, 5],⟨areaIndex (1,2,7),true,(136113/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 224, 219],⟨areaIndex (1,2,4),true,(322113/1000000)⟩⟩, .regular ⟨.polynomial 30,[242, 33, 2, 0, 209],⟨areaIndex (1,2,5),true,(12539/62500)⟩⟩,
   .regular ⟨.polynomial 31,[1, 4, 0, 221, 201],⟨areaIndex (1,2,7),true,(68057/500000)⟩⟩, .regular ⟨.polynomial 13,[0, 227, 222],⟨areaIndex (1,2,4),true,(161057/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(161057/500000)⟩, ⟨areaIndex (1,2,7),true,(68057/500000)⟩, ⟨areaIndex (1,2,5),true,(12539/62500)⟩,
   ⟨areaIndex (1,2,4),true,(322113/1000000)⟩, ⟨areaIndex (1,2,7),true,(136113/1000000)⟩, ⟨areaIndex (0,2,5),true,(347957/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157301/500000)⟩, ⟨areaIndex (1,2,4),true,(5033/15625)⟩, ⟨areaIndex (2,7,8),true,(64301/500000)⟩,
   ⟨areaIndex (1,2,7),true,(8507/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(314473/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128473/1000000)⟩, ⟨areaIndex (1,2,4),true,(161057/500000)⟩, ⟨areaIndex (2,4,5),true,(139321/200000)⟩,
   ⟨areaIndex (2,5,7),true,(157301/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmmStage0
