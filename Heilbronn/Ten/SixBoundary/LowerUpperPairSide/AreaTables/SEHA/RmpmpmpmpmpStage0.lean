module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(256813/500000)), ((21139/200000),(510329/1000000)), ((222839/500000),(881577/1000000)), ((474247/1000000),(907/1000)), ((21139/200000),(263643/500000)), ((12577/25000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((829/2000),(86881/100000)), ((60071/200000),(187353/250000)), ((39739/200000),(63251/100000)), ((148181/500000),(820587/1000000)), ((816039/1000000),(1)), ((119863/1000000),(136341/250000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(349492479531/500000000000)⟩, ⟨areaIndex (2,3,5),false,(479275973/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(357188080023/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(97812882657/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (349492479531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479275973/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (357188080023/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (97812882657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 1 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 4 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 0 3 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 1 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,5,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (4,5,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 3 4 7 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 4 3 5 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 7 1 4 8 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 9 1 3 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,7,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 3 1 4 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 9 1 3 4 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,4,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 3 1 4 5 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,5,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 13],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[50, 33, 47, 35, 9],⟨areaIndex (1,2,5),true,(51227/500000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 33, 45, 34, 10],⟨areaIndex (3,5,7),true,(31667/250000)⟩⟩, .regular ⟨.polynomial 3,[50, 19, 43, 32, 9],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 17, 43, 34, 6],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 5,[38, 18, 35, 27, 7],⟨areaIndex (3,4,8),true,(226181/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 17, 42, 20, 6],⟨areaIndex (0,7,9),true,(129457/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 56, 33, 55, 34, 53, 8],⟨areaIndex (0,1,7),true,(102519/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 49, 21, 56, 37, 50, 7],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩, .regular ⟨.polynomial 9,[20, 0, 23, 53, 25, 52, 16],⟨areaIndex (4,5,7),true,(20801/200000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 39, 28, 57, 51, 40, 15],⟨areaIndex (0,8,9),true,(134157/1000000)⟩⟩, .regular ⟨.polynomial 11,[21, 44, 29, 7, 32, 41, 13],⟨areaIndex (3,5,8),true,(134513/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(134513/1000000)⟩, ⟨areaIndex (0,8,9),true,(134157/1000000)⟩, ⟨areaIndex (4,5,7),true,(20801/200000)⟩,
   ⟨areaIndex (0,3,4),true,(161141/500000)⟩, ⟨areaIndex (0,1,7),true,(102519/1000000)⟩, ⟨areaIndex (0,7,9),true,(129457/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(226181/1000000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩,
   ⟨areaIndex (3,5,7),true,(31667/250000)⟩, ⟨areaIndex (1,2,5),true,(51227/500000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 21, 41, 47, 57, 27, 18],⟨areaIndex (1,7,8),true,(18967/200000)⟩⟩, .regular ⟨.polynomial 13,[5, 56, 44],⟨areaIndex (0,1,3),true,(288519/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 9, 8],⟨areaIndex (0,3,4),true,(16973/40000)⟩⟩, .regular ⟨.polynomial 15,[57, 52, 3],⟨areaIndex (0,3,5),true,(320513/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 9, 35],⟨areaIndex (0,3,9),true,(315457/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 6, 27],⟨areaIndex (0,5,9),true,(320157/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 5, 38],⟨areaIndex (1,3,8),true,(56167/200000)⟩⟩, .regular ⟨.polynomial 19,[9, 33, 30],⟨areaIndex (4,5,9),true,(58001/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,3),false,(23027/40000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,3,4),false,(711481/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[55],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,5,9),false,(141999/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(141999/200000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(711481/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(23027/40000)⟩, ⟨areaIndex (4,5,9),true,(58001/200000)⟩, ⟨areaIndex (1,3,8),true,(56167/200000)⟩,
   ⟨areaIndex (0,5,9),true,(320157/1000000)⟩, ⟨areaIndex (0,3,9),true,(315457/1000000)⟩, ⟨areaIndex (0,3,5),true,(320513/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(16973/40000)⟩, ⟨areaIndex (0,1,3),true,(288519/1000000)⟩, ⟨areaIndex (1,7,8),true,(18967/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (3,4,9),false,(147533/250000)⟩⟩, .regular ⟨.polynomial 24,[48],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 5] ⟨areaIndex (1,3,9),true,(137939/1000000)⟩, .support 26 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [9, 3] ⟨areaIndex (0,2,5),true,(97957/1000000)⟩,
   .regular ⟨.polynomial 27,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 60, 72, 21, 6, 7],⟨areaIndex (0,4,7),false,(531037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[9, 61, 73, 22, 77, 35],⟨areaIndex (1,4,7),false,(294141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 62, 74, 23, 3, 29, 2],⟨areaIndex (2,5,7),false,(581573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 63, 75, 24, 16, 64],⟨areaIndex (3,5,7),true,(81947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 48, 68, 28, 72, 26],⟨areaIndex (0,8,9),true,(147171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[39, 28, 64, 15, 66, 30],⟨areaIndex (1,5,8),true,(105719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, false⟩,[40, 29, 65, 16, 8, 64],⟨areaIndex (1,8,9),true,(116139/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(116139/500000)⟩, ⟨areaIndex (1,5,8),true,(105719/1000000)⟩, ⟨areaIndex (0,8,9),true,(147171/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(81947/500000)⟩, ⟨areaIndex (2,5,7),false,(581573/1000000)⟩, ⟨areaIndex (1,4,7),false,(294141/500000)⟩,
   ⟨areaIndex (0,4,7),false,(531037/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(97957/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(137939/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(147533/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[41, 30, 66, 17, 39, 11],⟨areaIndex (3,8,9),false,(297499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[42, 31, 67, 18, 39, 59],⟨areaIndex (4,8,9),false,(510799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 53, 25, 68, 84, 78, 76],⟨areaIndex (0,5,8),true,(30601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[41, 52, 3, 69, 44, 12],⟨areaIndex (1,3,8),false,(507961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 7, 66, 67, 89, 26, 86],⟨areaIndex (0,1,7),true,(153143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 53, 65, 66, 69, 8],⟨areaIndex (3,5,8),true,(68593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[5, 51, 61, 62, 65, 59, 22],⟨areaIndex (4,5,7),true,(7737/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 52, 57, 58, 82, 9],⟨areaIndex (0,7,9),true,(3063/20000)⟩⟩,
   .regular ⟨.polynomial 28,[31, 53],⟨areaIndex (1,4,9),true,(138937/200000)⟩⟩, .regular ⟨.polynomial 29,[4, 88, 76],⟨areaIndex (0,1,3),true,(339143/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 7, 4],⟨areaIndex (0,3,5),true,(35259/100000)⟩⟩, .regular ⟨.polynomial 31,[90, 3, 66],⟨areaIndex (0,3,9),true,(6783/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(6783/20000)⟩, ⟨areaIndex (0,3,5),true,(35259/100000)⟩, ⟨areaIndex (0,1,3),true,(339143/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(138937/200000)⟩, ⟨areaIndex (0,7,9),true,(3063/20000)⟩, ⟨areaIndex (4,5,7),true,(7737/62500)⟩,
   ⟨areaIndex (3,5,8),true,(68593/500000)⟩, ⟨areaIndex (0,1,7),true,(153143/1000000)⟩, ⟨areaIndex (1,3,8),false,(507961/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30601/250000)⟩, ⟨areaIndex (4,8,9),false,(510799/1000000)⟩, ⟨areaIndex (3,8,9),false,(297499/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[9, 83, 60],⟨areaIndex (0,5,7),true,(77101/250000)⟩⟩, .regular ⟨.polynomial 33,[14, 13, 59],⟨areaIndex (1,5,9),true,(430997/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 64, 61],⟨areaIndex (4,5,9),true,(9681/31250)⟩⟩, .regular ⟨.polynomial 35,[46, 7, 90, 86, 21],⟨areaIndex (0,8,9),true,(75931/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 83, 95, 84, 31],⟨areaIndex (3,5,7),true,(42269/250000)⟩⟩, .regular ⟨.polynomial 3,[100, 2, 93, 8, 59],⟨areaIndex (1,4,5),true,(55303/500000)⟩⟩,
   .regular ⟨.polynomial 36,[93, 63, 2, 68, 16],⟨areaIndex (0,7,9),true,(38501/250000)⟩⟩, .regular ⟨.polynomial 8,[85, 7, 68, 9, 10, 97, 33],⟨areaIndex (1,8,9),true,(268127/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 41, 70, 9, 5, 99, 63],⟨areaIndex (4,5,7),true,(64197/500000)⟩⟩, .regular ⟨.polynomial 37,[66, 42, 70, 100, 71, 99, 64],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 88, 70, 91, 78, 4, 27],⟨areaIndex (3,5,8),true,(76963/500000)⟩⟩, .regular ⟨.polynomial 39,[89, 78, 72, 90, 14, 79, 58],⟨areaIndex (3,4,7),true,(18993/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(18993/100000)⟩, ⟨areaIndex (3,5,8),true,(76963/500000)⟩, ⟨areaIndex (4,7,8),true,(18817/200000)⟩,
   ⟨areaIndex (4,5,7),true,(64197/500000)⟩, ⟨areaIndex (1,8,9),true,(268127/1000000)⟩, ⟨areaIndex (0,7,9),true,(38501/250000)⟩,
   ⟨areaIndex (1,4,5),true,(55303/500000)⟩, ⟨areaIndex (3,5,7),true,(42269/250000)⟩, ⟨areaIndex (0,8,9),true,(75931/500000)⟩,
   ⟨areaIndex (4,5,9),true,(9681/31250)⟩, ⟨areaIndex (1,5,9),true,(430997/1000000)⟩, ⟨areaIndex (0,5,7),true,(77101/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[91, 70, 80, 10, 41, 71, 34],⟨areaIndex (1,7,8),true,(9509/100000)⟩⟩, .regular ⟨.polynomial 15,[103, 22, 2],⟨areaIndex (0,3,5),true,(36933/100000)⟩⟩,
   .regular ⟨.polynomial 16,[105, 7, 81],⟨areaIndex (0,3,9),true,(85001/250000)⟩⟩, .regular ⟨.polynomial 18,[94, 2, 83],⟨areaIndex (1,3,8),true,(28109/100000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 78, 75],⟨areaIndex (4,5,9),true,(157197/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 79, 74],⟨areaIndex (4,8,9),true,(56017/200000)⟩⟩,
   .regular ⟨.polynomial 20,[20],⟨areaIndex (0,3,4),false,(660857/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (3,4,9),false,(565743/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [5, 47] ⟨areaIndex (1,3,9),true,(2323/15625)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[48, 100, 112, 28, 46, 2],⟨areaIndex (0,4,7),false,(496769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[49, 101, 113, 29, 8, 102],⟨areaIndex (3,5,7),true,(8589/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[4, 65, 66, 113, 4],⟨areaIndex (3,4,8),false,(462713/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(462713/1000000)⟩, ⟨areaIndex (3,5,7),true,(8589/50000)⟩, ⟨areaIndex (0,4,7),false,(496769/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(2323/15625)⟩, ⟨areaIndex (3,4,9),false,(565743/1000000)⟩, ⟨areaIndex (0,3,4),false,(660857/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(56017/200000)⟩, ⟨areaIndex (4,5,9),true,(157197/500000)⟩, ⟨areaIndex (1,3,8),true,(28109/100000)⟩,
   ⟨areaIndex (0,3,9),true,(85001/250000)⟩, ⟨areaIndex (0,3,5),true,(36933/100000)⟩, ⟨areaIndex (1,7,8),true,(9509/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 14, 107, 67, 111, 17],⟨areaIndex (0,8,9),true,(162519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[78, 67, 103, 9, 76, 5],⟨areaIndex (3,8,9),false,(5873/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[79, 68, 104, 10, 76, 96],⟨areaIndex (4,8,9),false,(31909/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[35, 95, 14, 106, 105, 3],⟨areaIndex (4,7,8),false,(55251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[45, 18, 15, 106, 122, 116, 27],⟨areaIndex (0,5,8),true,(31763/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[79, 11, 21, 107, 124, 116],⟨areaIndex (0,4,8),true,(13159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[80, 12, 22, 108, 83, 9],⟨areaIndex (1,3,8),false,(3161/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[81, 13, 23, 109, 81],⟨areaIndex (1,8,9),false,(26061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[82, 14, 24, 110, 113, 102],⟨areaIndex (3,4,8),true,(227023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[52, 10, 107, 108, 130, 35, 127],⟨areaIndex (0,1,7),true,(33743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,4, true⟩,[8, 91, 101, 102, 115, 112, 37],⟨areaIndex (1,4,7),true,(283447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[8, 92, 97, 25, 122, 10],⟨areaIndex (0,7,9),true,(78011/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(78011/500000)⟩, ⟨areaIndex (1,4,7),true,(283447/1000000)⟩, ⟨areaIndex (0,1,7),true,(33743/200000)⟩,
   ⟨areaIndex (3,4,8),true,(227023/1000000)⟩, ⟨areaIndex (1,8,9),false,(26061/50000)⟩, ⟨areaIndex (1,3,8),false,(3161/6250)⟩,
   ⟨areaIndex (0,4,8),true,(13159/125000)⟩, ⟨areaIndex (0,5,8),true,(31763/250000)⟩, ⟨areaIndex (4,7,8),false,(55251/200000)⟩,
   ⟨areaIndex (4,8,9),false,(31909/62500)⟩, ⟨areaIndex (3,8,9),false,(5873/10000)⟩, ⟨areaIndex (0,8,9),true,(162519/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[23, 93],⟨areaIndex (1,4,9),true,(34747/50000)⟩⟩, .regular ⟨.polynomial 29,[3, 128, 116],⟨areaIndex (0,1,3),true,(70943/200000)⟩⟩,
   .regular ⟨.polynomial 42,[128, 8, 5],⟨areaIndex (0,3,4),true,(85059/200000)⟩⟩, .regular ⟨.polynomial 42,[20, 129, 9],⟨areaIndex (3,4,8),false,(92517/200000)⟩⟩,
   .regular ⟨.polynomial 30,[130, 11, 29],⟨areaIndex (0,3,5),true,(186989/500000)⟩⟩, .regular ⟨.polynomial 31,[132, 5, 108],⟨areaIndex (0,3,9),true,(171011/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 125, 102],⟨areaIndex (0,5,7),true,(78263/250000)⟩⟩, .regular ⟨.polynomial 35,[13, 7, 130, 126, 21],⟨areaIndex (0,8,9),true,(81493/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 123, 135, 124, 71],⟨areaIndex (3,5,7),true,(172531/1000000)⟩⟩, .regular ⟨.polynomial 43,[140, 116, 133, 126, 26],⟨areaIndex (1,4,5),true,(56269/500000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 103, 114, 108, 18],⟨areaIndex (3,7,9),true,(95247/1000000)⟩⟩, .regular ⟨.polynomial 36,[134, 104, 3, 109, 20],⟨areaIndex (0,7,9),true,(156107/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(156107/1000000)⟩, ⟨areaIndex (3,7,9),true,(95247/1000000)⟩, ⟨areaIndex (1,4,5),true,(56269/500000)⟩,
   ⟨areaIndex (3,5,7),true,(172531/1000000)⟩, ⟨areaIndex (0,8,9),true,(81493/500000)⟩, ⟨areaIndex (0,5,7),true,(78263/250000)⟩,
   ⟨areaIndex (0,3,9),true,(171011/500000)⟩, ⟨areaIndex (0,3,5),true,(186989/500000)⟩, ⟨areaIndex (3,4,8),false,(92517/200000)⟩,
   ⟨areaIndex (0,3,4),true,(85059/200000)⟩, ⟨areaIndex (0,1,3),true,(70943/200000)⟩, ⟨areaIndex (1,4,9),true,(34747/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[13, 138, 38, 10, 126, 139, 29],⟨areaIndex (1,7,8),true,(25869/250000)⟩⟩, .regular ⟨.polynomial 8,[127, 7, 31, 11, 12, 139, 30],⟨areaIndex (1,8,9),true,(296263/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[107, 11, 32, 141, 112, 140, 105],⟨areaIndex (4,7,8),true,(11791/125000)⟩⟩, .regular ⟨.polynomial 38,[6, 129, 111, 132, 119, 5, 68],⟨areaIndex (3,5,8),true,(77389/500000)⟩⟩,
   .regular ⟨.polynomial 39,[130, 5, 34, 131, 15, 120, 20],⟨areaIndex (3,4,7),true,(38193/200000)⟩⟩, .regular ⟨.polynomial 46,[134, 110, 131, 6, 37, 115, 13],⟨areaIndex (1,7,9),true,(13449/62500)⟩⟩,
   .regular ⟨.polynomial 15,[144, 25, 2],⟨areaIndex (0,3,5),true,(37483/100000)⟩⟩, .regular ⟨.polynomial 16,[146, 7, 8],⟨areaIndex (0,3,9),true,(172177/500000)⟩⟩,
   .regular ⟨.polynomial 18,[135, 7, 124],⟨areaIndex (1,3,8),true,(72369/250000)⟩⟩, .regular ⟨.polynomial 47,[135, 8, 6],⟨areaIndex (1,4,7),true,(72701/250000)⟩⟩,
   .regular ⟨.polynomial 48,[108, 4, 120],⟨areaIndex (1,4,7),false,(586121/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 121, 116],⟨areaIndex (4,8,9),true,(35041/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(35041/125000)⟩, ⟨areaIndex (1,4,7),false,(586121/1000000)⟩, ⟨areaIndex (1,4,7),true,(72701/250000)⟩,
   ⟨areaIndex (1,3,8),true,(72369/250000)⟩, ⟨areaIndex (0,3,9),true,(172177/500000)⟩, ⟨areaIndex (0,3,5),true,(37483/100000)⟩,
   ⟨areaIndex (1,7,9),true,(13449/62500)⟩, ⟨areaIndex (3,4,7),true,(38193/200000)⟩, ⟨areaIndex (3,5,8),true,(77389/500000)⟩,
   ⟨areaIndex (4,7,8),true,(11791/125000)⟩, ⟨areaIndex (1,8,9),true,(296263/1000000)⟩, ⟨areaIndex (1,7,8),true,(25869/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[21],⟨areaIndex (0,1,3),false,(114941/200000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (0,3,4),false,(129057/200000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 1] ⟨areaIndex (1,3,9),true,(150901/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 142, 154, 29, 88, 1],⟨areaIndex (0,4,7),false,(12149/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 143, 155, 30, 9, 144],⟨areaIndex (3,5,7),true,(1081/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 32, 35, 155, 3],⟨areaIndex (3,4,8),false,(447013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 15, 149, 36, 153, 18],⟨areaIndex (0,8,9),true,(16663/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[120, 34, 145, 10, 117, 137],⟨areaIndex (4,8,9),false,(251079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[37, 136, 19, 147, 146, 2],⟨areaIndex (4,7,8),false,(265517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 18, 20, 147, 163, 157, 26],⟨areaIndex (0,5,8),true,(25583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[120, 10, 20, 148, 165, 157],⟨areaIndex (0,4,8),true,(105301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[121, 11, 21, 149, 124, 8],⟨areaIndex (1,3,8),false,(101057/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(101057/200000)⟩, ⟨areaIndex (0,4,8),true,(105301/1000000)⟩, ⟨areaIndex (0,5,8),true,(25583/200000)⟩,
   ⟨areaIndex (4,7,8),false,(265517/1000000)⟩, ⟨areaIndex (4,8,9),false,(251079/500000)⟩, ⟨areaIndex (0,8,9),true,(16663/100000)⟩,
   ⟨areaIndex (3,4,8),false,(447013/1000000)⟩, ⟨areaIndex (3,5,7),true,(1081/6250)⟩, ⟨areaIndex (0,4,7),false,(12149/25000)⟩,
   ⟨areaIndex (1,3,9),true,(150901/1000000)⟩, ⟨areaIndex (0,3,4),false,(129057/200000)⟩, ⟨areaIndex (0,1,3),false,(114941/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[122, 12, 22, 150, 122],⟨areaIndex (1,8,9),false,(520977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[123, 13, 23, 151, 154, 143],⟨areaIndex (3,4,8),true,(227211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 9, 148, 149, 171, 36, 168],⟨areaIndex (0,1,7),true,(34701/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[7, 132, 137, 24, 162, 8],⟨areaIndex (0,7,9),true,(159389/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[144, 25],⟨areaIndex (1,3,4),true,(347089/500000)⟩⟩, .regular ⟨.polynomial 28,[28, 134],⟨areaIndex (1,4,9),true,(351663/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 169, 157],⟨areaIndex (0,1,3),true,(71901/200000)⟩⟩, .regular ⟨.polynomial 42,[169, 8, 5],⟨areaIndex (0,3,4),true,(53189/125000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 170, 9],⟨areaIndex (3,4,8),false,(55873/125000)⟩⟩, .regular ⟨.polynomial 30,[171, 11, 29],⟨areaIndex (0,3,5),true,(375693/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[173, 6, 35],⟨areaIndex (0,3,9),true,(86909/250000)⟩⟩, .regular ⟨.polynomial 32,[13, 166, 143],⟨areaIndex (0,5,7),true,(62783/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(62783/200000)⟩, ⟨areaIndex (0,3,9),true,(86909/250000)⟩, ⟨areaIndex (0,3,5),true,(375693/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(55873/125000)⟩, ⟨areaIndex (0,3,4),true,(53189/125000)⟩, ⟨areaIndex (0,1,3),true,(71901/200000)⟩,
   ⟨areaIndex (1,4,9),true,(351663/500000)⟩, ⟨areaIndex (1,3,4),true,(347089/500000)⟩, ⟨areaIndex (0,7,9),true,(159389/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(34701/200000)⟩, ⟨areaIndex (3,4,8),true,(227211/1000000)⟩, ⟨areaIndex (1,8,9),false,(520977/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 35,[13, 8, 171, 167, 20],⟨areaIndex (0,8,9),true,(3347/20000)⟩⟩, .regular ⟨.polynomial 50,[6, 39, 179, 8, 137],⟨areaIndex (0,1,4),true,(106059/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 165, 177, 166, 25],⟨areaIndex (3,5,7),true,(1731/10000)⟩⟩, .regular ⟨.polynomial 43,[1, 158, 175, 10, 25],⟨areaIndex (1,4,5),true,(28833/250000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 28, 175, 166, 138],⟨areaIndex (0,4,8),true,(21083/200000)⟩⟩, .regular ⟨.polynomial 5,[12, 29, 167, 159, 139],⟨areaIndex (3,4,8),true,(227267/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 147, 158, 152, 21],⟨areaIndex (3,7,9),true,(99461/1000000)⟩⟩, .regular ⟨.polynomial 36,[178, 148, 6, 153, 23],⟨areaIndex (0,7,9),true,(79761/500000)⟩⟩,
   .regular ⟨.polynomial 45,[34, 182, 41, 13, 170, 183, 30],⟨areaIndex (1,7,8),true,(107867/1000000)⟩⟩, .regular ⟨.polynomial 8,[171, 10, 33, 14, 15, 183, 31],⟨areaIndex (1,8,9),true,(61529/200000)⟩⟩,
   .regular ⟨.polynomial 37,[151, 14, 34, 185, 156, 184, 149],⟨areaIndex (4,7,8),true,(47191/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 173, 155, 18, 163, 7, 36],⟨areaIndex (3,5,8),true,(155911/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(155911/1000000)⟩, ⟨areaIndex (4,7,8),true,(47191/500000)⟩, ⟨areaIndex (1,8,9),true,(61529/200000)⟩,
   ⟨areaIndex (1,7,8),true,(107867/1000000)⟩, ⟨areaIndex (0,7,9),true,(79761/500000)⟩, ⟨areaIndex (3,7,9),true,(99461/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(227267/1000000)⟩, ⟨areaIndex (0,4,8),true,(21083/200000)⟩, ⟨areaIndex (1,4,5),true,(28833/250000)⟩,
   ⟨areaIndex (3,5,7),true,(1731/10000)⟩, ⟨areaIndex (0,1,4),true,(106059/1000000)⟩, ⟨areaIndex (0,8,9),true,(3347/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[174, 5, 36, 175, 18, 164, 23],⟨areaIndex (3,4,7),true,(193347/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 154, 175, 6, 40, 159, 16],⟨areaIndex (1,7,9),true,(112677/500000)⟩⟩,
   .regular ⟨.polynomial 14,[188, 9, 8],⟨areaIndex (0,3,4),true,(212841/500000)⟩⟩, .regular ⟨.polynomial 15,[189, 29, 3],⟨areaIndex (0,3,5),true,(188413/500000)⟩⟩,
   .regular ⟨.polynomial 16,[191, 8, 9],⟨areaIndex (0,3,9),true,(351983/1000000)⟩⟩, .regular ⟨.polynomial 18,[180, 8, 169],⟨areaIndex (1,3,8),true,(293867/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[180, 9, 7],⟨areaIndex (1,4,7),true,(295249/1000000)⟩⟩, .regular ⟨.polynomial 48,[153, 5, 165],⟨areaIndex (1,4,7),false,(575951/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[182, 154, 10],⟨areaIndex (4,8,9),false,(24683/50000)⟩⟩, .regular ⟨.polynomial 41,[10, 167, 162],⟨areaIndex (4,8,9),true,(140191/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(287159/500000)⟩⟩, .regular ⟨.polynomial 20,[28],⟨areaIndex (0,3,4),false,(128099/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(128099/200000)⟩, ⟨areaIndex (0,1,3),false,(287159/500000)⟩, ⟨areaIndex (4,8,9),true,(140191/500000)⟩,
   ⟨areaIndex (4,8,9),false,(24683/50000)⟩, ⟨areaIndex (1,4,7),false,(575951/1000000)⟩, ⟨areaIndex (1,4,7),true,(295249/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(293867/1000000)⟩, ⟨areaIndex (0,3,9),true,(351983/1000000)⟩, ⟨areaIndex (0,3,5),true,(188413/500000)⟩,
   ⟨areaIndex (0,3,4),true,(212841/500000)⟩, ⟨areaIndex (1,7,9),true,(112677/500000)⟩, ⟨areaIndex (3,4,7),true,(193347/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[31],⟨areaIndex (0,1,4),false,(152911/500000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (1,3,4),false,(893941/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(154377/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 190, 202, 36, 2, 3],⟨areaIndex (0,4,7),false,(96517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 191, 203, 37, 12, 192],⟨areaIndex (3,5,7),true,(867/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 203, 5],⟨areaIndex (3,4,8),false,(2763/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 197, 25, 201, 22],⟨areaIndex (0,8,9),true,(168587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 183, 22, 194, 193, 1],⟨areaIndex (4,7,8),false,(26223/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 194, 210, 204, 32],⟨areaIndex (0,5,8),true,(128671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[167, 11, 23, 195, 31, 204],⟨areaIndex (0,4,8),true,(105421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[168, 12, 24, 196, 8, 7],⟨areaIndex (1,3,8),false,(252329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[169, 13, 25, 197, 169],⟨areaIndex (1,8,9),false,(520923/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(520923/1000000)⟩, ⟨areaIndex (1,3,8),false,(252329/500000)⟩, ⟨areaIndex (0,4,8),true,(105421/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(128671/1000000)⟩, ⟨areaIndex (4,7,8),false,(26223/100000)⟩, ⟨areaIndex (0,8,9),true,(168587/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(2763/6250)⟩, ⟨areaIndex (3,5,7),true,(867/5000)⟩, ⟨areaIndex (0,4,7),false,(96517/200000)⟩,
   ⟨areaIndex (1,3,9),true,(154377/1000000)⟩, ⟨areaIndex (1,3,4),false,(893941/1000000)⟩, ⟨areaIndex (0,1,4),false,(152911/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[170, 14, 26, 198, 43, 190],⟨areaIndex (3,4,8),true,(227309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[140, 8, 195, 196, 218, 42, 215],⟨areaIndex (0,1,7),true,(87489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 179, 184, 27, 209, 7],⟨areaIndex (0,7,9),true,(162501/1000000)⟩⟩, .regular ⟨.polynomial 49,[191, 28],⟨areaIndex (1,3,4),true,(86779/125000)⟩⟩,
   .regular ⟨.polynomial 28,[31, 181],⟨areaIndex (1,4,9),true,(707717/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 216, 204],⟨areaIndex (0,1,3),true,(180489/500000)⟩⟩,
   .regular ⟨.polynomial 42,[216, 8, 5],⟨areaIndex (0,3,4),true,(42573/100000)⟩⟩, .regular ⟨.polynomial 42,[19, 217, 9],⟨areaIndex (3,4,8),false,(221037/500000)⟩⟩,
   .regular ⟨.polynomial 30,[218, 11, 32],⟨areaIndex (0,3,5),true,(188791/500000)⟩⟩, .regular ⟨.polynomial 31,[220, 6, 38],⟨areaIndex (0,3,9),true,(177481/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 213, 190],⟨areaIndex (0,5,7),true,(314671/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 8, 218, 214, 19],⟨areaIndex (0,8,9),true,(4231/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(4231/25000)⟩, ⟨areaIndex (0,5,7),true,(314671/1000000)⟩, ⟨areaIndex (0,3,9),true,(177481/500000)⟩,
   ⟨areaIndex (0,3,5),true,(188791/500000)⟩, ⟨areaIndex (3,4,8),false,(221037/500000)⟩, ⟨areaIndex (0,3,4),true,(42573/100000)⟩,
   ⟨areaIndex (0,1,3),true,(180489/500000)⟩, ⟨areaIndex (1,4,9),true,(707717/1000000)⟩, ⟨areaIndex (1,3,4),true,(86779/125000)⟩,
   ⟨areaIndex (0,7,9),true,(162501/1000000)⟩, ⟨areaIndex (0,1,7),true,(87489/500000)⟩, ⟨areaIndex (3,4,8),true,(227309/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[6, 44, 226, 8, 184],⟨areaIndex (0,1,4),true,(429/4000)⟩⟩, .regular ⟨.polynomial 2,[4, 212, 224, 213, 26],⟨areaIndex (3,5,7),true,(86761/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 205, 222, 10, 26],⟨areaIndex (1,4,5),true,(931/8000)⟩⟩, .regular ⟨.polynomial 4,[2, 29, 222, 213, 185],⟨areaIndex (0,4,8),true,(52897/500000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 30, 214, 206, 186],⟨areaIndex (3,4,8),true,(113663/500000)⟩⟩, .regular ⟨.polynomial 44,[40, 194, 205, 199, 21],⟨areaIndex (3,7,9),true,(101553/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[225, 195, 6, 200, 33],⟨areaIndex (0,7,9),true,(2541/15625)⟩⟩, .regular ⟨.polynomial 45,[36, 229, 44, 13, 217, 230, 31],⟨areaIndex (1,7,8),true,(54783/500000)⟩⟩,
   .regular ⟨.polynomial 8,[218, 10, 34, 14, 15, 230, 32],⟨areaIndex (1,8,9),true,(156161/500000)⟩⟩, .regular ⟨.polynomial 37,[198, 14, 35, 232, 203, 231, 196],⟨areaIndex (4,7,8),true,(47207/500000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 220, 202, 18, 210, 7, 38],⟨areaIndex (3,5,8),true,(158909/1000000)⟩⟩, .regular ⟨.polynomial 39,[221, 5, 37, 222, 18, 211, 23],⟨areaIndex (3,4,7),true,(97267/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(97267/500000)⟩, ⟨areaIndex (3,5,8),true,(158909/1000000)⟩, ⟨areaIndex (4,7,8),true,(47207/500000)⟩,
   ⟨areaIndex (1,8,9),true,(156161/500000)⟩, ⟨areaIndex (1,7,8),true,(54783/500000)⟩, ⟨areaIndex (0,7,9),true,(2541/15625)⟩,
   ⟨areaIndex (3,7,9),true,(101553/1000000)⟩, ⟨areaIndex (3,4,8),true,(113663/500000)⟩, ⟨areaIndex (0,4,8),true,(52897/500000)⟩,
   ⟨areaIndex (1,4,5),true,(931/8000)⟩, ⟨areaIndex (3,5,7),true,(86761/500000)⟩, ⟨areaIndex (0,1,4),true,(429/4000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[20, 201, 222, 6, 42, 206, 16],⟨areaIndex (1,7,9),true,(14327/62500)⟩⟩, .regular ⟨.polynomial 14,[235, 9, 8],⟨areaIndex (0,3,4),true,(10653/25000)⟩⟩,
   .regular ⟨.polynomial 15,[236, 29, 3],⟨areaIndex (0,3,5),true,(19029/50000)⟩⟩, .regular ⟨.polynomial 16,[238, 8, 9],⟨areaIndex (0,3,9),true,(357177/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[227, 8, 216],⟨areaIndex (1,3,8),true,(147783/500000)⟩⟩, .regular ⟨.polynomial 47,[227, 9, 7],⟨areaIndex (1,4,7),true,(14849/50000)⟩⟩,
   .regular ⟨.polynomial 48,[200, 5, 212],⟨areaIndex (1,4,7),false,(572073/1000000)⟩⟩, .regular ⟨.polynomial 51,[229, 201, 10],⟨areaIndex (4,8,9),false,(488983/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 214, 209],⟨areaIndex (4,8,9),true,(140207/500000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(14347/25000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (0,3,4),false,(319511/500000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (0,1,4),false,(38221/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(38221/125000)⟩, ⟨areaIndex (0,3,4),false,(319511/500000)⟩, ⟨areaIndex (0,1,3),false,(14347/25000)⟩,
   ⟨areaIndex (4,8,9),true,(140207/500000)⟩, ⟨areaIndex (4,8,9),false,(488983/1000000)⟩, ⟨areaIndex (1,4,7),false,(572073/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(14849/50000)⟩, ⟨areaIndex (1,3,8),true,(147783/500000)⟩, ⟨areaIndex (0,3,9),true,(357177/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(19029/50000)⟩, ⟨areaIndex (0,3,4),true,(10653/25000)⟩, ⟨areaIndex (1,7,9),true,(14327/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[23],⟨areaIndex (1,3,4),false,(3571/4000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(19601/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 237, 249, 36, 2, 3],⟨areaIndex (0,4,7),false,(481461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 238, 250, 37, 12, 239],⟨areaIndex (3,5,7),true,(8707/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 250, 5],⟨areaIndex (3,4,8),false,(110057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 244, 25, 248, 22],⟨areaIndex (0,8,9),true,(42447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 230, 22, 241, 240, 1],⟨areaIndex (4,7,8),false,(260837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 241, 257, 251, 32],⟨areaIndex (0,5,8),true,(32259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[214, 11, 23, 242, 31, 251],⟨areaIndex (0,4,8),true,(52899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[215, 12, 24, 243, 8, 7],⟨areaIndex (1,3,8),false,(503679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[216, 13, 25, 244, 216],⟨areaIndex (1,8,9),false,(520891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[217, 14, 26, 245, 43, 237],⟨areaIndex (3,4,8),true,(227351/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(227351/1000000)⟩, ⟨areaIndex (1,8,9),false,(520891/1000000)⟩, ⟨areaIndex (1,3,8),false,(503679/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(52899/500000)⟩, ⟨areaIndex (0,5,8),true,(32259/250000)⟩, ⟨areaIndex (4,7,8),false,(260837/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(42447/250000)⟩, ⟨areaIndex (3,4,8),false,(110057/250000)⟩, ⟨areaIndex (3,5,7),true,(8707/50000)⟩,
   ⟨areaIndex (0,4,7),false,(481461/1000000)⟩, ⟨areaIndex (1,3,9),true,(19601/125000)⟩, ⟨areaIndex (1,3,4),false,(3571/4000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[187, 8, 242, 243, 265, 42, 262],⟨areaIndex (0,1,7),true,(21929/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 226, 231, 27, 256, 7],⟨areaIndex (0,7,9),true,(41071/250000)⟩⟩,
   .regular ⟨.polynomial 49,[238, 28],⟨areaIndex (1,3,4),true,(86783/125000)⟩⟩, .regular ⟨.polynomial 28,[31, 228],⟨areaIndex (1,4,9),true,(88677/125000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 263, 251],⟨areaIndex (0,1,3),true,(45179/125000)⟩⟩, .regular ⟨.polynomial 42,[263, 8, 5],⟨areaIndex (0,3,4),true,(426149/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 264, 9],⟨areaIndex (3,4,8),false,(13757/31250)⟩⟩, .regular ⟨.polynomial 30,[265, 11, 32],⟨areaIndex (0,3,5),true,(76189/200000)⟩⟩,
   .regular ⟨.polynomial 31,[267, 6, 38],⟨areaIndex (0,3,9),true,(358837/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 260, 237],⟨areaIndex (0,5,7),true,(78759/250000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 8, 265, 261, 19],⟨areaIndex (0,8,9),true,(85077/500000)⟩⟩, .regular ⟨.polynomial 50,[6, 44, 273, 8, 231],⟨areaIndex (0,1,4),true,(53843/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(53843/500000)⟩, ⟨areaIndex (0,8,9),true,(85077/500000)⟩, ⟨areaIndex (0,5,7),true,(78759/250000)⟩,
   ⟨areaIndex (0,3,9),true,(358837/1000000)⟩, ⟨areaIndex (0,3,5),true,(76189/200000)⟩, ⟨areaIndex (3,4,8),false,(13757/31250)⟩,
   ⟨areaIndex (0,3,4),true,(426149/1000000)⟩, ⟨areaIndex (0,1,3),true,(45179/125000)⟩, ⟨areaIndex (1,4,9),true,(88677/125000)⟩,
   ⟨areaIndex (1,3,4),true,(86783/125000)⟩, ⟨areaIndex (0,7,9),true,(41071/250000)⟩, ⟨areaIndex (0,1,7),true,(21929/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[4, 259, 271, 260, 26],⟨areaIndex (3,5,7),true,(174199/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 252, 269, 10, 26],⟨areaIndex (1,4,5),true,(116711/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 29, 269, 260, 232],⟨areaIndex (0,4,8),true,(21187/200000)⟩⟩, .regular ⟨.polynomial 5,[12, 30, 261, 253, 233],⟨areaIndex (3,4,8),true,(227361/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 241, 252, 246, 21],⟨areaIndex (3,7,9),true,(51259/500000)⟩⟩, .regular ⟨.polynomial 36,[272, 242, 6, 247, 33],⟨areaIndex (0,7,9),true,(82177/500000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 276, 44, 13, 264, 277, 31],⟨areaIndex (1,7,8),true,(27539/250000)⟩⟩, .regular ⟨.polynomial 8,[265, 10, 34, 14, 15, 277, 32],⟨areaIndex (1,8,9),true,(31407/100000)⟩⟩,
   .regular ⟨.polynomial 37,[245, 14, 35, 279, 250, 278, 243],⟨areaIndex (4,7,8),true,(23617/250000)⟩⟩, .regular ⟨.polynomial 38,[8, 267, 249, 18, 257, 7, 38],⟨areaIndex (3,5,8),true,(40039/250000)⟩⟩,
   .regular ⟨.polynomial 39,[268, 5, 37, 269, 18, 258, 23],⟨areaIndex (3,4,7),true,(48757/250000)⟩⟩, .regular ⟨.polynomial 46,[20, 248, 269, 6, 42, 253, 16],⟨areaIndex (1,7,9),true,(46153/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(46153/200000)⟩, ⟨areaIndex (3,4,7),true,(48757/250000)⟩, ⟨areaIndex (3,5,8),true,(40039/250000)⟩,
   ⟨areaIndex (4,7,8),true,(23617/250000)⟩, ⟨areaIndex (1,8,9),true,(31407/100000)⟩, ⟨areaIndex (1,7,8),true,(27539/250000)⟩,
   ⟨areaIndex (0,7,9),true,(82177/500000)⟩, ⟨areaIndex (3,7,9),true,(51259/500000)⟩, ⟨areaIndex (3,4,8),true,(227361/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(21187/200000)⟩, ⟨areaIndex (1,4,5),true,(116711/1000000)⟩, ⟨areaIndex (3,5,7),true,(174199/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[282, 9, 8],⟨areaIndex (0,3,4),true,(53287/125000)⟩⟩, .regular ⟨.polynomial 15,[283, 29, 3],⟨areaIndex (0,3,5),true,(23887/62500)⟩⟩,
   .regular ⟨.polynomial 16,[285, 8, 9],⟨areaIndex (0,3,9),true,(5623/15625)⟩⟩, .regular ⟨.polynomial 18,[274, 8, 263],⟨areaIndex (1,3,8),true,(74039/250000)⟩⟩,
   .regular ⟨.polynomial 47,[274, 9, 7],⟨areaIndex (1,4,7),true,(37203/125000)⟩⟩, .regular ⟨.polynomial 48,[247, 5, 259],⟨areaIndex (1,4,7),false,(28527/50000)⟩⟩,
   .regular ⟨.polynomial 51,[276, 248, 10],⟨areaIndex (4,8,9),false,(97447/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 261, 256],⟨areaIndex (4,8,9),true,(70117/250000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(71713/125000)⟩⟩, .regular ⟨.polynomial 20,[28],⟨areaIndex (0,3,4),false,(79821/125000)⟩⟩,
   .regular ⟨.polynomial 21,[31],⟨areaIndex (0,1,4),false,(38217/125000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (1,3,4),false,(446157/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(446157/500000)⟩, ⟨areaIndex (0,1,4),false,(38217/125000)⟩, ⟨areaIndex (0,3,4),false,(79821/125000)⟩,
   ⟨areaIndex (0,1,3),false,(71713/125000)⟩, ⟨areaIndex (4,8,9),true,(70117/250000)⟩, ⟨areaIndex (4,8,9),false,(97447/200000)⟩,
   ⟨areaIndex (1,4,7),false,(28527/50000)⟩, ⟨areaIndex (1,4,7),true,(37203/125000)⟩, ⟨areaIndex (1,3,8),true,(74039/250000)⟩,
   ⟨areaIndex (0,3,9),true,(5623/15625)⟩, ⟨areaIndex (0,3,5),true,(23887/62500)⟩, ⟨areaIndex (0,3,4),true,(53287/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(158053/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 284, 296, 36, 2, 3],⟨areaIndex (0,4,7),false,(4811/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 285, 297, 37, 12, 286],⟨areaIndex (3,5,7),true,(34891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 297, 5],⟨areaIndex (3,4,8),false,(439633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 291, 25, 295, 22],⟨areaIndex (0,8,9),true,(21293/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 277, 22, 288, 287, 1],⟨areaIndex (4,7,8),false,(260113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 288, 304, 298, 32],⟨areaIndex (0,5,8),true,(16149/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[261, 11, 23, 289, 31, 298],⟨areaIndex (0,4,8),true,(52971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[262, 12, 24, 290, 8, 7],⟨areaIndex (1,3,8),false,(251621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[263, 13, 25, 291, 263],⟨areaIndex (1,8,9),false,(520837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[264, 14, 26, 292, 43, 284],⟨areaIndex (3,4,8),true,(227403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[234, 8, 289, 290, 312, 42, 309],⟨areaIndex (0,1,7),true,(175571/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(175571/1000000)⟩, ⟨areaIndex (3,4,8),true,(227403/1000000)⟩, ⟨areaIndex (1,8,9),false,(520837/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(251621/500000)⟩, ⟨areaIndex (0,4,8),true,(52971/500000)⟩, ⟨areaIndex (0,5,8),true,(16149/125000)⟩,
   ⟨areaIndex (4,7,8),false,(260113/1000000)⟩, ⟨areaIndex (0,8,9),true,(21293/125000)⟩, ⟨areaIndex (3,4,8),false,(439633/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34891/200000)⟩, ⟨areaIndex (0,4,7),false,(4811/10000)⟩, ⟨areaIndex (1,3,9),true,(158053/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 273, 278, 27, 303, 7],⟨areaIndex (0,7,9),true,(164979/1000000)⟩⟩, .regular ⟨.polynomial 49,[285, 28],⟨areaIndex (1,3,4),true,(347159/500000)⟩⟩,
   .regular ⟨.polynomial 28,[31, 275],⟨areaIndex (1,4,9),true,(355003/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 310, 298],⟨areaIndex (0,1,3),true,(361571/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[310, 8, 5],⟨areaIndex (0,3,4),true,(85269/200000)⟩⟩, .regular ⟨.polynomial 42,[19, 311, 9],⟨areaIndex (3,4,8),false,(219813/500000)⟩⟩,
   .regular ⟨.polynomial 30,[312, 11, 32],⟨areaIndex (0,3,5),true,(95587/250000)⟩⟩, .regular ⟨.polynomial 31,[314, 6, 38],⟨areaIndex (0,3,9),true,(360497/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 307, 284],⟨areaIndex (0,5,7),true,(39399/125000)⟩⟩, .regular ⟨.polynomial 35,[13, 8, 312, 308, 19],⟨areaIndex (0,8,9),true,(42621/250000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 44, 320, 8, 278],⟨areaIndex (0,1,4),true,(10783/100000)⟩⟩, .regular ⟨.polynomial 2,[4, 306, 318, 307, 26],⟨areaIndex (3,5,7),true,(2181/12500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(2181/12500)⟩, ⟨areaIndex (0,1,4),true,(10783/100000)⟩, ⟨areaIndex (0,8,9),true,(42621/250000)⟩,
   ⟨areaIndex (0,5,7),true,(39399/125000)⟩, ⟨areaIndex (0,3,9),true,(360497/1000000)⟩, ⟨areaIndex (0,3,5),true,(95587/250000)⟩,
   ⟨areaIndex (3,4,8),false,(219813/500000)⟩, ⟨areaIndex (0,3,4),true,(85269/200000)⟩, ⟨areaIndex (0,1,3),true,(361571/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(355003/500000)⟩, ⟨areaIndex (1,3,4),true,(347159/500000)⟩, ⟨areaIndex (0,7,9),true,(164979/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[1, 299, 316, 10, 26],⟨areaIndex (1,4,5),true,(116823/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 29, 316, 307, 279],⟨areaIndex (0,4,8),true,(105987/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 30, 308, 300, 280],⟨areaIndex (3,4,8),true,(11371/50000)⟩⟩, .regular ⟨.polynomial 44,[40, 288, 299, 293, 21],⟨areaIndex (3,7,9),true,(5149/50000)⟩⟩,
   .regular ⟨.polynomial 36,[319, 289, 6, 294, 33],⟨areaIndex (0,7,9),true,(82503/500000)⟩⟩, .regular ⟨.polynomial 45,[36, 323, 44, 13, 311, 324, 31],⟨areaIndex (1,7,8),true,(110379/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[312, 10, 34, 14, 15, 324, 32],⟨areaIndex (1,8,9),true,(314713/1000000)⟩⟩, .regular ⟨.polynomial 37,[292, 14, 35, 326, 297, 325, 290],⟨areaIndex (4,7,8),true,(94497/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 314, 296, 18, 304, 7, 38],⟨areaIndex (3,5,8),true,(160659/1000000)⟩⟩, .regular ⟨.polynomial 39,[315, 5, 37, 316, 18, 305, 23],⟨areaIndex (3,4,7),true,(39049/200000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 295, 316, 6, 42, 300, 16],⟨areaIndex (1,7,9),true,(231313/1000000)⟩⟩, .regular ⟨.polynomial 14,[329, 9, 8],⟨areaIndex (0,3,4),true,(426407/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(426407/1000000)⟩, ⟨areaIndex (1,7,9),true,(231313/1000000)⟩, ⟨areaIndex (3,4,7),true,(39049/200000)⟩,
   ⟨areaIndex (3,5,8),true,(160659/1000000)⟩, ⟨areaIndex (4,7,8),true,(94497/1000000)⟩, ⟨areaIndex (1,8,9),true,(314713/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(110379/1000000)⟩, ⟨areaIndex (0,7,9),true,(82503/500000)⟩, ⟨areaIndex (3,7,9),true,(5149/50000)⟩,
   ⟨areaIndex (3,4,8),true,(11371/50000)⟩, ⟨areaIndex (0,4,8),true,(105987/1000000)⟩, ⟨areaIndex (1,4,5),true,(116823/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 15,[330, 29, 3],⟨areaIndex (0,3,5),true,(382851/1000000)⟩⟩, .regular ⟨.polynomial 16,[332, 8, 9],⟨areaIndex (0,3,9),true,(180493/500000)⟩⟩,
   .regular ⟨.polynomial 18,[321, 8, 310],⟨areaIndex (1,3,8),true,(296379/1000000)⟩⟩, .regular ⟨.polynomial 47,[321, 9, 7],⟨areaIndex (1,4,7),true,(74469/250000)⟩⟩,
   .regular ⟨.polynomial 48,[294, 5, 306],⟨areaIndex (1,4,7),false,(71249/125000)⟩⟩, .regular ⟨.polynomial 51,[323, 295, 10],⟨areaIndex (4,8,9),false,(7603/15625)⟩⟩,
   .regular ⟨.polynomial 41,[10, 308, 303],⟨areaIndex (4,8,9),true,(280497/1000000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(573593/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (0,3,4),false,(638429/1000000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (0,1,4),false,(152841/500000)⟩⟩,
   .regular ⟨.polynomial 21,[23],⟨areaIndex (1,3,4),false,(89217/100000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [9, 3] ⟨areaIndex (1,3,9),true,(79291/500000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(79291/500000)⟩, ⟨areaIndex (1,3,4),false,(89217/100000)⟩, ⟨areaIndex (0,1,4),false,(152841/500000)⟩,
   ⟨areaIndex (0,3,4),false,(638429/1000000)⟩, ⟨areaIndex (0,1,3),false,(573593/1000000)⟩, ⟨areaIndex (4,8,9),true,(280497/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(7603/15625)⟩, ⟨areaIndex (1,4,7),false,(71249/125000)⟩, ⟨areaIndex (1,4,7),true,(74469/250000)⟩,
   ⟨areaIndex (1,3,8),true,(296379/1000000)⟩, ⟨areaIndex (0,3,9),true,(180493/500000)⟩, ⟨areaIndex (0,3,5),true,(382851/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 331, 343, 36, 2, 3],⟨areaIndex (0,4,7),false,(480967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 332, 344, 37, 12, 333],⟨areaIndex (3,5,7),true,(43649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 23, 24, 344, 5],⟨areaIndex (3,4,8),false,(219721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 19, 338, 25, 342, 22],⟨areaIndex (0,8,9),true,(170553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[43, 324, 22, 335, 334, 1],⟨areaIndex (4,7,8),false,(259837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[12, 21, 23, 335, 351, 345, 32],⟨areaIndex (0,5,8),true,(32313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[308, 11, 23, 336, 31, 345],⟨areaIndex (0,4,8),true,(10599/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[309, 12, 24, 337, 8, 7],⟨areaIndex (1,3,8),false,(251537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[310, 13, 25, 338, 310],⟨areaIndex (1,8,9),false,(65101/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[311, 14, 26, 339, 43, 331],⟨areaIndex (3,4,8),true,(113721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[281, 8, 336, 337, 359, 42, 356],⟨areaIndex (0,1,7),true,(87807/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[17, 320, 325, 27, 350, 7],⟨areaIndex (0,7,9),true,(165237/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(165237/1000000)⟩, ⟨areaIndex (0,1,7),true,(87807/500000)⟩, ⟨areaIndex (3,4,8),true,(113721/500000)⟩,
   ⟨areaIndex (1,8,9),false,(65101/125000)⟩, ⟨areaIndex (1,3,8),false,(251537/500000)⟩, ⟨areaIndex (0,4,8),true,(10599/100000)⟩,
   ⟨areaIndex (0,5,8),true,(32313/250000)⟩, ⟨areaIndex (4,7,8),false,(259837/1000000)⟩, ⟨areaIndex (0,8,9),true,(170553/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(219721/500000)⟩, ⟨areaIndex (3,5,7),true,(43649/250000)⟩, ⟨areaIndex (0,4,7),false,(480967/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[332, 28],⟨areaIndex (1,3,4),true,(694347/1000000)⟩⟩, .regular ⟨.polynomial 28,[31, 322],⟨areaIndex (1,4,9),true,(710229/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 357, 345],⟨areaIndex (0,1,3),true,(180807/500000)⟩⟩, .regular ⟨.polynomial 42,[357, 8, 5],⟨areaIndex (0,3,4),true,(6663/15625)⟩⟩,
   .regular ⟨.polynomial 42,[19, 358, 9],⟨areaIndex (3,4,8),false,(439439/1000000)⟩⟩, .regular ⟨.polynomial 30,[359, 11, 32],⟨areaIndex (0,3,5),true,(382911/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[361, 6, 38],⟨areaIndex (0,3,9),true,(361217/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 354, 331],⟨areaIndex (0,5,7),true,(78813/250000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 8, 359, 355, 19],⟨areaIndex (0,8,9),true,(34121/200000)⟩⟩, .regular ⟨.polynomial 50,[6, 44, 367, 8, 325],⟨areaIndex (0,1,4),true,(107879/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 353, 365, 354, 26],⟨areaIndex (3,5,7),true,(34921/200000)⟩⟩, .regular ⟨.polynomial 43,[1, 346, 363, 10, 26],⟨areaIndex (1,4,5),true,(5843/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(5843/50000)⟩, ⟨areaIndex (3,5,7),true,(34921/200000)⟩, ⟨areaIndex (0,1,4),true,(107879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(34121/200000)⟩, ⟨areaIndex (0,5,7),true,(78813/250000)⟩, ⟨areaIndex (0,3,9),true,(361217/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(382911/1000000)⟩, ⟨areaIndex (3,4,8),false,(439439/1000000)⟩, ⟨areaIndex (0,3,4),true,(6663/15625)⟩,
   ⟨areaIndex (0,1,3),true,(180807/500000)⟩, ⟨areaIndex (1,4,9),true,(710229/1000000)⟩, ⟨areaIndex (1,3,4),true,(694347/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 4,[2, 29, 363, 354, 326],⟨areaIndex (0,4,8),true,(53003/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 30, 355, 347, 327],⟨areaIndex (3,4,8),true,(227451/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 335, 346, 340, 21],⟨areaIndex (3,7,9),true,(103167/1000000)⟩⟩, .regular ⟨.polynomial 36,[366, 336, 6, 341, 33],⟨areaIndex (0,7,9),true,(165247/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 370, 44, 13, 358, 371, 31],⟨areaIndex (1,7,8),true,(110463/1000000)⟩⟩, .regular ⟨.polynomial 8,[359, 10, 34, 14, 15, 371, 32],⟨areaIndex (1,8,9),true,(157477/500000)⟩⟩,
   .regular ⟨.polynomial 37,[339, 14, 35, 373, 344, 372, 337],⟨areaIndex (4,7,8),true,(94511/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 361, 343, 18, 351, 7, 38],⟨areaIndex (3,5,8),true,(32169/200000)⟩⟩,
   .regular ⟨.polynomial 39,[362, 5, 37, 363, 18, 352, 23],⟨areaIndex (3,4,7),true,(39067/200000)⟩⟩, .regular ⟨.polynomial 46,[20, 342, 363, 6, 42, 347, 16],⟨areaIndex (1,7,9),true,(14469/62500)⟩⟩,
   .regular ⟨.polynomial 14,[376, 9, 8],⟨areaIndex (0,3,4),true,(426457/1000000)⟩⟩, .regular ⟨.polynomial 15,[377, 29, 3],⟨areaIndex (0,3,5),true,(383097/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(383097/1000000)⟩, ⟨areaIndex (0,3,4),true,(426457/1000000)⟩, ⟨areaIndex (1,7,9),true,(14469/62500)⟩,
   ⟨areaIndex (3,4,7),true,(39067/200000)⟩, ⟨areaIndex (3,5,8),true,(32169/200000)⟩, ⟨areaIndex (4,7,8),true,(94511/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(157477/500000)⟩, ⟨areaIndex (1,7,8),true,(110463/1000000)⟩, ⟨areaIndex (0,7,9),true,(165247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(103167/1000000)⟩, ⟨areaIndex (3,4,8),true,(227451/1000000)⟩, ⟨areaIndex (0,4,8),true,(53003/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 18,[367, 7, 356],⟨areaIndex (1,3,8),true,(296463/1000000)⟩⟩, .regular ⟨.polynomial 47,[367, 8, 6],⟨areaIndex (1,4,7),true,(148987/500000)⟩⟩,
   .regular ⟨.polynomial 48,[340, 4, 352],⟨areaIndex (1,4,7),false,(569801/1000000)⟩⟩, .regular ⟨.polynomial 51,[369, 341, 9],⟨areaIndex (4,8,9),false,(486351/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 354, 349],⟨areaIndex (4,8,9),true,(280511/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (0,1,3),false,(573543/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (0,3,4),false,(319193/500000)⟩⟩, .regular ⟨.polynomial 21,[30],⟨areaIndex (0,1,4),false,(305653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 375, 387, 33, 0, 1],⟨areaIndex (0,4,7),false,(12023/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 376, 388, 34, 9, 377],⟨areaIndex (3,5,7),true,(174651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[3, 20, 21, 388, 3],⟨areaIndex (3,4,8),false,(21969/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[2, 16, 382, 22, 386, 19],⟨areaIndex (0,8,9),true,(170629/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(170629/1000000)⟩, ⟨areaIndex (3,4,8),false,(21969/50000)⟩, ⟨areaIndex (3,5,7),true,(174651/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(12023/25000)⟩, ⟨areaIndex (0,1,4),false,(305653/1000000)⟩, ⟨areaIndex (0,3,4),false,(319193/500000)⟩,
   ⟨areaIndex (0,1,3),false,(573543/1000000)⟩, ⟨areaIndex (4,8,9),true,(280511/1000000)⟩, ⟨areaIndex (4,8,9),false,(486351/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(569801/1000000)⟩, ⟨areaIndex (1,4,7),true,(148987/500000)⟩, ⟨areaIndex (1,3,8),true,(296463/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[40, 368, 19, 379, 378, 1],⟨areaIndex (4,7,8),false,(129869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 18, 20, 379, 395, 389, 29],⟨areaIndex (0,5,8),true,(64637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[352, 9, 20, 380, 28, 389],⟨areaIndex (0,4,8),true,(106007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[353, 10, 21, 381, 38, 373],⟨areaIndex (3,4,8),true,(113731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[323, 6, 378, 379, 401, 37, 398],⟨areaIndex (0,1,7),true,(175627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[13, 362, 367, 22, 392, 5],⟨areaIndex (0,7,9),true,(82667/500000)⟩⟩,
   .regular ⟨.polynomial 49,[374, 23],⟨areaIndex (1,3,4),true,(694361/1000000)⟩⟩, .regular ⟨.polynomial 28,[26, 364],⟨areaIndex (1,4,9),true,(710313/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 399, 387],⟨areaIndex (0,1,3),true,(361627/1000000)⟩⟩, .regular ⟨.polynomial 42,[399, 6, 5],⟨areaIndex (0,3,4),true,(426469/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 400, 7],⟨areaIndex (3,4,8),false,(439379/1000000)⟩⟩, .regular ⟨.polynomial 30,[401, 9, 27],⟨areaIndex (0,3,5),true,(383119/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(383119/1000000)⟩, ⟨areaIndex (3,4,8),false,(439379/1000000)⟩, ⟨areaIndex (0,3,4),true,(426469/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(361627/1000000)⟩, ⟨areaIndex (1,4,9),true,(710313/1000000)⟩, ⟨areaIndex (1,3,4),true,(694361/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(82667/500000)⟩, ⟨areaIndex (0,1,7),true,(175627/1000000)⟩, ⟨areaIndex (3,4,8),true,(113731/500000)⟩,
   ⟨areaIndex (0,4,8),true,(106007/1000000)⟩, ⟨areaIndex (0,5,8),true,(64637/500000)⟩, ⟨areaIndex (4,7,8),false,(129869/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 31,[403, 6, 33],⟨areaIndex (0,3,9),true,(361501/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 396, 373],⟨areaIndex (0,5,7),true,(157637/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 8, 401, 397, 17],⟨areaIndex (0,8,9),true,(170649/1000000)⟩⟩, .regular ⟨.polynomial 50,[6, 39, 409, 8, 367],⟨areaIndex (0,1,4),true,(21579/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 395, 407, 396, 22],⟨areaIndex (3,5,7),true,(87327/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 388, 405, 10, 22],⟨areaIndex (1,4,5),true,(14609/125000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 25, 405, 396, 368],⟨areaIndex (0,4,8),true,(26503/250000)⟩⟩, .regular ⟨.polynomial 5,[12, 26, 397, 389, 369],⟨areaIndex (3,4,8),true,(227467/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 377, 388, 382, 19],⟨areaIndex (3,7,9),true,(103239/1000000)⟩⟩, .regular ⟨.polynomial 36,[408, 378, 6, 383, 29],⟨areaIndex (0,7,9),true,(82669/500000)⟩⟩,
   .regular ⟨.polynomial 45,[32, 412, 39, 13, 400, 413, 27],⟨areaIndex (1,7,8),true,(55247/500000)⟩⟩, .regular ⟨.polynomial 8,[401, 10, 30, 14, 15, 413, 28],⟨areaIndex (1,8,9),true,(315043/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(315043/1000000)⟩, ⟨areaIndex (1,7,8),true,(55247/500000)⟩, ⟨areaIndex (0,7,9),true,(82669/500000)⟩,
   ⟨areaIndex (3,7,9),true,(103239/1000000)⟩, ⟨areaIndex (3,4,8),true,(227467/1000000)⟩, ⟨areaIndex (0,4,8),true,(26503/250000)⟩,
   ⟨areaIndex (1,4,5),true,(14609/125000)⟩, ⟨areaIndex (3,5,7),true,(87327/500000)⟩, ⟨areaIndex (0,1,4),true,(21579/200000)⟩,
   ⟨areaIndex (0,8,9),true,(170649/1000000)⟩, ⟨areaIndex (0,5,7),true,(157637/500000)⟩, ⟨areaIndex (0,3,9),true,(361501/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[381, 14, 31, 415, 386, 414, 379],⟨areaIndex (4,7,8),true,(94517/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 403, 385, 18, 393, 7, 34],⟨areaIndex (3,5,8),true,(160911/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 383, 404, 5, 37, 388, 15],⟨areaIndex (1,7,9),true,(231571/1000000)⟩⟩, .regular ⟨.polynomial 14,[417, 8, 7],⟨areaIndex (0,3,4),true,(426479/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[418, 26, 2],⟨areaIndex (0,3,5),true,(76637/200000)⟩⟩, .regular ⟨.polynomial 48,[379, 2, 391],⟨areaIndex (1,4,7),false,(284867/500000)⟩⟩,
   .regular ⟨.polynomial 51,[408, 380, 6],⟨areaIndex (4,8,9),false,(243131/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 393, 388],⟨areaIndex (4,8,9),true,(280517/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,1,3),false,(573521/1000000)⟩⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (0,3,4),false,(638373/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (0,1,4),false,(305639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 414, 426, 30, 0, 1],⟨areaIndex (0,4,7),false,(240451/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(240451/500000)⟩, ⟨areaIndex (0,1,4),false,(305639/1000000)⟩, ⟨areaIndex (0,3,4),false,(638373/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(573521/1000000)⟩, ⟨areaIndex (4,8,9),true,(280517/1000000)⟩, ⟨areaIndex (4,8,9),false,(243131/500000)⟩,
   ⟨areaIndex (1,4,7),false,(284867/500000)⟩, ⟨areaIndex (0,3,5),true,(76637/200000)⟩, ⟨areaIndex (0,3,4),true,(426479/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(231571/1000000)⟩, ⟨areaIndex (3,5,8),true,(160911/1000000)⟩, ⟨areaIndex (4,7,8),true,(94517/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 415, 427, 31, 7, 416],⟨areaIndex (3,5,7),true,(10917/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[1, 12, 420, 18, 424, 15],⟨areaIndex (0,8,9),true,(85329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 13, 15, 416, 432, 426, 24],⟨areaIndex (0,5,8),true,(64641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[389, 7, 15, 417, 23, 426],⟨areaIndex (0,4,8),true,(106013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[359, 3, 414, 415, 437, 31, 434],⟨areaIndex (0,1,7),true,(175631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[10, 398, 403, 16, 428, 3],⟨areaIndex (0,7,9),true,(16537/100000)⟩⟩,
   .regular ⟨.polynomial 49,[410, 17],⟨areaIndex (1,3,4),true,(694367/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 400],⟨areaIndex (1,4,9),true,(88793/125000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 435, 423],⟨areaIndex (0,1,3),true,(361631/1000000)⟩⟩, .regular ⟨.polynomial 30,[435, 6, 19],⟨areaIndex (0,3,5),true,(383193/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[437, 4, 25],⟨areaIndex (0,3,9),true,(361609/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 5, 434, 430, 11],⟨areaIndex (0,8,9),true,(34133/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(34133/200000)⟩, ⟨areaIndex (0,3,9),true,(361609/1000000)⟩, ⟨areaIndex (0,3,5),true,(383193/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(361631/1000000)⟩, ⟨areaIndex (1,4,9),true,(88793/125000)⟩, ⟨areaIndex (1,3,4),true,(694367/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(16537/100000)⟩, ⟨areaIndex (0,1,7),true,(175631/1000000)⟩, ⟨areaIndex (0,4,8),true,(106013/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64641/500000)⟩, ⟨areaIndex (0,8,9),true,(85329/500000)⟩, ⟨areaIndex (3,5,7),true,(10917/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[3, 30, 442, 5, 400],⟨areaIndex (0,1,4),true,(107901/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 420, 437, 6, 15],⟨areaIndex (1,4,5),true,(29219/250000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 440, 415, 5, 428, 4, 16],⟨areaIndex (1,5,8),true,(62767/500000)⟩⟩, .regular ⟨.polynomial 8,[429, 4, 19, 6, 7, 441, 17],⟨areaIndex (1,8,9),true,(157537/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 4, 410],⟨areaIndex (0,5,9),true,(392947/1000000)⟩⟩, .regular ⟨.polynomial 53,[2, 1, 411],⟨areaIndex (1,5,9),true,(66701/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(66701/125000)⟩, ⟨areaIndex (0,5,9),true,(392947/1000000)⟩, ⟨areaIndex (1,8,9),true,(157537/500000)⟩,
   ⟨areaIndex (1,5,8),true,(62767/500000)⟩, ⟨areaIndex (1,4,5),true,(29219/250000)⟩, ⟨areaIndex (0,1,4),true,(107901/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(392947/1000000)⟩, ⟨areaIndex (1,5,9),true,(66701/125000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpmpStage0
