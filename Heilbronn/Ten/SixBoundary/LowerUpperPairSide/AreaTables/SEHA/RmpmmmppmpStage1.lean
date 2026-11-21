module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(658151/1000000)), ((21139/200000),(201211/500000)), ((138777/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((51339/200000),(339527/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((137203/250000),(881851/1000000)), ((35729/125000),(683183/1000000)), ((21133/200000),(54331/100000)), ((35147/125000),(845481/1000000)), ((716437/1000000),(1)), ((119863/1000000),(498197/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(813508359/1000000000)⟩, ⟨areaIndex (3,4,9),false,(122290845357/200000000000)⟩, ⟨areaIndex (2,5,9),false,(180361285069/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(237093739/250000000)⟩, ⟨areaIndex (2,3,4),false,(715552591/1000000000)⟩, ⟨areaIndex (1,4,5),false,(339527/500000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,4),false,(73060953429/125000000000)⟩, ⟨areaIndex (0,1,3),false,(379146656139/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(25762064217/200000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(43334097/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(358707185637/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(48719424923/125000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (813508359/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (122290845357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (180361285069/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237093739/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (715552591/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (339527/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (73060953429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (379146656139/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (25762064217/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (43334097/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (358707185637/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (48719424923/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 2 5 8 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 3 4 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 7 2 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 9 1 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,8,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 1 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 0 8 1 2 3 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 33, 46, 36, 11],⟨areaIndex (1,2,5),true,(108547/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 27, 33, 28, 8],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 20, 27, 22, 6],⟨areaIndex (3,5,9),true,(282683/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 33, 41, 37, 13],⟨areaIndex (3,4,8),true,(99553/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 16, 27, 1, 6],⟨areaIndex (3,5,8),true,(62951/500000)⟩⟩, .regular ⟨.polynomial 5,[30, 19, 27, 23, 5],⟨areaIndex (2,4,9),true,(110411/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 45, 18, 50, 28, 46, 15],⟨areaIndex (2,8,9),true,(6259/62500)⟩⟩, .regular ⟨.polynomial 7,[23, 32, 20, 34, 21, 33, 11],⟨areaIndex (5,7,9),true,(119027/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 21, 30, 27, 33, 24, 8],⟨areaIndex (2,4,7),true,(15233/125000)⟩⟩, .regular ⟨.polynomial 9,[45, 24, 36, 39, 8, 5, 15],⟨areaIndex (2,4,8),true,(1023/10000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 2, 36, 38, 42, 32, 10],⟨areaIndex (1,2,7),true,(104611/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 24, 53, 32, 54, 28, 15],⟨areaIndex (0,7,9),true,(66769/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(66769/500000)⟩, ⟨areaIndex (1,2,7),true,(104611/1000000)⟩, ⟨areaIndex (2,4,8),true,(1023/10000)⟩,
   ⟨areaIndex (2,4,7),true,(15233/125000)⟩, ⟨areaIndex (5,7,9),true,(119027/1000000)⟩, ⟨areaIndex (2,8,9),true,(6259/62500)⟩,
   ⟨areaIndex (2,4,9),true,(110411/1000000)⟩, ⟨areaIndex (3,5,8),true,(62951/500000)⟩, ⟨areaIndex (3,4,8),true,(99553/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(282683/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,2,5),true,(108547/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 4, 45, 33, 11, 29, 15],⟨areaIndex (1,7,9),true,(26273/250000)⟩⟩, .regular ⟨.polynomial 13,[33, 34, 37, 30, 40, 26, 17],⟨areaIndex (5,7,9),true,(138547/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 46, 40],⟨areaIndex (1,2,3),true,(290611/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 6, 34],⟨areaIndex (2,3,4),true,(38483/125000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 39, 31],⟨areaIndex (2,4,5),true,(2883/10000)⟩⟩, .regular ⟨.polynomial 17,[40, 10, 29],⟨areaIndex (2,5,9),true,(4471/15625)⟩⟩,
   .regular ⟨.polynomial 18,[16, 35, 4],⟨areaIndex (3,5,9),true,(202881/500000)⟩⟩, .regular ⟨.polynomial 19,[39],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(290611/1000000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,4,5),false,(86517/125000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (2,3,4),false,(7117/10000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(7117/10000)⟩, ⟨areaIndex (2,4,5),false,(86517/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(290611/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(202881/500000)⟩,
   ⟨areaIndex (2,5,9),true,(4471/15625)⟩, ⟨areaIndex (2,4,5),true,(2883/10000)⟩, ⟨areaIndex (2,3,4),true,(38483/125000)⟩,
   ⟨areaIndex (1,2,3),true,(290611/1000000)⟩, ⟨areaIndex (5,7,9),true,(138547/1000000)⟩, ⟨areaIndex (1,7,9),true,(26273/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[34, 54, 62, 69, 12, 11, 37],⟨areaIndex (7,8,9),true,(50687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[33, 42, 13, 66, 73, 10, 60],⟨areaIndex (1,2,7),true,(31631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[33, 52, 58, 0, 57, 9, 46],⟨areaIndex (4,5,7),true,(4503/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[32, 42, 56, 57, 12, 11, 54],⟨areaIndex (2,3,8),true,(17411/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[33, 43, 57, 58, 63, 22, 10],⟨areaIndex (2,8,9),true,(30459/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[34, 44, 58, 59, 61, 48, 27],⟨areaIndex (3,7,8),true,(52061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[8, 25, 53, 2, 8],⟨areaIndex (3,5,8),false,(23289/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 46, 54, 21, 79, 78, 77],⟨areaIndex (0,1,8),true,(14749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[34, 44, 3, 55, 16, 52, 50],⟨areaIndex (3,4,8),true,(72337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[35, 45, 4, 56, 60, 14],⟨areaIndex (3,5,8),true,(17721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[35, 47, 51, 53, 61, 17, 16],⟨areaIndex (2,5,7),true,(69701/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[36, 48, 52, 54, 1, 50, 47],⟨areaIndex (5,7,8),true,(100417/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(100417/1000000)⟩, ⟨areaIndex (2,5,7),true,(69701/200000)⟩, ⟨areaIndex (3,5,8),true,(17721/125000)⟩,
   ⟨areaIndex (3,4,8),true,(72337/500000)⟩, ⟨areaIndex (0,1,8),true,(14749/125000)⟩, ⟨areaIndex (3,5,8),false,(23289/50000)⟩,
   ⟨areaIndex (3,7,8),true,(52061/500000)⟩, ⟨areaIndex (2,8,9),true,(30459/250000)⟩, ⟨areaIndex (2,3,8),true,(17411/50000)⟩,
   ⟨areaIndex (4,5,7),true,(4503/31250)⟩, ⟨areaIndex (1,2,7),true,(31631/250000)⟩, ⟨areaIndex (7,8,9),true,(50687/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[16, 22, 53, 34, 21, 15, 71],⟨areaIndex (1,2,7),true,(151129/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 1],⟨areaIndex (2,3,5),true,(711389/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 76, 68],⟨areaIndex (0,1,4),true,(37999/125000)⟩⟩, .regular ⟨.polynomial 25,[79, 77, 6],⟨areaIndex (0,3,4),true,(165337/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 72, 66],⟨areaIndex (1,2,3),true,(337129/1000000)⟩⟩, .regular ⟨.polynomial 27,[64, 12, 53],⟨areaIndex (2,5,9),true,(76959/250000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 59, 17],⟨areaIndex (3,8,9),true,(4664/15625)⟩⟩, .regular ⟨.polynomial 29,[2, 8, 22, 69, 21],⟨areaIndex (1,2,7),true,(19917/125000)⟩⟩,
   .regular ⟨.polynomial 1,[77, 70, 76, 6, 51],⟨areaIndex (3,5,7),true,(35309/200000)⟩⟩, .regular ⟨.polynomial 30,[24, 11, 78, 68, 23],⟨areaIndex (1,5,8),true,(53783/500000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 58, 69, 27, 48],⟨areaIndex (3,5,8),true,(144009/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 59, 70, 4, 16],⟨areaIndex (2,8,9),true,(64563/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(64563/500000)⟩, ⟨areaIndex (3,5,8),true,(144009/1000000)⟩, ⟨areaIndex (1,5,8),true,(53783/500000)⟩,
   ⟨areaIndex (3,5,7),true,(35309/200000)⟩, ⟨areaIndex (1,2,7),true,(19917/125000)⟩, ⟨areaIndex (3,8,9),true,(4664/15625)⟩,
   ⟨areaIndex (2,5,9),true,(76959/250000)⟩, ⟨areaIndex (1,2,3),true,(337129/1000000)⟩, ⟨areaIndex (0,3,4),true,(165337/500000)⟩,
   ⟨areaIndex (0,1,4),true,(37999/125000)⟩, ⟨areaIndex (2,3,5),true,(711389/1000000)⟩, ⟨areaIndex (1,2,7),true,(151129/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[10, 61, 6, 67, 73, 21, 28],⟨areaIndex (2,4,7),true,(68723/500000)⟩⟩, .regular ⟨.polynomial 9,[8, 64, 11, 79, 28, 16, 55],⟨areaIndex (2,4,8),true,(140941/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[94, 63, 10, 71, 93, 67, 26],⟨areaIndex (0,7,9),true,(70507/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 37, 84, 72, 30, 68, 29],⟨areaIndex (1,7,9),true,(71719/500000)⟩⟩,
   .regular ⟨.polynomial 13,[72, 73, 35, 69, 14, 65, 28],⟨areaIndex (5,7,9),true,(2231/15625)⟩⟩, .regular ⟨.polynomial 14,[9, 85, 79],⟨areaIndex (1,2,3),true,(43167/125000)⟩⟩,
   .regular ⟨.polynomial 32,[84, 8, 69],⟨areaIndex (1,4,5),true,(146783/500000)⟩⟩, .regular ⟨.polynomial 15,[81, 6, 74],⟨areaIndex (2,3,4),true,(161723/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 79, 71],⟨areaIndex (2,4,5),true,(326941/1000000)⟩⟩, .regular ⟨.polynomial 17,[80, 9, 69],⟨areaIndex (2,5,9),true,(157563/500000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 75, 5],⟨areaIndex (3,5,9),true,(412329/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(43167/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(43167/125000)⟩, ⟨areaIndex (3,5,9),true,(412329/1000000)⟩, ⟨areaIndex (2,5,9),true,(157563/500000)⟩,
   ⟨areaIndex (2,4,5),true,(326941/1000000)⟩, ⟨areaIndex (2,3,4),true,(161723/500000)⟩, ⟨areaIndex (1,4,5),true,(146783/500000)⟩,
   ⟨areaIndex (1,2,3),true,(43167/125000)⟩, ⟨areaIndex (5,7,9),true,(2231/15625)⟩, ⟨areaIndex (1,7,9),true,(71719/500000)⟩,
   ⟨areaIndex (0,7,9),true,(70507/500000)⟩, ⟨areaIndex (2,4,8),true,(140941/1000000)⟩, ⟨areaIndex (2,4,7),true,(68723/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(338277/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(673059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[72, 92, 100, 30, 11, 10, 75],⟨areaIndex (7,8,9),true,(21733/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[70, 89, 95, 19, 8, 6, 83],⟨areaIndex (4,5,7),true,(75613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[69, 79, 18, 94, 10, 8, 26],⟨areaIndex (2,3,8),true,(189787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[70, 80, 19, 95, 97, 84, 20],⟨areaIndex (3,7,8),true,(104441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[44, 19, 89, 1, 91, 8],⟨areaIndex (2,8,9),true,(70707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[45, 20, 90, 2, 45],⟨areaIndex (3,5,8),false,(217213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 83, 91, 18, 116, 29, 114],⟨areaIndex (0,1,8),true,(122003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[71, 81, 2, 92, 13, 89, 87],⟨areaIndex (3,4,8),true,(146683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[72, 82, 3, 93, 32, 11],⟨areaIndex (3,5,8),true,(18107/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[72, 84, 88, 90, 33, 14, 13],⟨areaIndex (2,5,7),true,(377193/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(377193/1000000)⟩, ⟨areaIndex (3,5,8),true,(18107/125000)⟩, ⟨areaIndex (3,4,8),true,(146683/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122003/1000000)⟩, ⟨areaIndex (3,5,8),false,(217213/500000)⟩, ⟨areaIndex (2,8,9),true,(70707/500000)⟩,
   ⟨areaIndex (3,7,8),true,(104441/1000000)⟩, ⟨areaIndex (2,3,8),true,(189787/500000)⟩, ⟨areaIndex (4,5,7),true,(75613/500000)⟩,
   ⟨areaIndex (7,8,9),true,(21733/200000)⟩, ⟨areaIndex (2,3,4),false,(673059/1000000)⟩, ⟨areaIndex (2,4,5),false,(338277/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[73, 85, 89, 91, 1, 87, 84],⟨areaIndex (5,7,8),true,(100887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[53, 20, 90, 28, 19, 13, 108],⟨areaIndex (1,2,7),true,(84293/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 1],⟨areaIndex (2,3,5),true,(356089/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 113, 105],⟨areaIndex (0,1,4),true,(308003/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 108, 102],⟨areaIndex (1,2,3),true,(177293/500000)⟩⟩, .regular ⟨.polynomial 27,[100, 10, 89],⟨areaIndex (2,5,9),true,(163707/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 95, 15],⟨areaIndex (3,8,9),true,(153053/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 7, 19, 105, 57],⟨areaIndex (1,2,7),true,(18287/100000)⟩⟩,
   .regular ⟨.polynomial 1,[113, 106, 112, 5, 87],⟨areaIndex (3,5,7),true,(176651/1000000)⟩⟩, .regular ⟨.polynomial 30,[21, 10, 114, 104, 59],⟨areaIndex (1,5,8),true,(7331/62500)⟩⟩,
   .regular ⟨.polynomial 4,[7, 94, 105, 23, 84],⟨areaIndex (3,5,8),true,(144957/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 95, 106, 4, 15],⟨areaIndex (2,8,9),true,(146787/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(146787/1000000)⟩, ⟨areaIndex (3,5,8),true,(144957/1000000)⟩, ⟨areaIndex (1,5,8),true,(7331/62500)⟩,
   ⟨areaIndex (3,5,7),true,(176651/1000000)⟩, ⟨areaIndex (1,2,7),true,(18287/100000)⟩, ⟨areaIndex (3,8,9),true,(153053/500000)⟩,
   ⟨areaIndex (2,5,9),true,(163707/500000)⟩, ⟨areaIndex (1,2,3),true,(177293/500000)⟩, ⟨areaIndex (0,1,4),true,(308003/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(356089/500000)⟩, ⟨areaIndex (1,2,7),true,(84293/500000)⟩, ⟨areaIndex (5,7,8),true,(100887/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[9, 97, 6, 103, 109, 20, 64],⟨areaIndex (2,4,7),true,(70347/500000)⟩⟩, .regular ⟨.polynomial 9,[8, 100, 10, 115, 25, 15, 91],⟨areaIndex (2,4,8),true,(151351/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[106, 107, 29, 103, 11, 99, 24],⟨areaIndex (5,7,9),true,(15643/100000)⟩⟩, .regular ⟨.polynomial 14,[7, 119, 113],⟨areaIndex (1,2,3),true,(36887/100000)⟩⟩,
   .regular ⟨.polynomial 32,[118, 6, 103],⟨areaIndex (1,4,5),true,(4739/15625)⟩⟩, .regular ⟨.polynomial 15,[115, 4, 108],⟨areaIndex (2,3,4),true,(163347/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 113, 105],⟨areaIndex (2,4,5),true,(337351/1000000)⟩⟩, .regular ⟨.polynomial 17,[114, 7, 103],⟨areaIndex (2,5,9),true,(332787/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 109, 5],⟨areaIndex (3,5,9),true,(426081/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(36887/100000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(336653/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(662649/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(662649/1000000)⟩, ⟨areaIndex (2,4,5),false,(336653/500000)⟩, ⟨areaIndex (1,2,5),true,(36887/100000)⟩,
   ⟨areaIndex (3,5,9),true,(426081/1000000)⟩, ⟨areaIndex (2,5,9),true,(332787/1000000)⟩, ⟨areaIndex (2,4,5),true,(337351/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(163347/500000)⟩, ⟨areaIndex (1,4,5),true,(4739/15625)⟩, ⟨areaIndex (1,2,3),true,(36887/100000)⟩,
   ⟨areaIndex (5,7,9),true,(15643/100000)⟩, ⟨areaIndex (2,4,8),true,(151351/1000000)⟩, ⟨areaIndex (2,4,7),true,(70347/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[103, 122, 128, 16, 7, 5, 116],⟨areaIndex (4,5,7),true,(6157/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[102, 112, 15, 127, 9, 7, 22],⟨areaIndex (2,3,8),true,(24079/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[103, 113, 16, 128, 130, 117, 17],⟨areaIndex (3,7,8),true,(13057/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[77, 18, 27, 125, 11, 5],⟨areaIndex (1,2,7),true,(191223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[78, 17, 123, 2, 125, 8],⟨areaIndex (2,8,9),true,(37723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 116, 124, 15, 149, 25, 147],⟨areaIndex (0,1,8),true,(122697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[104, 114, 1, 125, 12, 122, 120],⟨areaIndex (3,4,8),true,(147101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[105, 115, 2, 126, 28, 10],⟨areaIndex (3,5,8),true,(14673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[105, 117, 121, 123, 29, 13, 12],⟨areaIndex (2,5,7),true,(78237/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[106, 118, 122, 124, 1, 120, 117],⟨areaIndex (5,7,8),true,(25293/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 0],⟨areaIndex (2,3,5),true,(356239/500000)⟩⟩, .regular ⟨.polynomial 24,[5, 145, 137],⟨areaIndex (0,1,4),true,(308697/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(308697/1000000)⟩, ⟨areaIndex (2,3,5),true,(356239/500000)⟩, ⟨areaIndex (5,7,8),true,(25293/250000)⟩,
   ⟨areaIndex (2,5,7),true,(78237/200000)⟩, ⟨areaIndex (3,5,8),true,(14673/100000)⟩, ⟨areaIndex (3,4,8),true,(147101/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122697/1000000)⟩, ⟨areaIndex (2,8,9),true,(37723/250000)⟩, ⟨areaIndex (1,2,7),true,(191223/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(13057/125000)⟩, ⟨areaIndex (2,3,8),true,(24079/62500)⟩, ⟨areaIndex (4,5,7),true,(6157/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[8, 140, 134],⟨areaIndex (1,2,3),true,(377223/1000000)⟩⟩, .regular ⟨.polynomial 27,[132, 8, 121],⟨areaIndex (2,5,9),true,(84223/250000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 5, 16, 136, 88],⟨areaIndex (1,2,7),true,(50129/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 1, 136, 134, 89],⟨areaIndex (2,8,9),true,(38159/250000)⟩⟩,
   .regular ⟨.polynomial 1,[145, 138, 144, 5, 119],⟨areaIndex (3,5,7),true,(176691/1000000)⟩⟩, .regular ⟨.polynomial 30,[19, 9, 146, 136, 91],⟨areaIndex (1,5,8),true,(15227/125000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 126, 137, 21, 116],⟨areaIndex (3,5,8),true,(146769/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 128, 5, 134, 140, 18, 95],⟨areaIndex (2,4,7),true,(17771/125000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 131, 9, 146, 22, 13, 122],⟨areaIndex (2,4,8),true,(39287/250000)⟩⟩, .regular ⟨.polynomial 13,[137, 138, 26, 134, 10, 130, 21],⟨areaIndex (5,7,9),true,(160391/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 150, 144],⟨areaIndex (1,2,3),true,(96629/250000)⟩⟩, .regular ⟨.polynomial 32,[149, 5, 134],⟨areaIndex (1,4,5),true,(38477/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(38477/125000)⟩, ⟨areaIndex (1,2,3),true,(96629/250000)⟩, ⟨areaIndex (5,7,9),true,(160391/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(39287/250000)⟩, ⟨areaIndex (2,4,7),true,(17771/125000)⟩, ⟨areaIndex (3,5,8),true,(146769/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(15227/125000)⟩, ⟨areaIndex (3,5,7),true,(176691/1000000)⟩, ⟨areaIndex (2,8,9),true,(38159/250000)⟩,
   ⟨areaIndex (1,2,7),true,(50129/250000)⟩, ⟨areaIndex (2,5,9),true,(84223/250000)⟩, ⟨areaIndex (1,2,3),true,(377223/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[146, 4, 139],⟨areaIndex (2,3,4),true,(41021/125000)⟩⟩, .regular ⟨.polynomial 16,[4, 144, 136],⟨areaIndex (2,4,5),true,(85787/250000)⟩⟩,
   .regular ⟨.polynomial 17,[145, 10, 134],⟨areaIndex (2,5,9),true,(84659/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 140, 5],⟨areaIndex (3,5,9),true,(215041/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(96629/250000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(83979/125000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(164213/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[134, 153, 159, 16, 7, 5, 147],⟨areaIndex (4,5,7),true,(155307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[133, 143, 14, 158, 9, 7, 21],⟨areaIndex (2,3,8),true,(48599/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[134, 144, 15, 159, 161, 148, 16],⟨areaIndex (3,7,8),true,(104461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[108, 17, 25, 156, 11, 5],⟨areaIndex (1,2,7),true,(103167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[109, 16, 154, 2, 156, 8],⟨areaIndex (2,8,9),true,(77347/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(77347/500000)⟩, ⟨areaIndex (1,2,7),true,(103167/500000)⟩, ⟨areaIndex (3,7,8),true,(104461/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(48599/125000)⟩, ⟨areaIndex (4,5,7),true,(155307/1000000)⟩, ⟨areaIndex (2,3,4),false,(164213/250000)⟩,
   ⟨areaIndex (2,4,5),false,(83979/125000)⟩, ⟨areaIndex (1,2,5),true,(96629/250000)⟩, ⟨areaIndex (3,5,9),true,(215041/500000)⟩,
   ⟨areaIndex (2,5,9),true,(84659/250000)⟩, ⟨areaIndex (2,4,5),true,(85787/250000)⟩, ⟨areaIndex (2,3,4),true,(41021/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 147, 155, 15, 180, 24, 178],⟨areaIndex (0,1,8),true,(61429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[135, 145, 1, 156, 12, 153, 151],⟨areaIndex (3,4,8),true,(147291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[136, 146, 2, 157, 27, 10],⟨areaIndex (3,5,8),true,(29457/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[136, 148, 152, 154, 28, 13, 12],⟨areaIndex (2,5,7),true,(198091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[137, 149, 153, 155, 1, 151, 148],⟨areaIndex (5,7,8),true,(12657/125000)⟩⟩, .regular ⟨.polynomial 23,[7, 0],⟨areaIndex (2,3,5),true,(712567/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 176, 168],⟨areaIndex (0,1,4),true,(154429/500000)⟩⟩, .regular ⟨.polynomial 34,[179, 176, 4],⟨areaIndex (0,3,5),true,(66657/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 172, 166],⟨areaIndex (1,2,3),true,(196167/500000)⟩⟩, .regular ⟨.polynomial 27,[164, 9, 153],⟨areaIndex (2,5,9),true,(170347/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 6, 17, 168, 120],⟨areaIndex (1,2,7),true,(42201/200000)⟩⟩, .regular ⟨.polynomial 33,[14, 1, 168, 166, 121],⟨areaIndex (2,8,9),true,(19447/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(19447/125000)⟩, ⟨areaIndex (1,2,7),true,(42201/200000)⟩, ⟨areaIndex (2,5,9),true,(170347/500000)⟩,
   ⟨areaIndex (1,2,3),true,(196167/500000)⟩, ⟨areaIndex (0,3,5),true,(66657/200000)⟩, ⟨areaIndex (0,1,4),true,(154429/500000)⟩,
   ⟨areaIndex (2,3,5),true,(712567/1000000)⟩, ⟨areaIndex (5,7,8),true,(12657/125000)⟩, ⟨areaIndex (2,5,7),true,(198091/500000)⟩,
   ⟨areaIndex (3,5,8),true,(29457/200000)⟩, ⟨areaIndex (3,4,8),true,(147291/1000000)⟩, ⟨areaIndex (0,1,8),true,(61429/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[177, 170, 176, 6, 151],⟨areaIndex (3,5,7),true,(176703/1000000)⟩⟩, .regular ⟨.polynomial 35,[191, 7, 5, 20, 151],⟨areaIndex (0,2,5),true,(7881/40000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 11, 179, 169, 124],⟨areaIndex (1,5,8),true,(31227/250000)⟩⟩, .regular ⟨.polynomial 4,[9, 159, 170, 23, 149],⟨areaIndex (3,5,8),true,(4603/31250)⟩⟩,
   .regular ⟨.polynomial 36,[9, 171, 178, 2, 186, 23, 22],⟨areaIndex (0,1,8),true,(30883/250000)⟩⟩, .regular ⟨.polynomial 8,[11, 162, 7, 168, 174, 21, 129],⟨areaIndex (2,4,7),true,(142791/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 165, 12, 180, 25, 16, 156],⟨areaIndex (2,4,8),true,(161271/1000000)⟩⟩, .regular ⟨.polynomial 13,[171, 172, 29, 168, 13, 164, 24],⟨areaIndex (5,7,9),true,(2033/12500)⟩⟩,
   .regular ⟨.polynomial 37,[3, 190, 182],⟨areaIndex (0,1,4),true,(77383/250000)⟩⟩, .regular ⟨.polynomial 14,[10, 185, 179],⟨areaIndex (1,2,3),true,(79401/200000)⟩⟩,
   .regular ⟨.polynomial 32,[184, 7, 169],⟨areaIndex (1,4,5),true,(77727/250000)⟩⟩, .regular ⟨.polynomial 15,[181, 5, 174],⟨areaIndex (2,3,4),true,(328791/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(328791/1000000)⟩, ⟨areaIndex (1,4,5),true,(77727/250000)⟩, ⟨areaIndex (1,2,3),true,(79401/200000)⟩,
   ⟨areaIndex (0,1,4),true,(77383/250000)⟩, ⟨areaIndex (5,7,9),true,(2033/12500)⟩, ⟨areaIndex (2,4,8),true,(161271/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(142791/1000000)⟩, ⟨areaIndex (0,1,8),true,(30883/250000)⟩, ⟨areaIndex (3,5,8),true,(4603/31250)⟩,
   ⟨areaIndex (1,5,8),true,(31227/250000)⟩, ⟨areaIndex (0,2,5),true,(7881/40000)⟩, ⟨areaIndex (3,5,7),true,(176703/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[5, 179, 171],⟨areaIndex (2,4,5),true,(347271/1000000)⟩⟩, .regular ⟨.polynomial 17,[180, 13, 169],⟨areaIndex (2,5,9),true,(42697/125000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 175, 6],⟨areaIndex (3,5,9),true,(432343/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(79401/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(671209/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(652729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[169, 188, 194, 19, 7, 5, 182],⟨areaIndex (4,5,7),true,(78137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[168, 178, 16, 193, 9, 7, 25],⟨areaIndex (2,3,8),true,(390693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[169, 179, 17, 194, 196, 183, 19],⟨areaIndex (3,7,8),true,(104463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[143, 20, 29, 191, 11, 5],⟨areaIndex (1,2,7),true,(5353/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[144, 18, 189, 2, 191, 8],⟨areaIndex (2,8,9),true,(15667/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[169, 179, 0, 190, 11, 187, 185],⟨areaIndex (3,4,8),true,(36843/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(36843/250000)⟩, ⟨areaIndex (2,8,9),true,(15667/100000)⟩, ⟨areaIndex (1,2,7),true,(5353/25000)⟩,
   ⟨areaIndex (3,7,8),true,(104463/1000000)⟩, ⟨areaIndex (2,3,8),true,(390693/1000000)⟩, ⟨areaIndex (4,5,7),true,(78137/500000)⟩,
   ⟨areaIndex (2,3,4),false,(652729/1000000)⟩, ⟨areaIndex (2,4,5),false,(671209/1000000)⟩, ⟨areaIndex (1,2,5),true,(79401/200000)⟩,
   ⟨areaIndex (3,5,9),true,(432343/1000000)⟩, ⟨areaIndex (2,5,9),true,(42697/125000)⟩, ⟨areaIndex (2,4,5),true,(347271/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[170, 180, 1, 191, 30, 9],⟨areaIndex (3,5,8),true,(147587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[170, 182, 186, 188, 31, 12, 11],⟨areaIndex (2,5,7),true,(99717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[171, 183, 187, 189, 1, 185, 182],⟨areaIndex (5,7,8),true,(50651/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 0],⟨areaIndex (2,3,5),true,(142523/200000)⟩⟩,
   .regular ⟨.polynomial 34,[212, 209, 3],⟨areaIndex (0,3,5),true,(333587/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 205, 199],⟨areaIndex (1,2,3),true,(10003/25000)⟩⟩,
   .regular ⟨.polynomial 27,[197, 7, 186],⟨areaIndex (2,5,9),true,(34267/100000)⟩⟩, .regular ⟨.polynomial 29,[1, 5, 15, 201, 153],⟨areaIndex (1,2,7),true,(108333/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 1, 201, 199, 154],⟨areaIndex (2,8,9),true,(157141/1000000)⟩⟩, .regular ⟨.polynomial 1,[210, 203, 209, 5, 184],⟨areaIndex (3,5,7),true,(17671/100000)⟩⟩,
   .regular ⟨.polynomial 35,[224, 6, 5, 18, 184],⟨areaIndex (0,2,5),true,(200681/1000000)⟩⟩, .regular ⟨.polynomial 30,[19, 10, 212, 202, 157],⟨areaIndex (1,5,8),true,(126743/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(126743/1000000)⟩, ⟨areaIndex (0,2,5),true,(200681/1000000)⟩, ⟨areaIndex (3,5,7),true,(17671/100000)⟩,
   ⟨areaIndex (2,8,9),true,(157141/1000000)⟩, ⟨areaIndex (1,2,7),true,(108333/500000)⟩, ⟨areaIndex (2,5,9),true,(34267/100000)⟩,
   ⟨areaIndex (1,2,3),true,(10003/25000)⟩, ⟨areaIndex (0,3,5),true,(333587/1000000)⟩, ⟨areaIndex (2,3,5),true,(142523/200000)⟩,
   ⟨areaIndex (5,7,8),true,(50651/500000)⟩, ⟨areaIndex (2,5,7),true,(99717/250000)⟩, ⟨areaIndex (3,5,8),true,(147587/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 4,[8, 192, 203, 21, 182],⟨areaIndex (3,5,8),true,(73797/500000)⟩⟩, .regular ⟨.polynomial 36,[28, 204, 211, 2, 219, 21, 20],⟨areaIndex (0,1,8),true,(1257/10000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 195, 7, 201, 207, 19, 162],⟨areaIndex (2,4,7),true,(28629/200000)⟩⟩, .regular ⟨.polynomial 9,[9, 198, 11, 213, 23, 15, 189],⟨areaIndex (2,4,8),true,(163599/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[204, 205, 27, 201, 12, 197, 22],⟨areaIndex (5,7,9),true,(164261/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 223, 215],⟨areaIndex (0,1,4),true,(3117/10000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 218, 212],⟨areaIndex (1,2,3),true,(201333/500000)⟩⟩, .regular ⟨.polynomial 32,[217, 7, 202],⟨areaIndex (1,4,5),true,(312743/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[214, 5, 207],⟨areaIndex (2,3,4),true,(65829/200000)⟩⟩, .regular ⟨.polynomial 16,[5, 212, 204],⟨areaIndex (2,4,5),true,(349599/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[213, 13, 202],⟨areaIndex (2,5,9),true,(343141/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 208, 6],⟨areaIndex (3,5,9),true,(433971/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(433971/1000000)⟩, ⟨areaIndex (2,5,9),true,(343141/1000000)⟩, ⟨areaIndex (2,4,5),true,(349599/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(65829/200000)⟩, ⟨areaIndex (1,4,5),true,(312743/1000000)⟩, ⟨areaIndex (1,2,3),true,(201333/500000)⟩,
   ⟨areaIndex (0,1,4),true,(3117/10000)⟩, ⟨areaIndex (5,7,9),true,(164261/1000000)⟩, ⟨areaIndex (2,4,8),true,(163599/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(28629/200000)⟩, ⟨areaIndex (0,1,8),true,(1257/10000)⟩, ⟨areaIndex (3,5,8),true,(73797/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(201333/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(134171/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(650401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[202, 221, 227, 19, 7, 5, 215],⟨areaIndex (4,5,7),true,(4901/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[201, 211, 16, 226, 9, 7, 24],⟨areaIndex (2,3,8),true,(97933/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[202, 212, 17, 227, 229, 216, 19],⟨areaIndex (3,7,8),true,(6529/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[176, 20, 28, 224, 11, 5],⟨areaIndex (1,2,7),true,(109183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[177, 18, 222, 2, 224, 8],⟨areaIndex (2,8,9),true,(157737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[202, 212, 0, 223, 11, 220, 218],⟨areaIndex (3,4,8),true,(147417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[203, 213, 1, 224, 29, 9],⟨areaIndex (3,5,8),true,(36951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[203, 215, 219, 221, 30, 12, 11],⟨areaIndex (2,5,7),true,(200159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[204, 216, 220, 222, 1, 218, 215],⟨areaIndex (5,7,8),true,(20267/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20267/200000)⟩, ⟨areaIndex (2,5,7),true,(200159/500000)⟩, ⟨areaIndex (3,5,8),true,(36951/250000)⟩,
   ⟨areaIndex (3,4,8),true,(147417/1000000)⟩, ⟨areaIndex (2,8,9),true,(157737/1000000)⟩, ⟨areaIndex (1,2,7),true,(109183/500000)⟩,
   ⟨areaIndex (3,7,8),true,(6529/62500)⟩, ⟨areaIndex (2,3,8),true,(97933/250000)⟩, ⟨areaIndex (4,5,7),true,(4901/31250)⟩,
   ⟨areaIndex (2,3,4),false,(650401/1000000)⟩, ⟨areaIndex (2,4,5),false,(134171/200000)⟩, ⟨areaIndex (1,2,5),true,(201333/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[6, 0],⟨areaIndex (2,3,5),true,(712649/1000000)⟩⟩, .regular ⟨.polynomial 34,[245, 242, 3],⟨areaIndex (0,3,5),true,(83451/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 238, 232],⟨areaIndex (1,2,3),true,(202183/500000)⟩⟩, .regular ⟨.polynomial 27,[230, 7, 219],⟨areaIndex (2,5,9),true,(343737/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 5, 15, 234, 186],⟨areaIndex (1,2,7),true,(2747/12500)⟩⟩, .regular ⟨.polynomial 33,[12, 1, 234, 232, 187],⟨areaIndex (2,8,9),true,(31599/200000)⟩⟩,
   .regular ⟨.polynomial 1,[243, 236, 242, 5, 217],⟨areaIndex (3,5,7),true,(88357/500000)⟩⟩, .regular ⟨.polynomial 35,[257, 6, 5, 18, 217],⟨areaIndex (0,2,5),true,(5067/25000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 10, 245, 235, 190],⟨areaIndex (1,5,8),true,(127761/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 225, 236, 21, 215],⟨areaIndex (3,5,8),true,(4619/31250)⟩⟩,
   .regular ⟨.polynomial 36,[28, 237, 244, 2, 252, 21, 20],⟨areaIndex (0,1,8),true,(127129/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 228, 7, 234, 240, 19, 195],⟨areaIndex (2,4,7),true,(143341/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(143341/1000000)⟩, ⟨areaIndex (0,1,8),true,(127129/1000000)⟩, ⟨areaIndex (3,5,8),true,(4619/31250)⟩,
   ⟨areaIndex (1,5,8),true,(127761/1000000)⟩, ⟨areaIndex (0,2,5),true,(5067/25000)⟩, ⟨areaIndex (3,5,7),true,(88357/500000)⟩,
   ⟨areaIndex (2,8,9),true,(31599/200000)⟩, ⟨areaIndex (1,2,7),true,(2747/12500)⟩, ⟨areaIndex (2,5,9),true,(343737/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(202183/500000)⟩, ⟨areaIndex (0,3,5),true,(83451/250000)⟩, ⟨areaIndex (2,3,5),true,(712649/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[9, 231, 11, 246, 23, 15, 222],⟨areaIndex (2,4,8),true,(82431/500000)⟩⟩, .regular ⟨.polynomial 13,[237, 238, 27, 234, 12, 230, 22],⟨areaIndex (5,7,9),true,(165187/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 256, 248],⟨areaIndex (0,1,4),true,(313129/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 251, 245],⟨areaIndex (1,2,3),true,(1268/3125)⟩⟩,
   .regular ⟨.polynomial 32,[250, 7, 235],⟨areaIndex (1,4,5),true,(313761/1000000)⟩⟩, .regular ⟨.polynomial 15,[247, 5, 240],⟨areaIndex (2,3,4),true,(329341/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 245, 237],⟨areaIndex (2,4,5),true,(175431/500000)⟩⟩, .regular ⟨.polynomial 17,[246, 13, 235],⟨areaIndex (2,5,9),true,(68799/200000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 241, 6],⟨areaIndex (3,5,9),true,(434901/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(1268/3125)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(670659/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(324569/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(324569/500000)⟩, ⟨areaIndex (2,4,5),false,(670659/1000000)⟩, ⟨areaIndex (1,2,5),true,(1268/3125)⟩,
   ⟨areaIndex (3,5,9),true,(434901/1000000)⟩, ⟨areaIndex (2,5,9),true,(68799/200000)⟩, ⟨areaIndex (2,4,5),true,(175431/500000)⟩,
   ⟨areaIndex (2,3,4),true,(329341/1000000)⟩, ⟨areaIndex (1,4,5),true,(313761/1000000)⟩, ⟨areaIndex (1,2,3),true,(1268/3125)⟩,
   ⟨areaIndex (0,1,4),true,(313129/1000000)⟩, ⟨areaIndex (5,7,9),true,(165187/1000000)⟩, ⟨areaIndex (2,4,8),true,(82431/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[235, 254, 260, 19, 7, 5, 248],⟨areaIndex (4,5,7),true,(78569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[234, 244, 16, 259, 9, 7, 24],⟨areaIndex (2,3,8),true,(392303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[235, 245, 17, 260, 262, 249, 19],⟨areaIndex (3,7,8),true,(20893/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[209, 20, 28, 257, 11, 5],⟨areaIndex (1,2,7),true,(220693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[210, 18, 255, 2, 257, 8],⟨areaIndex (2,8,9),true,(158323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[235, 245, 0, 256, 11, 253, 251],⟨areaIndex (3,4,8),true,(147443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[236, 246, 1, 257, 29, 9],⟨areaIndex (3,5,8),true,(18491/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[236, 248, 252, 254, 30, 12, 11],⟨areaIndex (2,5,7),true,(40111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[237, 249, 253, 255, 6, 19, 3],⟨areaIndex (2,7,8),true,(38981/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[238, 250, 254, 256, 2, 252, 249],⟨areaIndex (5,7,8),true,(50677/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 0],⟨areaIndex (2,3,5),true,(712669/1000000)⟩⟩, .regular ⟨.polynomial 34,[279, 276, 4],⟨areaIndex (0,3,5),true,(41741/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(41741/125000)⟩, ⟨areaIndex (2,3,5),true,(712669/1000000)⟩, ⟨areaIndex (5,7,8),true,(50677/500000)⟩,
   ⟨areaIndex (2,7,8),true,(38981/200000)⟩, ⟨areaIndex (2,5,7),true,(40111/100000)⟩, ⟨areaIndex (3,5,8),true,(18491/125000)⟩,
   ⟨areaIndex (3,4,8),true,(147443/1000000)⟩, ⟨areaIndex (2,8,9),true,(158323/1000000)⟩, ⟨areaIndex (1,2,7),true,(220693/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20893/200000)⟩, ⟨areaIndex (2,3,8),true,(392303/1000000)⟩, ⟨areaIndex (4,5,7),true,(78569/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[8, 272, 266],⟨areaIndex (1,2,3),true,(406693/1000000)⟩⟩, .regular ⟨.polynomial 38,[267, 4, 10],⟨areaIndex (2,3,8),true,(39237/100000)⟩⟩,
   .regular ⟨.polynomial 27,[265, 9, 254],⟨areaIndex (2,5,9),true,(344323/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 7, 17, 269, 221],⟨areaIndex (1,2,7),true,(11073/50000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 1, 269, 267, 222],⟨areaIndex (2,8,9),true,(15849/100000)⟩⟩, .regular ⟨.polynomial 1,[278, 271, 277, 6, 252],⟨areaIndex (3,5,7),true,(176717/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[292, 7, 6, 20, 252],⟨areaIndex (0,2,5),true,(8151/40000)⟩⟩, .regular ⟨.polynomial 30,[21, 12, 280, 270, 225],⟨areaIndex (1,5,8),true,(401/3125)⟩⟩,
   .regular ⟨.polynomial 4,[9, 260, 271, 23, 250],⟨areaIndex (3,5,8),true,(14793/100000)⟩⟩, .regular ⟨.polynomial 36,[30, 272, 279, 2, 287, 23, 22],⟨areaIndex (0,1,8),true,(25589/200000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 263, 7, 269, 275, 21, 230],⟨areaIndex (2,4,7),true,(143449/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 266, 12, 281, 25, 17, 257],⟨areaIndex (2,4,8),true,(82777/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(82777/500000)⟩, ⟨areaIndex (2,4,7),true,(143449/1000000)⟩, ⟨areaIndex (0,1,8),true,(25589/200000)⟩,
   ⟨areaIndex (3,5,8),true,(14793/100000)⟩, ⟨areaIndex (1,5,8),true,(401/3125)⟩, ⟨areaIndex (0,2,5),true,(8151/40000)⟩,
   ⟨areaIndex (3,5,7),true,(176717/1000000)⟩, ⟨areaIndex (2,8,9),true,(15849/100000)⟩, ⟨areaIndex (1,2,7),true,(11073/50000)⟩,
   ⟨areaIndex (2,5,9),true,(344323/1000000)⟩, ⟨areaIndex (2,3,8),true,(39237/100000)⟩, ⟨areaIndex (1,2,3),true,(406693/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[272, 273, 29, 269, 13, 265, 24],⟨areaIndex (5,7,9),true,(41423/250000)⟩⟩, .regular ⟨.polynomial 37,[3, 291, 283],⟨areaIndex (0,1,4),true,(62789/200000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 286, 280],⟨areaIndex (1,2,3),true,(20373/50000)⟩⟩, .regular ⟨.polynomial 32,[285, 7, 270],⟨areaIndex (1,4,5),true,(3929/12500)⟩⟩,
   .regular ⟨.polynomial 15,[282, 5, 275],⟨areaIndex (2,3,4),true,(329449/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 280, 272],⟨areaIndex (2,4,5),true,(175777/500000)⟩⟩,
   .regular ⟨.polynomial 17,[281, 13, 270],⟨areaIndex (2,5,9),true,(34449/100000)⟩⟩, .regular ⟨.polynomial 18,[13, 276, 6],⟨areaIndex (3,5,9),true,(435409/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(20373/50000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(670551/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(324223/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[270, 289, 295, 19, 7, 5, 283],⟨areaIndex (4,5,7),true,(31461/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(31461/200000)⟩, ⟨areaIndex (2,3,4),false,(324223/500000)⟩, ⟨areaIndex (2,4,5),false,(670551/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20373/50000)⟩, ⟨areaIndex (3,5,9),true,(435409/1000000)⟩, ⟨areaIndex (2,5,9),true,(34449/100000)⟩,
   ⟨areaIndex (2,4,5),true,(175777/500000)⟩, ⟨areaIndex (2,3,4),true,(329449/1000000)⟩, ⟨areaIndex (1,4,5),true,(3929/12500)⟩,
   ⟨areaIndex (1,2,3),true,(20373/50000)⟩, ⟨areaIndex (0,1,4),true,(62789/200000)⟩, ⟨areaIndex (5,7,9),true,(41423/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[269, 279, 16, 294, 9, 7, 25],⟨areaIndex (2,3,8),true,(49077/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[243, 19, 29, 291, 10, 4],⟨areaIndex (1,2,7),true,(221973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[244, 17, 289, 1, 291, 7],⟨areaIndex (2,8,9),true,(2479/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[269, 279, 0, 290, 10, 287, 285],⟨areaIndex (3,4,8),true,(147457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[270, 280, 1, 291, 29, 8],⟨areaIndex (3,5,8),true,(36999/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[270, 282, 286, 288, 30, 11, 10],⟨areaIndex (2,5,7),true,(401563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[271, 283, 287, 289, 5, 18, 3],⟨areaIndex (2,7,8),true,(195289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[272, 284, 288, 290, 2, 286, 283],⟨areaIndex (5,7,8),true,(25341/250000)⟩⟩,
   .regular ⟨.polynomial 23,[41, 0],⟨areaIndex (2,3,5),true,(712679/1000000)⟩⟩, .regular ⟨.polynomial 34,[313, 310, 4],⟨areaIndex (0,3,5),true,(83499/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 306, 300],⟨areaIndex (1,2,3),true,(407973/1000000)⟩⟩, .regular ⟨.polynomial 38,[301, 4, 44],⟨areaIndex (2,3,8),true,(196377/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(196377/500000)⟩, ⟨areaIndex (1,2,3),true,(407973/1000000)⟩, ⟨areaIndex (0,3,5),true,(83499/250000)⟩,
   ⟨areaIndex (2,3,5),true,(712679/1000000)⟩, ⟨areaIndex (5,7,8),true,(25341/250000)⟩, ⟨areaIndex (2,7,8),true,(195289/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(401563/1000000)⟩, ⟨areaIndex (3,5,8),true,(36999/250000)⟩, ⟨areaIndex (3,4,8),true,(147457/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(2479/15625)⟩, ⟨areaIndex (1,2,7),true,(221973/1000000)⟩, ⟨areaIndex (2,3,8),true,(49077/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[299, 9, 288],⟨areaIndex (2,5,9),true,(21541/62500)⟩⟩, .regular ⟨.polynomial 29,[2, 7, 16, 303, 255],⟨areaIndex (1,2,7),true,(55601/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 1, 303, 301, 256],⟨areaIndex (2,8,9),true,(7939/50000)⟩⟩, .regular ⟨.polynomial 1,[312, 305, 311, 6, 286],⟨areaIndex (3,5,7),true,(88359/500000)⟩⟩,
   .regular ⟨.polynomial 35,[326, 7, 6, 19, 286],⟨areaIndex (0,2,5),true,(102189/500000)⟩⟩, .regular ⟨.polynomial 30,[20, 12, 314, 304, 259],⟨areaIndex (1,5,8),true,(32157/250000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 294, 305, 22, 284],⟨areaIndex (3,5,8),true,(147997/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 320, 10, 33, 22, 323, 289],⟨areaIndex (0,2,8),true,(168677/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 307, 314, 3, 322, 23, 22],⟨areaIndex (0,1,8),true,(64199/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 298, 8, 304, 310, 21, 265],⟨areaIndex (2,4,7),true,(143509/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 301, 13, 316, 25, 18, 292],⟨areaIndex (2,4,8),true,(82967/500000)⟩⟩, .regular ⟨.polynomial 13,[307, 308, 29, 304, 14, 300, 24],⟨areaIndex (5,7,9),true,(16597/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(16597/100000)⟩, ⟨areaIndex (2,4,8),true,(82967/500000)⟩, ⟨areaIndex (2,4,7),true,(143509/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(64199/500000)⟩, ⟨areaIndex (0,2,8),true,(168677/1000000)⟩, ⟨areaIndex (3,5,8),true,(147997/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(32157/250000)⟩, ⟨areaIndex (0,2,5),true,(102189/500000)⟩, ⟨areaIndex (3,5,7),true,(88359/500000)⟩,
   ⟨areaIndex (2,8,9),true,(7939/50000)⟩, ⟨areaIndex (1,2,7),true,(55601/250000)⟩, ⟨areaIndex (2,5,9),true,(21541/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[3, 326, 318],⟨areaIndex (0,1,4),true,(157199/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 321, 315],⟨areaIndex (1,2,3),true,(102101/250000)⟩⟩,
   .regular ⟨.polynomial 15,[316, 4, 309],⟨areaIndex (2,3,4),true,(329509/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 314, 306],⟨areaIndex (2,4,5),true,(175967/500000)⟩⟩,
   .regular ⟨.polynomial 17,[315, 13, 304],⟨areaIndex (2,5,9),true,(17239/50000)⟩⟩, .regular ⟨.polynomial 18,[13, 310, 5],⟨areaIndex (3,5,9),true,(54461/125000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(102101/250000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(670491/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(324033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[304, 323, 329, 19, 12, 13, 337],⟨areaIndex (0,7,8),true,(26971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[303, 313, 16, 328, 8, 7, 25],⟨areaIndex (2,3,8),true,(392791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[277, 19, 29, 325, 9, 4],⟨areaIndex (1,2,7),true,(222691/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(222691/1000000)⟩, ⟨areaIndex (2,3,8),true,(392791/1000000)⟩, ⟨areaIndex (0,7,8),true,(26971/250000)⟩,
   ⟨areaIndex (2,3,4),false,(324033/500000)⟩, ⟨areaIndex (2,4,5),false,(670491/1000000)⟩, ⟨areaIndex (1,2,5),true,(102101/250000)⟩,
   ⟨areaIndex (3,5,9),true,(54461/125000)⟩, ⟨areaIndex (2,5,9),true,(17239/50000)⟩, ⟨areaIndex (2,4,5),true,(175967/500000)⟩,
   ⟨areaIndex (2,3,4),true,(329509/1000000)⟩, ⟨areaIndex (1,2,3),true,(102101/250000)⟩, ⟨areaIndex (0,1,4),true,(157199/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[278, 17, 323, 1, 325, 7],⟨areaIndex (2,8,9),true,(2482/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[303, 313, 0, 324, 10, 321, 319],⟨areaIndex (3,4,8),true,(18433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[304, 314, 1, 325, 29, 8],⟨areaIndex (3,5,8),true,(148033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[304, 316, 320, 322, 30, 11, 10],⟨areaIndex (2,5,7),true,(12557/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[305, 317, 321, 323, 5, 17, 3],⟨areaIndex (2,7,8),true,(195507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[306, 318, 322, 324, 2, 320, 317],⟨areaIndex (5,7,8),true,(10137/100000)⟩⟩,
   .regular ⟨.polynomial 23,[75, 0],⟨areaIndex (2,3,5),true,(142537/200000)⟩⟩, .regular ⟨.polynomial 34,[347, 344, 4],⟨areaIndex (0,3,5),true,(334033/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[345, 10, 2],⟨areaIndex (0,5,7),true,(151127/500000)⟩⟩, .regular ⟨.polynomial 26,[9, 341, 335],⟨areaIndex (1,2,3),true,(408691/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[336, 5, 79],⟨areaIndex (2,3,8),true,(98243/250000)⟩⟩, .regular ⟨.polynomial 27,[334, 10, 323],⟨areaIndex (2,5,9),true,(21553/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(21553/62500)⟩, ⟨areaIndex (2,3,8),true,(98243/250000)⟩, ⟨areaIndex (1,2,3),true,(408691/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(151127/500000)⟩, ⟨areaIndex (0,3,5),true,(334033/1000000)⟩, ⟨areaIndex (2,3,5),true,(142537/200000)⟩,
   ⟨areaIndex (5,7,8),true,(10137/100000)⟩, ⟨areaIndex (2,7,8),true,(195507/1000000)⟩, ⟨areaIndex (2,5,7),true,(12557/31250)⟩,
   ⟨areaIndex (3,5,8),true,(148033/1000000)⟩, ⟨areaIndex (3,4,8),true,(18433/125000)⟩, ⟨areaIndex (2,8,9),true,(2482/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[2, 8, 17, 338, 290],⟨areaIndex (1,2,7),true,(27867/125000)⟩⟩, .regular ⟨.polynomial 33,[2, 1, 338, 336, 291],⟨areaIndex (2,8,9),true,(79473/500000)⟩⟩,
   .regular ⟨.polynomial 1,[347, 340, 346, 7, 321],⟨areaIndex (3,5,7),true,(176719/1000000)⟩⟩, .regular ⟨.polynomial 35,[361, 8, 7, 20, 321],⟨areaIndex (0,2,5),true,(25589/125000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 13, 349, 339, 294],⟨areaIndex (1,5,8),true,(128799/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 329, 340, 23, 319],⟨areaIndex (3,5,8),true,(74017/500000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 341, 348, 2, 356, 23, 22],⟨areaIndex (0,1,8),true,(2573/20000)⟩⟩, .regular ⟨.polynomial 9,[9, 334, 12, 349, 24, 17, 325],⟨areaIndex (2,4,8),true,(83073/500000)⟩⟩,
   .regular ⟨.polynomial 13,[340, 341, 28, 337, 13, 333, 23],⟨areaIndex (5,7,9),true,(83061/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 359, 351],⟨areaIndex (0,1,4),true,(6293/20000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 354, 348],⟨areaIndex (1,2,3),true,(51117/125000)⟩⟩, .regular ⟨.polynomial 32,[353, 6, 338],⟨areaIndex (1,4,5),true,(314799/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(314799/1000000)⟩, ⟨areaIndex (1,2,3),true,(51117/125000)⟩, ⟨areaIndex (0,1,4),true,(6293/20000)⟩,
   ⟨areaIndex (5,7,9),true,(83061/500000)⟩, ⟨areaIndex (2,4,8),true,(83073/500000)⟩, ⟨areaIndex (0,1,8),true,(2573/20000)⟩,
   ⟨areaIndex (3,5,8),true,(74017/500000)⟩, ⟨areaIndex (1,5,8),true,(128799/1000000)⟩, ⟨areaIndex (0,2,5),true,(25589/125000)⟩,
   ⟨areaIndex (3,5,7),true,(176719/1000000)⟩, ⟨areaIndex (2,8,9),true,(79473/500000)⟩, ⟨areaIndex (1,2,7),true,(27867/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 16,[4, 347, 339],⟨areaIndex (2,4,5),true,(176073/500000)⟩⟩, .regular ⟨.polynomial 17,[348, 11, 337],⟨areaIndex (2,5,9),true,(172473/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 343, 5],⟨areaIndex (3,5,9),true,(435841/1000000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (1,3,4),false,(13707/20000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(51117/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[307, 14, 25, 355, 6, 0],⟨areaIndex (1,2,7),true,(223099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[308, 12, 353, 19, 7, 1],⟨areaIndex (1,2,8),true,(54777/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[309, 13, 354, 20, 356, 5],⟨areaIndex (2,8,9),true,(158989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[334, 344, 0, 355, 25, 5],⟨areaIndex (3,5,8),true,(74027/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[334, 346, 350, 352, 26, 8, 7],⟨areaIndex (2,5,7),true,(100493/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(100493/250000)⟩, ⟨areaIndex (3,5,8),true,(74027/500000)⟩, ⟨areaIndex (2,8,9),true,(158989/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(54777/250000)⟩, ⟨areaIndex (1,2,7),true,(223099/1000000)⟩, ⟨areaIndex (1,2,5),true,(51117/125000)⟩,
   ⟨areaIndex (1,3,4),false,(13707/20000)⟩, ⟨areaIndex (3,5,9),true,(435841/1000000)⟩, ⟨areaIndex (2,5,9),true,(172473/500000)⟩,
   ⟨areaIndex (2,4,5),true,(176073/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(151127/500000)⟩, ⟨areaIndex (1,2,3),true,(51117/125000)⟩, ⟨areaIndex (1,2,7),true,(223099/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(54777/250000)⟩, ⟨areaIndex (1,3,4),false,(13707/20000)⟩, ⟨areaIndex (1,4,5),true,(314799/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(100493/250000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(74027/500000)⟩, ⟨areaIndex (3,5,9),true,(435841/1000000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmpStage1
