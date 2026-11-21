module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(718209/1000000)), ((21139/200000),(494029/1000000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((142221/1000000),(78923/100000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((88703/250000),(820103/1000000)), ((16847/100000),(82413/125000)), ((26997/250000),(312647/500000)), ((48061/125000),(448479/500000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(62512052271/100000000000)⟩, ⟨areaIndex (2,3,9),false,(398887184709/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (2,3,4),false,(412566977/500000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,1,3),false,(811477228939/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,5,9),true,(54641690203/250000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (62512052271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (398887184709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954128401/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (412566977/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (811477228939/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (54641690203/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 1 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 8 9 2 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,7,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 5 7 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,5,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 27, 19],⟨areaIndex (2,5,7),false,(582129/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 16, 11],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 20, 11],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 36, 44, 39, 10],⟨areaIndex (1,2,5),true,(47609/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 30, 38, 32, 5],⟨areaIndex (1,2,3),true,(61967/500000)⟩⟩, .regular ⟨.polynomial 5,[33, 29, 32, 30, 9],⟨areaIndex (2,5,7),true,(57303/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 25, 38, 34, 12],⟨areaIndex (2,3,7),true,(5211/50000)⟩⟩, .regular ⟨.polynomial 7,[2, 24, 40, 33, 10],⟨areaIndex (1,3,9),true,(81031/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 25, 0, 27, 14],⟨areaIndex (3,7,9),true,(55423/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 28, 42, 3, 12],⟨areaIndex (1,5,7),true,(29117/250000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 21, 0, 28, 8],⟨areaIndex (1,5,8),true,(126491/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 22, 5, 29, 9],⟨areaIndex (2,5,8),true,(25243/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(25243/200000)⟩, ⟨areaIndex (1,5,8),true,(126491/1000000)⟩, ⟨areaIndex (1,5,7),true,(29117/250000)⟩,
   ⟨areaIndex (3,7,9),true,(55423/500000)⟩, ⟨areaIndex (1,3,9),true,(81031/500000)⟩, ⟨areaIndex (2,3,7),true,(5211/50000)⟩,
   ⟨areaIndex (2,5,7),true,(57303/500000)⟩, ⟨areaIndex (1,2,3),true,(61967/500000)⟩, ⟨areaIndex (1,2,5),true,(47609/500000)⟩,
   ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (2,5,7),false,(582129/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[30, 22, 29, 23, 10],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 27, 37, 32, 12],⟨areaIndex (3,4,7),true,(47261/500000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 31, 43, 40, 19],⟨areaIndex (2,5,9),true,(60281/500000)⟩⟩, .regular ⟨.polynomial 15,[32, 23, 6, 2, 12],⟨areaIndex (5,7,9),true,(3083/25000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 51, 1, 47, 42, 5, 19],⟨areaIndex (1,8,9),true,(28807/250000)⟩⟩, .regular ⟨.polynomial 17,[12, 31, 50, 41, 13, 3, 20],⟨areaIndex (1,4,7),true,(11759/100000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 26, 37, 1, 50, 5, 15],⟨areaIndex (1,5,7),true,(177683/1000000)⟩⟩, .regular ⟨.polynomial 19,[47, 27, 38, 41, 12, 6, 16],⟨areaIndex (2,5,7),true,(169891/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 2, 6],⟨areaIndex (1,3,4),true,(38139/125000)⟩⟩, .regular ⟨.polynomial 21,[51, 10, 34],⟨areaIndex (1,4,5),true,(312491/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 46, 8],⟨areaIndex (2,3,4),true,(145871/500000)⟩⟩, .regular ⟨.polynomial 23,[46, 11, 36],⟨areaIndex (2,4,5),true,(62443/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(62443/200000)⟩, ⟨areaIndex (2,3,4),true,(145871/500000)⟩, ⟨areaIndex (1,4,5),true,(312491/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(38139/125000)⟩, ⟨areaIndex (2,5,7),true,(169891/1000000)⟩, ⟨areaIndex (1,5,7),true,(177683/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(11759/100000)⟩, ⟨areaIndex (1,8,9),true,(28807/250000)⟩, ⟨areaIndex (5,7,9),true,(3083/25000)⟩,
   ⟨areaIndex (2,5,9),true,(60281/500000)⟩, ⟨areaIndex (3,4,7),true,(47261/500000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[24, 15, 8],⟨areaIndex (3,5,7),false,(579941/1000000)⟩⟩, .regular ⟨.polynomial 25,[41, 16, 33],⟨areaIndex (3,8,9),true,(148423/500000)⟩⟩,
   .regular ⟨.polynomial 26,[65],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,1,4),false,(86861/125000)⟩⟩,
   .regular ⟨.polynomial 27,[70],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 28,[50],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[47],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 29,[26],⟨areaIndex (1,2,5),true,(61967/500000)⟩⟩,
   .regular ⟨.polynomial 30,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(354129/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(137557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 65, 72, 75, 8, 6],⟨areaIndex (1,3,8),false,(312253/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(312253/500000)⟩, ⟨areaIndex (2,3,4),false,(137557/200000)⟩, ⟨areaIndex (2,4,5),false,(354129/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(61967/500000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(86861/125000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,8,9),true,(148423/500000)⟩, ⟨areaIndex (3,5,7),false,(579941/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[42, 55, 17, 68, 15, 57],⟨areaIndex (3,4,7),true,(47353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 0, 61, 30, 81, 80, 79],⟨areaIndex (0,1,7),true,(73167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 1, 62, 31, 6, 71, 16],⟨areaIndex (1,5,7),true,(47103/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[6, 58, 19, 32, 6],⟨areaIndex (2,5,7),false,(26189/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 59, 20, 33, 6, 9],⟨areaIndex (4,5,7),false,(132269/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[16, 52, 57, 59, 74, 2],⟨areaIndex (1,5,8),true,(156087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[17, 53, 58, 60, 70, 22],⟨areaIndex (2,5,8),true,(145563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[18, 54, 59, 61, 60, 27],⟨areaIndex (5,8,9),true,(65533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[14, 0, 18, 62, 14],⟨areaIndex (3,8,9),false,(563071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 53, 36, 61, 78, 3, 74],⟨areaIndex (1,5,7),true,(262491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 54, 37, 62, 74, 3, 31],⟨areaIndex (2,5,7),true,(45487/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 55, 38, 63, 64, 3],⟨areaIndex (5,7,9),true,(70213/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(70213/500000)⟩, ⟨areaIndex (2,5,7),true,(45487/200000)⟩, ⟨areaIndex (1,5,7),true,(262491/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(563071/1000000)⟩, ⟨areaIndex (5,8,9),true,(65533/500000)⟩, ⟨areaIndex (2,5,8),true,(145563/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(156087/1000000)⟩, ⟨areaIndex (4,5,7),false,(132269/250000)⟩, ⟨areaIndex (2,5,7),false,(26189/50000)⟩,
   ⟨areaIndex (1,5,7),true,(47103/200000)⟩, ⟨areaIndex (0,1,7),true,(73167/500000)⟩, ⟨areaIndex (3,4,7),true,(47353/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[7, 59, 60, 61, 90, 89, 10],⟨areaIndex (0,1,8),true,(135069/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 87, 81],⟨areaIndex (0,1,3),true,(166167/500000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 87, 80],⟨areaIndex (0,1,4),true,(321069/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 42, 3],⟨areaIndex (3,5,7),false,(107173/200000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 78, 86, 80, 53],⟨areaIndex (1,2,3),true,(64103/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 72, 85, 81, 59],⟨areaIndex (2,3,7),true,(6589/62500)⟩⟩,
   .regular ⟨.polynomial 7,[1, 71, 87, 80, 21],⟨areaIndex (1,3,9),true,(21719/125000)⟩⟩, .regular ⟨.polynomial 8,[87, 72, 0, 74, 61],⟨areaIndex (3,7,9),true,(5707/50000)⟩⟩,
   .regular ⟨.polynomial 11,[84, 67, 9, 74, 4],⟨areaIndex (2,5,8),true,(167523/1000000)⟩⟩, .regular ⟨.polynomial 12,[75, 9, 74, 68, 5],⟨areaIndex (5,8,9),true,(28963/200000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 72, 82, 77, 18],⟨areaIndex (3,4,7),true,(105693/1000000)⟩⟩, .regular ⟨.polynomial 34,[70, 4, 67, 92, 1, 91, 23],⟨areaIndex (5,7,9),true,(39329/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(39329/250000)⟩, ⟨areaIndex (3,4,7),true,(105693/1000000)⟩, ⟨areaIndex (5,8,9),true,(28963/200000)⟩,
   ⟨areaIndex (2,5,8),true,(167523/1000000)⟩, ⟨areaIndex (3,7,9),true,(5707/50000)⟩, ⟨areaIndex (1,3,9),true,(21719/125000)⟩,
   ⟨areaIndex (2,3,7),true,(6589/62500)⟩, ⟨areaIndex (1,2,3),true,(64103/500000)⟩, ⟨areaIndex (3,5,7),false,(107173/200000)⟩,
   ⟨areaIndex (0,1,4),true,(321069/1000000)⟩, ⟨areaIndex (0,1,3),true,(166167/500000)⟩, ⟨areaIndex (0,1,8),true,(135069/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[7, 74, 93, 84, 28, 1, 27],⟨areaIndex (1,4,7),true,(129533/1000000)⟩⟩, .regular ⟨.polynomial 20,[93, 0, 2],⟨areaIndex (1,3,4),true,(164113/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 86, 3],⟨areaIndex (2,3,4),true,(304117/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 9, 82],⟨areaIndex (2,5,7),false,(32661/62500)⟩⟩,
   .regular ⟨.polynomial 36,[31, 66, 81],⟨areaIndex (2,5,9),false,(38243/62500)⟩⟩, .regular ⟨.polynomial 23,[88, 8, 78],⟨areaIndex (2,4,5),true,(353523/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[36, 10, 6],⟨areaIndex (3,5,7),false,(515681/1000000)⟩⟩, .regular ⟨.polynomial 25,[83, 11, 75],⟨areaIndex (3,8,9),true,(15007/50000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (0,1,4),false,(335887/500000)⟩⟩, .regular ⟨.polynomial 27,[18],⟨areaIndex (1,3,4),false,(678931/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17],⟨areaIndex (1,2,5),true,(64103/500000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(695883/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(695883/1000000)⟩, ⟨areaIndex (1,2,5),true,(64103/500000)⟩, ⟨areaIndex (1,3,4),false,(678931/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(335887/500000)⟩, ⟨areaIndex (3,8,9),true,(15007/50000)⟩, ⟨areaIndex (3,5,7),false,(515681/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(353523/1000000)⟩, ⟨areaIndex (2,5,9),false,(38243/62500)⟩, ⟨areaIndex (2,5,7),false,(32661/62500)⟩,
   ⟨areaIndex (2,3,4),true,(304117/1000000)⟩, ⟨areaIndex (1,3,4),true,(164113/500000)⟩, ⟨areaIndex (1,4,7),true,(129533/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(646477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 103, 110, 24, 46, 3],⟨areaIndex (1,3,8),false,(612727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 15, 98, 20, 118, 24, 23],⟨areaIndex (0,1,7),true,(82311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[42, 94, 28, 21, 3, 44],⟨areaIndex (4,5,7),false,(487177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 87, 92, 94, 109, 30],⟨areaIndex (1,5,8),true,(90201/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 88, 93, 95, 105, 30],⟨areaIndex (2,5,8),true,(544/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 89, 94, 96, 95, 18],⟨areaIndex (5,8,9),true,(153529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[49, 0, 11, 97, 49],⟨areaIndex (3,8,9),false,(8447/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 88, 24, 96, 113, 3, 109],⟨areaIndex (1,5,7),true,(282861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 89, 25, 97, 109, 3, 66],⟨areaIndex (2,5,7),true,(238049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 93, 94, 95, 31, 123, 7],⟨areaIndex (0,1,8),true,(150209/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 121, 115],⟨areaIndex (0,1,3),true,(175311/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(175311/500000)⟩, ⟨areaIndex (0,1,8),true,(150209/1000000)⟩, ⟨areaIndex (2,5,7),true,(238049/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(282861/1000000)⟩, ⟨areaIndex (3,8,9),false,(8447/15625)⟩, ⟨areaIndex (5,8,9),true,(153529/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(544/3125)⟩, ⟨areaIndex (1,5,8),true,(90201/500000)⟩, ⟨areaIndex (4,5,7),false,(487177/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(82311/500000)⟩, ⟨areaIndex (1,3,8),false,(612727/1000000)⟩, ⟨areaIndex (2,3,4),false,(646477/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[1, 121, 114],⟨areaIndex (0,1,4),true,(336209/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 111, 119, 113, 20],⟨areaIndex (1,2,3),true,(32907/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 105, 118, 114, 92],⟨areaIndex (2,3,7),true,(26597/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 104, 120, 113, 54],⟨areaIndex (1,3,9),true,(17637/100000)⟩⟩,
   .regular ⟨.polynomial 8,[120, 105, 0, 107, 94],⟨areaIndex (3,7,9),true,(57439/500000)⟩⟩, .regular ⟨.polynomial 11,[117, 100, 7, 107, 22],⟨areaIndex (2,5,8),true,(87997/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 104, 114, 109, 26],⟨areaIndex (3,4,7),true,(106451/1000000)⟩⟩, .regular ⟨.polynomial 34,[102, 3, 99, 124, 12, 123, 17],⟨areaIndex (5,7,9),true,(162061/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 106, 125, 116, 21, 1, 59],⟨areaIndex (1,4,7),true,(131191/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 106, 121, 123, 22, 113, 99],⟨areaIndex (2,4,8),true,(11713/125000)⟩⟩,
   .regular ⟨.polynomial 20,[126, 1, 3],⟨areaIndex (1,3,4),true,(165321/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 119, 4],⟨areaIndex (2,3,4),true,(305839/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(305839/1000000)⟩, ⟨areaIndex (1,3,4),true,(165321/500000)⟩, ⟨areaIndex (2,4,8),true,(11713/125000)⟩,
   ⟨areaIndex (1,4,7),true,(131191/1000000)⟩, ⟨areaIndex (5,7,9),true,(162061/1000000)⟩, ⟨areaIndex (3,4,7),true,(106451/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(87997/500000)⟩, ⟨areaIndex (3,7,9),true,(57439/500000)⟩, ⟨areaIndex (1,3,9),true,(17637/100000)⟩,
   ⟨areaIndex (2,3,7),true,(26597/250000)⟩, ⟨areaIndex (1,2,3),true,(32907/250000)⟩, ⟨areaIndex (0,1,4),true,(336209/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[63, 9, 115],⟨areaIndex (2,5,7),false,(130403/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 7, 110],⟨areaIndex (2,4,5),true,(181349/500000)⟩⟩,
   .regular ⟨.polynomial 24,[68, 9, 6],⟨areaIndex (3,5,7),false,(255099/500000)⟩⟩, .regular ⟨.polynomial 24,[118, 69, 10],⟨areaIndex (5,7,9),false,(393259/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[116, 11, 108],⟨areaIndex (3,8,9),true,(150439/500000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,1,4),false,(334679/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17],⟨areaIndex (1,3,4),false,(663791/1000000)⟩⟩, .regular ⟨.polynomial 29,[17],⟨areaIndex (1,2,5),true,(32907/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(694161/1000000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(318651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 136, 143, 23, 79, 3],⟨areaIndex (1,3,8),false,(607987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 16, 131, 20, 151, 23, 22],⟨areaIndex (0,1,7),true,(85597/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(85597/500000)⟩, ⟨areaIndex (1,3,8),false,(607987/1000000)⟩, ⟨areaIndex (2,3,4),false,(318651/500000)⟩,
   ⟨areaIndex (2,4,5),false,(694161/1000000)⟩, ⟨areaIndex (1,2,5),true,(32907/250000)⟩, ⟨areaIndex (1,3,4),false,(663791/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(334679/500000)⟩, ⟨areaIndex (3,8,9),true,(150439/500000)⟩, ⟨areaIndex (5,7,9),false,(393259/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(255099/500000)⟩, ⟨areaIndex (2,4,5),true,(181349/500000)⟩, ⟨areaIndex (2,5,7),false,(130403/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[75, 127, 26, 21, 3, 77],⟨areaIndex (4,5,7),false,(119851/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 120, 125, 127, 142, 28],⟨areaIndex (1,5,8),true,(93027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 121, 126, 128, 138, 28],⟨areaIndex (2,5,8),true,(88943/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 122, 127, 129, 128, 19],⟨areaIndex (5,8,9),true,(39011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[82, 0, 11, 130, 82],⟨areaIndex (3,8,9),false,(538093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 121, 24, 129, 146, 3, 142],⟨areaIndex (1,5,7),true,(143519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 122, 25, 130, 142, 3, 99],⟨areaIndex (2,5,7),true,(47897/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 126, 127, 128, 30, 156, 7],⟨areaIndex (0,1,8),true,(155349/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 154, 148],⟨areaIndex (0,1,3),true,(178597/500000)⟩⟩, .regular ⟨.polynomial 33,[1, 154, 147],⟨areaIndex (0,1,4),true,(341349/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 144, 152, 146, 53],⟨areaIndex (1,2,3),true,(33037/250000)⟩⟩, .regular ⟨.polynomial 6,[0, 138, 151, 147, 125],⟨areaIndex (2,3,7),true,(21307/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(21307/200000)⟩, ⟨areaIndex (1,2,3),true,(33037/250000)⟩, ⟨areaIndex (0,1,4),true,(341349/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(178597/500000)⟩, ⟨areaIndex (0,1,8),true,(155349/1000000)⟩, ⟨areaIndex (2,5,7),true,(47897/200000)⟩,
   ⟨areaIndex (1,5,7),true,(143519/500000)⟩, ⟨areaIndex (3,8,9),false,(538093/1000000)⟩, ⟨areaIndex (5,8,9),true,(39011/250000)⟩,
   ⟨areaIndex (2,5,8),true,(88943/500000)⟩, ⟨areaIndex (1,5,8),true,(93027/500000)⟩, ⟨areaIndex (4,5,7),false,(119851/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 7,[1, 137, 153, 146, 87],⟨areaIndex (1,3,9),true,(2762/15625)⟩⟩, .regular ⟨.polynomial 8,[153, 138, 0, 140, 127],⟨areaIndex (3,7,9),true,(11499/100000)⟩⟩,
   .regular ⟨.polynomial 11,[150, 133, 7, 140, 23],⟨areaIndex (2,5,8),true,(44537/250000)⟩⟩, .regular ⟨.polynomial 13,[3, 137, 147, 142, 26],⟨areaIndex (3,4,7),true,(106727/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[143, 132, 2, 135, 24],⟨areaIndex (3,7,8),true,(23293/250000)⟩⟩, .regular ⟨.polynomial 34,[136, 4, 133, 158, 13, 157, 18],⟨areaIndex (5,7,9),true,(16377/100000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 140, 159, 150, 22, 2, 93],⟨areaIndex (1,4,7),true,(8237/62500)⟩⟩, .regular ⟨.polynomial 37,[8, 140, 155, 157, 23, 147, 133],⟨areaIndex (2,4,8),true,(47037/500000)⟩⟩,
   .regular ⟨.polynomial 20,[160, 1, 4],⟨areaIndex (1,3,4),true,(331519/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 153, 5],⟨areaIndex (2,3,4),true,(153131/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 7, 143],⟨areaIndex (2,4,5),true,(182611/500000)⟩⟩, .regular ⟨.polynomial 39,[149, 6, 142],⟨areaIndex (3,5,7),true,(69793/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(69793/250000)⟩, ⟨areaIndex (2,4,5),true,(182611/500000)⟩, ⟨areaIndex (2,3,4),true,(153131/500000)⟩,
   ⟨areaIndex (1,3,4),true,(331519/1000000)⟩, ⟨areaIndex (2,4,8),true,(47037/500000)⟩, ⟨areaIndex (1,4,7),true,(8237/62500)⟩,
   ⟨areaIndex (5,7,9),true,(16377/100000)⟩, ⟨areaIndex (3,7,8),true,(23293/250000)⟩, ⟨areaIndex (3,4,7),true,(106727/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(44537/250000)⟩, ⟨areaIndex (3,7,9),true,(11499/100000)⟩, ⟨areaIndex (1,3,9),true,(2762/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[102, 10, 6],⟨areaIndex (3,5,7),false,(508377/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 11, 141],⟨areaIndex (3,8,9),true,(150581/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (0,1,4),false,(668481/1000000)⟩⟩, .regular ⟨.polynomial 27,[17],⟨areaIndex (1,3,4),false,(658651/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17],⟨areaIndex (1,2,5),true,(33037/250000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,4,5),false,(346869/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(317389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 169, 176, 23, 112, 3],⟨areaIndex (1,3,8),false,(121241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[146, 8, 26, 172, 21, 168],⟨areaIndex (2,3,7),true,(53279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[147, 9, 27, 173, 20, 158],⟨areaIndex (3,7,9),true,(115021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 18, 166, 1, 186, 25, 24],⟨areaIndex (0,1,7),true,(43349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[110, 11, 28, 2, 110],⟨areaIndex (2,5,7),false,(52127/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(52127/100000)⟩, ⟨areaIndex (0,1,7),true,(43349/250000)⟩, ⟨areaIndex (3,7,9),true,(115021/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53279/500000)⟩, ⟨areaIndex (1,3,8),false,(121241/200000)⟩, ⟨areaIndex (2,3,4),false,(317389/500000)⟩,
   ⟨areaIndex (2,4,5),false,(346869/500000)⟩, ⟨areaIndex (1,2,5),true,(33037/250000)⟩, ⟨areaIndex (1,3,4),false,(658651/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(668481/1000000)⟩, ⟨areaIndex (3,8,9),true,(150581/500000)⟩, ⟨areaIndex (3,5,7),false,(508377/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[111, 12, 29, 3, 6, 113],⟨areaIndex (4,5,7),false,(7472/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[12, 156, 20, 163, 178, 31],⟨areaIndex (1,5,8),true,(37497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 157, 21, 164, 174, 31],⟨areaIndex (2,5,8),true,(89393/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 158, 22, 165, 164, 21],⟨areaIndex (5,8,9),true,(39229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[118, 22, 6, 16, 118],⟨areaIndex (3,5,7),false,(254173/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[119, 23, 7, 17, 119],⟨areaIndex (5,7,9),false,(24559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[120, 2, 16, 168, 120],⟨areaIndex (3,8,9),false,(537221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 159, 9, 26, 184, 5, 180],⟨areaIndex (1,5,7),true,(72037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 160, 10, 27, 180, 5, 137],⟨areaIndex (2,5,7),true,(119943/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[8, 164, 165, 166, 35, 194, 10],⟨areaIndex (0,1,8),true,(156933/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 191, 184],⟨areaIndex (0,1,4),true,(342933/1000000)⟩⟩, .regular ⟨.polynomial 4,[18, 181, 189, 183, 90],⟨areaIndex (1,2,3),true,(132227/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(132227/1000000)⟩, ⟨areaIndex (0,1,4),true,(342933/1000000)⟩, ⟨areaIndex (0,1,8),true,(156933/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(119943/500000)⟩, ⟨areaIndex (1,5,7),true,(72037/250000)⟩, ⟨areaIndex (3,8,9),false,(537221/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(24559/62500)⟩, ⟨areaIndex (3,5,7),false,(254173/500000)⟩, ⟨areaIndex (5,8,9),true,(39229/250000)⟩,
   ⟨areaIndex (2,5,8),true,(89393/500000)⟩, ⟨areaIndex (1,5,8),true,(37497/200000)⟩, ⟨areaIndex (4,5,7),false,(7472/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 6,[0, 24, 188, 184, 162],⟨areaIndex (2,3,7),true,(5329/50000)⟩⟩, .regular ⟨.polynomial 7,[1, 174, 190, 183, 124],⟨areaIndex (1,3,9),true,(176829/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[190, 175, 0, 26, 164],⟨areaIndex (3,7,9),true,(57519/500000)⟩⟩, .regular ⟨.polynomial 11,[187, 170, 6, 177, 10],⟨areaIndex (2,5,8),true,(17887/100000)⟩⟩,
   .regular ⟨.polynomial 12,[178, 34, 177, 171, 11],⟨areaIndex (5,8,9),true,(6277/40000)⟩⟩, .regular ⟨.polynomial 13,[4, 175, 185, 29, 17],⟨areaIndex (3,4,7),true,(26713/250000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 170, 3, 173, 12],⟨areaIndex (3,7,8),true,(93299/1000000)⟩⟩, .regular ⟨.polynomial 34,[174, 5, 171, 196, 2, 195, 23],⟨areaIndex (5,7,9),true,(41099/250000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 178, 197, 188, 27, 2, 131],⟨areaIndex (1,4,7),true,(16487/125000)⟩⟩, .regular ⟨.polynomial 37,[9, 178, 193, 195, 28, 185, 171],⟨areaIndex (2,4,8),true,(9413/100000)⟩⟩,
   .regular ⟨.polynomial 20,[198, 1, 4],⟨areaIndex (1,3,4),true,(82937/250000)⟩⟩, .regular ⟨.polynomial 22,[10, 191, 5],⟨areaIndex (2,3,4),true,(4788/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4788/15625)⟩, ⟨areaIndex (1,3,4),true,(82937/250000)⟩, ⟨areaIndex (2,4,8),true,(9413/100000)⟩,
   ⟨areaIndex (1,4,7),true,(16487/125000)⟩, ⟨areaIndex (5,7,9),true,(41099/250000)⟩, ⟨areaIndex (3,7,8),true,(93299/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26713/250000)⟩, ⟨areaIndex (5,8,9),true,(6277/40000)⟩, ⟨areaIndex (2,5,8),true,(17887/100000)⟩,
   ⟨areaIndex (3,7,9),true,(57519/500000)⟩, ⟨areaIndex (1,3,9),true,(176829/1000000)⟩, ⟨areaIndex (2,3,7),true,(5329/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[186, 5, 179],⟨areaIndex (3,5,7),true,(279299/1000000)⟩⟩, .regular ⟨.polynomial 24,[139, 10, 5],⟨areaIndex (3,5,7),false,(507703/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 11, 178],⟨areaIndex (3,8,9),true,(301337/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,1,4),false,(167063/250000)⟩⟩,
   .regular ⟨.polynomial 27,[17],⟨areaIndex (1,3,4),false,(657067/1000000)⟩⟩, .regular ⟨.polynomial 29,[17],⟨areaIndex (1,2,5),true,(132227/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(10837/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 205, 212, 21, 148, 2],⟨areaIndex (1,3,8),false,(302823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[182, 7, 24, 208, 20, 204],⟨areaIndex (2,3,7),true,(106597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[183, 8, 25, 209, 19, 194],⟨areaIndex (3,7,9),true,(115061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[145, 9, 25, 1, 145],⟨areaIndex (2,5,7),false,(32569/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 192, 19, 13, 223, 24, 220],⟨areaIndex (0,1,8),true,(157457/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(157457/1000000)⟩, ⟨areaIndex (2,5,7),false,(32569/62500)⟩, ⟨areaIndex (3,7,9),true,(115061/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(106597/1000000)⟩, ⟨areaIndex (1,3,8),false,(302823/500000)⟩, ⟨areaIndex (2,4,5),false,(10837/15625)⟩,
   ⟨areaIndex (1,2,5),true,(132227/1000000)⟩, ⟨areaIndex (1,3,4),false,(657067/1000000)⟩, ⟨areaIndex (0,1,4),false,(167063/250000)⟩,
   ⟨areaIndex (3,8,9),true,(301337/1000000)⟩, ⟨areaIndex (3,5,7),false,(507703/1000000)⟩, ⟨areaIndex (3,5,7),true,(279299/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 191, 17, 198, 213, 28],⟨areaIndex (1,5,8),true,(187937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 192, 18, 199, 209, 28],⟨areaIndex (2,5,8),true,(22387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 193, 19, 200, 199, 18],⟨areaIndex (5,8,9),true,(157239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[153, 19, 5, 14, 153],⟨areaIndex (3,5,7),false,(3173/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[154, 20, 6, 15, 154],⟨areaIndex (5,7,9),false,(392777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[155, 2, 14, 203, 155],⟨areaIndex (3,8,9),false,(268449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 194, 8, 23, 219, 5, 215],⟨areaIndex (1,5,7),true,(288511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 195, 9, 24, 215, 5, 172],⟨areaIndex (2,5,7),true,(60007/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 225, 218],⟨areaIndex (0,1,4),true,(343457/1000000)⟩⟩, .regular ⟨.polynomial 4,[15, 215, 223, 217, 124],⟨areaIndex (1,2,3),true,(132239/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 21, 222, 218, 196],⟨areaIndex (2,3,7),true,(533/5000)⟩⟩, .regular ⟨.polynomial 7,[1, 208, 224, 217, 158],⟨areaIndex (1,3,9),true,(88419/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(88419/500000)⟩, ⟨areaIndex (2,3,7),true,(533/5000)⟩, ⟨areaIndex (1,2,3),true,(132239/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(343457/1000000)⟩, ⟨areaIndex (2,5,7),true,(60007/250000)⟩, ⟨areaIndex (1,5,7),true,(288511/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(268449/500000)⟩, ⟨areaIndex (5,7,9),false,(392777/1000000)⟩, ⟨areaIndex (3,5,7),false,(3173/6250)⟩,
   ⟨areaIndex (5,8,9),true,(157239/1000000)⟩, ⟨areaIndex (2,5,8),true,(22387/125000)⟩, ⟨areaIndex (1,5,8),true,(187937/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[224, 209, 0, 23, 198],⟨areaIndex (3,7,9),true,(115063/1000000)⟩⟩, .regular ⟨.polynomial 11,[221, 204, 5, 211, 9],⟨areaIndex (2,5,8),true,(179131/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[212, 30, 211, 205, 10],⟨areaIndex (5,8,9),true,(78623/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 209, 219, 26, 16],⟨areaIndex (3,4,7),true,(106919/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 204, 3, 207, 11],⟨areaIndex (3,7,8),true,(747/8000)⟩⟩, .regular ⟨.polynomial 34,[208, 5, 205, 230, 2, 229, 21],⟨areaIndex (5,7,9),true,(82299/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 212, 231, 222, 24, 2, 165],⟨areaIndex (1,4,7),true,(131919/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 212, 227, 229, 25, 219, 205],⟨areaIndex (2,4,8),true,(94139/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[232, 1, 4],⟨areaIndex (1,3,4),true,(165919/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 225, 5],⟨areaIndex (2,3,4),true,(306519/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[220, 5, 213],⟨areaIndex (3,5,7),true,(447/1600)⟩⟩, .regular ⟨.polynomial 24,[173, 10, 5],⟨areaIndex (3,5,7),false,(126869/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(126869/250000)⟩, ⟨areaIndex (3,5,7),true,(447/1600)⟩, ⟨areaIndex (2,3,4),true,(306519/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(165919/500000)⟩, ⟨areaIndex (2,4,8),true,(94139/1000000)⟩, ⟨areaIndex (1,4,7),true,(131919/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(82299/500000)⟩, ⟨areaIndex (3,7,8),true,(747/8000)⟩, ⟨areaIndex (3,4,7),true,(106919/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(78623/500000)⟩, ⟨areaIndex (2,5,8),true,(179131/1000000)⟩, ⟨areaIndex (3,7,9),true,(115063/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[7, 11, 212],⟨areaIndex (3,8,9),true,(150719/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,1,4),false,(334081/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17],⟨areaIndex (1,3,4),false,(656543/1000000)⟩⟩, .regular ⟨.polynomial 29,[17],⟨areaIndex (1,2,5),true,(132239/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(693481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 239, 246, 29, 182, 2],⟨areaIndex (1,3,8),false,(37841/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[216, 7, 23, 242, 20, 238],⟨areaIndex (2,3,7),true,(10661/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[217, 8, 24, 243, 19, 228],⟨areaIndex (3,7,9),true,(115077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[179, 9, 24, 1, 179],⟨areaIndex (2,5,7),false,(104203/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 226, 19, 13, 257, 24, 254],⟨areaIndex (0,1,8),true,(78847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 225, 17, 232, 247, 27],⟨areaIndex (1,5,8),true,(23511/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 226, 18, 233, 243, 27],⟨areaIndex (2,5,8),true,(179203/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(179203/1000000)⟩, ⟨areaIndex (1,5,8),true,(23511/125000)⟩, ⟨areaIndex (0,1,8),true,(78847/500000)⟩,
   ⟨areaIndex (2,5,7),false,(104203/200000)⟩, ⟨areaIndex (3,7,9),true,(115077/1000000)⟩, ⟨areaIndex (2,3,7),true,(10661/100000)⟩,
   ⟨areaIndex (1,3,8),false,(37841/62500)⟩, ⟨areaIndex (2,4,5),false,(693481/1000000)⟩, ⟨areaIndex (1,2,5),true,(132239/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(656543/1000000)⟩, ⟨areaIndex (0,1,4),false,(334081/500000)⟩, ⟨areaIndex (3,8,9),true,(150719/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 227, 19, 234, 233, 18],⟨areaIndex (5,8,9),true,(78673/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[187, 19, 5, 14, 187],⟨areaIndex (3,5,7),false,(253731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[188, 20, 6, 15, 188],⟨areaIndex (5,7,9),false,(78537/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[189, 2, 14, 237, 189],⟨areaIndex (3,8,9),false,(536791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 228, 8, 23, 253, 5, 249],⟨areaIndex (1,5,7),true,(144317/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 229, 9, 24, 249, 5, 206],⟨areaIndex (2,5,7),true,(240077/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 259, 252],⟨areaIndex (0,1,4),true,(171847/500000)⟩⟩, .regular ⟨.polynomial 4,[15, 249, 257, 251, 158],⟨areaIndex (1,2,3),true,(132241/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 21, 256, 252, 230],⟨areaIndex (2,3,7),true,(106611/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 242, 258, 251, 192],⟨areaIndex (1,3,9),true,(4421/25000)⟩⟩,
   .regular ⟨.polynomial 11,[254, 237, 4, 244, 8],⟨areaIndex (2,5,8),true,(11201/62500)⟩⟩, .regular ⟨.polynomial 12,[245, 29, 244, 238, 9],⟨areaIndex (5,8,9),true,(3147/20000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(3147/20000)⟩, ⟨areaIndex (2,5,8),true,(11201/62500)⟩, ⟨areaIndex (1,3,9),true,(4421/25000)⟩,
   ⟨areaIndex (2,3,7),true,(106611/1000000)⟩, ⟨areaIndex (1,2,3),true,(132241/1000000)⟩, ⟨areaIndex (0,1,4),true,(171847/500000)⟩,
   ⟨areaIndex (2,5,7),true,(240077/1000000)⟩, ⟨areaIndex (1,5,7),true,(144317/500000)⟩, ⟨areaIndex (3,8,9),false,(536791/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(78537/200000)⟩, ⟨areaIndex (3,5,7),false,(253731/500000)⟩, ⟨areaIndex (5,8,9),true,(78673/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 13,[3, 242, 252, 25, 15],⟨areaIndex (3,4,7),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 38,[26, 237, 17, 240, 10],⟨areaIndex (3,7,8),true,(46709/500000)⟩⟩,
   .regular ⟨.polynomial 34,[241, 4, 238, 263, 2, 262, 20],⟨areaIndex (5,7,9),true,(82333/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 245, 264, 255, 23, 2, 198],⟨areaIndex (1,4,7),true,(65963/500000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 245, 260, 262, 24, 252, 238],⟨areaIndex (2,4,8),true,(4707/50000)⟩⟩, .regular ⟨.polynomial 20,[265, 1, 4],⟨areaIndex (1,3,4),true,(331883/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 258, 5],⟨areaIndex (2,3,4),true,(38321/125000)⟩⟩, .regular ⟨.polynomial 39,[253, 5, 246],⟨areaIndex (3,5,7),true,(139709/500000)⟩⟩,
   .regular ⟨.polynomial 24,[206, 24, 5],⟨areaIndex (3,5,7),false,(253697/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 25, 245],⟨areaIndex (3,8,9),true,(60299/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,1,4),false,(668117/1000000)⟩⟩, .regular ⟨.polynomial 27,[16],⟨areaIndex (1,3,4),false,(328153/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(328153/500000)⟩, ⟨areaIndex (0,1,4),false,(668117/1000000)⟩, ⟨areaIndex (3,8,9),true,(60299/200000)⟩,
   ⟨areaIndex (3,5,7),false,(253697/500000)⟩, ⟨areaIndex (3,5,7),true,(139709/500000)⟩, ⟨areaIndex (2,3,4),true,(38321/125000)⟩,
   ⟨areaIndex (1,3,4),true,(331883/1000000)⟩, ⟨areaIndex (2,4,8),true,(4707/50000)⟩, ⟨areaIndex (1,4,7),true,(65963/500000)⟩,
   ⟨areaIndex (5,7,9),true,(82333/500000)⟩, ⟨areaIndex (3,7,8),true,(46709/500000)⟩, ⟨areaIndex (3,4,7),true,(106957/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[16],⟨areaIndex (1,2,5),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(86679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 272, 279, 28, 215, 2],⟨areaIndex (1,3,8),false,(60537/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[249, 7, 22, 275, 19, 271],⟨areaIndex (2,3,7),true,(106617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[250, 8, 23, 276, 18, 261],⟨areaIndex (3,7,9),true,(23017/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[212, 9, 23, 1, 212],⟨areaIndex (2,5,7),false,(104193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 259, 19, 13, 290, 23, 287],⟨areaIndex (0,1,8),true,(157791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 258, 17, 265, 280, 26],⟨areaIndex (1,5,8),true,(188141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 259, 18, 266, 276, 26],⟨areaIndex (2,5,8),true,(179241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 260, 19, 267, 266, 18],⟨areaIndex (5,8,9),true,(19673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[220, 19, 5, 14, 220],⟨areaIndex (3,5,7),false,(253693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[221, 20, 6, 15, 221],⟨areaIndex (5,7,9),false,(196317/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(196317/500000)⟩, ⟨areaIndex (3,5,7),false,(253693/500000)⟩, ⟨areaIndex (5,8,9),true,(19673/125000)⟩,
   ⟨areaIndex (2,5,8),true,(179241/1000000)⟩, ⟨areaIndex (1,5,8),true,(188141/1000000)⟩, ⟨areaIndex (0,1,8),true,(157791/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(104193/200000)⟩, ⟨areaIndex (3,7,9),true,(23017/200000)⟩, ⟨areaIndex (2,3,7),true,(106617/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(60537/100000)⟩, ⟨areaIndex (2,4,5),false,(86679/125000)⟩, ⟨areaIndex (1,2,5),true,(132241/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[222, 2, 14, 270, 222],⟨areaIndex (3,8,9),false,(536753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 261, 8, 23, 286, 5, 282],⟨areaIndex (1,5,7),true,(144339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 262, 9, 24, 282, 5, 239],⟨areaIndex (2,5,7),true,(120047/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 292, 285],⟨areaIndex (0,1,4),true,(343791/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[284, 267, 1, 274, 5],⟨areaIndex (2,5,8),true,(89623/500000)⟩⟩, .regular ⟨.polynomial 12,[275, 26, 274, 268, 6],⟨areaIndex (5,8,9),true,(78693/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 272, 282, 22, 12],⟨areaIndex (3,4,7),true,(53489/500000)⟩⟩, .regular ⟨.polynomial 38,[23, 267, 14, 270, 7],⟨areaIndex (3,7,8),true,(46721/500000)⟩⟩,
   .regular ⟨.polynomial 34,[271, 34, 268, 293, 2, 292, 17],⟨areaIndex (5,7,9),true,(32939/200000)⟩⟩, .regular ⟨.polynomial 17,[37, 275, 294, 285, 20, 2, 228],⟨areaIndex (1,4,7),true,(13193/100000)⟩⟩,
   .regular ⟨.polynomial 20,[294, 0, 3],⟨areaIndex (1,3,4),true,(82977/250000)⟩⟩, .regular ⟨.polynomial 22,[19, 287, 4],⟨areaIndex (2,3,4),true,(61319/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(61319/200000)⟩, ⟨areaIndex (1,3,4),true,(82977/250000)⟩, ⟨areaIndex (1,4,7),true,(13193/100000)⟩,
   ⟨areaIndex (5,7,9),true,(32939/200000)⟩, ⟨areaIndex (3,7,8),true,(46721/500000)⟩, ⟨areaIndex (3,4,7),true,(53489/500000)⟩,
   ⟨areaIndex (5,8,9),true,(78693/500000)⟩, ⟨areaIndex (2,5,8),true,(89623/500000)⟩, ⟨areaIndex (0,1,4),true,(343791/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(120047/500000)⟩, ⟨areaIndex (1,5,7),true,(144339/500000)⟩, ⟨areaIndex (3,8,9),false,(536753/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[282, 4, 275],⟨areaIndex (3,5,7),true,(139721/500000)⟩⟩, .regular ⟨.polynomial 24,[235, 20, 4],⟨areaIndex (3,5,7),false,(507357/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 21, 274],⟨areaIndex (3,8,9),true,(301527/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,1,4),false,(167023/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (1,3,4),false,(656209/1000000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,4,5),false,(138681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[2, 300, 307, 23, 243, 1],⟨areaIndex (1,3,8),false,(605333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[277, 6, 17, 303, 47, 299],⟨areaIndex (2,3,7),true,(5331/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[278, 7, 18, 304, 46, 289],⟨areaIndex (3,7,9),true,(115089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[240, 8, 18, 1, 240],⟨areaIndex (2,5,7),false,(260469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 287, 17, 41, 318, 18, 315],⟨areaIndex (0,1,8),true,(157829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 286, 15, 293, 308, 21],⟨areaIndex (1,5,8),true,(94081/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(94081/500000)⟩, ⟨areaIndex (0,1,8),true,(157829/1000000)⟩, ⟨areaIndex (2,5,7),false,(260469/500000)⟩,
   ⟨areaIndex (3,7,9),true,(115089/1000000)⟩, ⟨areaIndex (2,3,7),true,(5331/50000)⟩, ⟨areaIndex (1,3,8),false,(605333/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(138681/200000)⟩, ⟨areaIndex (1,3,4),false,(656209/1000000)⟩, ⟨areaIndex (0,1,4),false,(167023/250000)⟩,
   ⟨areaIndex (3,8,9),true,(301527/1000000)⟩, ⟨areaIndex (3,5,7),false,(507357/1000000)⟩, ⟨areaIndex (3,5,7),true,(139721/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 287, 16, 294, 304, 21],⟨areaIndex (2,5,8),true,(179257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 288, 17, 295, 294, 16],⟨areaIndex (5,8,9),true,(157401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[248, 17, 5, 13, 248],⟨areaIndex (3,5,7),false,(507353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[249, 18, 6, 14, 249],⟨areaIndex (5,7,9),false,(196303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[250, 2, 13, 298, 250],⟨areaIndex (3,8,9),false,(16773/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 289, 8, 21, 314, 5, 310],⟨areaIndex (1,5,7),true,(36087/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 290, 9, 22, 310, 5, 267],⟨areaIndex (2,5,7),true,(120051/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 320, 313],⟨areaIndex (0,1,4),true,(343829/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[312, 295, 1, 302, 5],⟨areaIndex (2,5,8),true,(8963/50000)⟩⟩, .regular ⟨.polynomial 12,[303, 24, 302, 296, 6],⟨areaIndex (5,8,9),true,(78701/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 300, 310, 21, 12],⟨areaIndex (3,4,7),true,(106989/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 295, 14, 298, 7],⟨areaIndex (3,7,8),true,(18691/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(18691/200000)⟩, ⟨areaIndex (3,4,7),true,(106989/1000000)⟩, ⟨areaIndex (5,8,9),true,(78701/500000)⟩,
   ⟨areaIndex (2,5,8),true,(8963/50000)⟩, ⟨areaIndex (0,1,4),true,(343829/1000000)⟩, ⟨areaIndex (2,5,7),true,(120051/500000)⟩,
   ⟨areaIndex (1,5,7),true,(36087/125000)⟩, ⟨areaIndex (3,8,9),false,(16773/31250)⟩, ⟨areaIndex (5,7,9),false,(196303/500000)⟩,
   ⟨areaIndex (3,5,7),false,(507353/1000000)⟩, ⟨areaIndex (5,8,9),true,(157401/1000000)⟩, ⟨areaIndex (2,5,8),true,(179257/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[299, 62, 296, 321, 2, 320, 17],⟨areaIndex (5,7,9),true,(164707/1000000)⟩⟩, .regular ⟨.polynomial 17,[65, 303, 322, 313, 48, 2, 256],⟨areaIndex (1,4,7),true,(131931/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[322, 0, 3],⟨areaIndex (1,3,4),true,(4149/12500)⟩⟩, .regular ⟨.polynomial 22,[19, 315, 4],⟨areaIndex (2,3,4),true,(306609/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[310, 4, 303],⟨areaIndex (3,5,7),true,(55891/200000)⟩⟩, .regular ⟨.polynomial 24,[263, 20, 4],⟨areaIndex (3,5,7),false,(507341/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 21, 302],⟨areaIndex (3,8,9),true,(37693/125000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,1,4),false,(8351/12500)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (1,3,4),false,(656171/1000000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,4,5),false,(693391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[2, 328, 335, 23, 271, 1],⟨areaIndex (1,3,8),false,(302659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[305, 6, 17, 331, 75, 327],⟨areaIndex (2,3,7),true,(53311/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(53311/500000)⟩, ⟨areaIndex (1,3,8),false,(302659/500000)⟩, ⟨areaIndex (2,4,5),false,(693391/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(656171/1000000)⟩, ⟨areaIndex (0,1,4),false,(8351/12500)⟩, ⟨areaIndex (3,8,9),true,(37693/125000)⟩,
   ⟨areaIndex (3,5,7),false,(507341/1000000)⟩, ⟨areaIndex (3,5,7),true,(55891/200000)⟩, ⟨areaIndex (2,3,4),true,(306609/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(4149/12500)⟩, ⟨areaIndex (1,4,7),true,(131931/1000000)⟩, ⟨areaIndex (5,7,9),true,(164707/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[306, 7, 18, 332, 74, 317],⟨areaIndex (3,7,9),true,(28773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[268, 8, 18, 1, 268],⟨areaIndex (2,5,7),false,(520923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 315, 17, 69, 346, 18, 343],⟨areaIndex (0,1,8),true,(31569/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 314, 15, 321, 336, 21],⟨areaIndex (1,5,8),true,(47043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 315, 16, 322, 332, 21],⟨areaIndex (2,5,8),true,(2801/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 316, 17, 323, 322, 16],⟨areaIndex (5,8,9),true,(4919/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[276, 17, 5, 13, 276],⟨areaIndex (3,5,7),false,(253669/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[277, 18, 6, 14, 277],⟨areaIndex (5,7,9),false,(39259/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[278, 2, 13, 326, 278],⟨areaIndex (3,8,9),false,(536729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 317, 8, 21, 342, 5, 338],⟨areaIndex (1,5,7),true,(57741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 318, 9, 22, 338, 5, 295],⟨areaIndex (2,5,7),true,(48021/200000)⟩⟩, .regular ⟨.polynomial 33,[8, 348, 341],⟨areaIndex (0,1,4),true,(68769/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(68769/200000)⟩, ⟨areaIndex (2,5,7),true,(48021/200000)⟩, ⟨areaIndex (1,5,7),true,(57741/200000)⟩,
   ⟨areaIndex (3,8,9),false,(536729/1000000)⟩, ⟨areaIndex (5,7,9),false,(39259/100000)⟩, ⟨areaIndex (3,5,7),false,(253669/500000)⟩,
   ⟨areaIndex (5,8,9),true,(4919/31250)⟩, ⟨areaIndex (2,5,8),true,(2801/15625)⟩, ⟨areaIndex (1,5,8),true,(47043/250000)⟩,
   ⟨areaIndex (0,1,8),true,(31569/200000)⟩, ⟨areaIndex (2,5,7),false,(520923/1000000)⟩, ⟨areaIndex (3,7,9),true,(28773/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[345, 323, 2, 330, 5],⟨areaIndex (1,5,8),true,(94087/500000)⟩⟩, .regular ⟨.polynomial 12,[331, 24, 330, 324, 6],⟨areaIndex (5,8,9),true,(157409/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 328, 338, 21, 12],⟨areaIndex (3,4,7),true,(26749/250000)⟩⟩, .regular ⟨.polynomial 38,[22, 323, 14, 326, 7],⟨areaIndex (3,7,8),true,(93463/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[327, 90, 324, 349, 2, 348, 17],⟨areaIndex (5,7,9),true,(164713/1000000)⟩⟩, .regular ⟨.polynomial 21,[347, 4, 330],⟨areaIndex (1,4,5),true,(187087/500000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 342, 3],⟨areaIndex (2,3,4),true,(153309/500000)⟩⟩, .regular ⟨.polynomial 39,[337, 3, 330],⟨areaIndex (3,5,7),true,(279463/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[290, 19, 3],⟨areaIndex (3,5,7),false,(126833/250000)⟩⟩, .regular ⟨.polynomial 25,[5, 20, 329],⟨areaIndex (3,8,9),true,(60311/200000)⟩⟩,
   .regular ⟨.polynomial 27,[10],⟨areaIndex (1,3,4),false,(131231/200000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(346691/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(346691/500000)⟩, ⟨areaIndex (1,3,4),false,(131231/200000)⟩, ⟨areaIndex (3,8,9),true,(60311/200000)⟩,
   ⟨areaIndex (3,5,7),false,(126833/250000)⟩, ⟨areaIndex (3,5,7),true,(279463/1000000)⟩, ⟨areaIndex (2,3,4),true,(153309/500000)⟩,
   ⟨areaIndex (1,4,5),true,(187087/500000)⟩, ⟨areaIndex (5,7,9),true,(164713/1000000)⟩, ⟨areaIndex (3,7,8),true,(93463/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26749/250000)⟩, ⟨areaIndex (5,8,9),true,(157409/1000000)⟩, ⟨areaIndex (1,5,8),true,(94087/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[330, 4, 14, 356, 100, 352],⟨areaIndex (2,3,7),true,(106623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[331, 5, 15, 357, 99, 342],⟨areaIndex (3,7,9),true,(115093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[293, 6, 15, 1, 2, 295],⟨areaIndex (4,5,7),false,(477591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 338, 11, 345, 360, 17],⟨areaIndex (1,5,8),true,(188177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 339, 12, 346, 356, 17],⟨areaIndex (2,5,8),true,(44817/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[8, 340, 13, 347, 346, 12],⟨areaIndex (5,8,9),true,(39353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[300, 13, 4, 10, 300],⟨areaIndex (3,5,7),false,(507331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[301, 1, 9, 349, 301],⟨areaIndex (3,8,9),false,(21469/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 340, 6, 16, 360, 3, 317],⟨areaIndex (2,5,7),true,(240107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[6, 344, 345, 346, 354, 2],⟨areaIndex (3,5,8),false,(291639/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(291639/1000000)⟩, ⟨areaIndex (2,5,7),true,(240107/1000000)⟩, ⟨areaIndex (3,8,9),false,(21469/40000)⟩,
   ⟨areaIndex (3,5,7),false,(507331/1000000)⟩, ⟨areaIndex (5,8,9),true,(39353/250000)⟩, ⟨areaIndex (2,5,8),true,(44817/250000)⟩,
   ⟨areaIndex (1,5,8),true,(188177/1000000)⟩, ⟨areaIndex (4,5,7),false,(477591/1000000)⟩, ⟨areaIndex (3,7,9),true,(115093/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(106623/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,4),false,(131231/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(187087/500000)⟩, ⟨areaIndex (1,5,8),true,(188177/1000000)⟩, ⟨areaIndex (2,3,4),true,(153309/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(240107/1000000)⟩, ⟨areaIndex (3,5,7),false,(507331/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(291639/1000000)⟩, ⟨areaIndex (3,8,9),true,(60311/200000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(164713/1000000)⟩, ⟨areaIndex (5,8,9),true,(39353/250000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpppStage0
