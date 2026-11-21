module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(712649/1000000)), ((21139/200000),(494029/1000000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((331587/1000000),(152899/200000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((484303/1000000),(160083/200000)), ((237693/1000000),(63031/100000)), ((6047/40000),(616897/1000000)), ((111549/250000),(892941/1000000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (2,3,4),false,(40836187/62500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,8),false,(153000973041/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36381698809/50000000000)⟩,
   ⟨areaIndex (0,3,4),false,(168806379609/250000000000)⟩, ⟨areaIndex (0,1,3),false,(808664030179/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(331587/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩,
   ⟨areaIndex (1,5,9),true,(54641690203/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(47254876657/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (40836187/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (153000973041/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36381698809/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (168806379609/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (808664030179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (331587/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (47254876657/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 5 7 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 1 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 7 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,7,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,5,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 1 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 28, 21],⟨areaIndex (2,5,7),false,(582129/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 18, 13],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 35, 44, 38, 12],⟨areaIndex (1,2,5),true,(95549/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 30, 37, 32, 4],⟨areaIndex (1,2,3),true,(123983/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 29, 32, 30, 8],⟨areaIndex (2,5,7),true,(76109/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 26, 37, 34, 12],⟨areaIndex (2,3,7),true,(52117/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 25, 39, 33, 9],⟨areaIndex (1,3,9),true,(81049/500000)⟩⟩, .regular ⟨.polynomial 7,[39, 26, 0, 28, 14],⟨areaIndex (3,7,9),true,(110857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 29, 41, 3, 11],⟨areaIndex (1,5,7),true,(145651/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 22, 0, 29, 7],⟨areaIndex (1,5,8),true,(32703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 22, 29, 23, 8],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 27, 36, 32, 10],⟨areaIndex (3,4,7),true,(94529/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(94529/1000000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (1,5,8),true,(32703/250000)⟩,
   ⟨areaIndex (1,5,7),true,(145651/1000000)⟩, ⟨areaIndex (3,7,9),true,(110857/1000000)⟩, ⟨areaIndex (1,3,9),true,(81049/500000)⟩,
   ⟨areaIndex (2,3,7),true,(52117/500000)⟩, ⟨areaIndex (2,5,7),true,(76109/500000)⟩, ⟨areaIndex (1,2,3),true,(123983/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(95549/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (2,5,7),false,(582129/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 31, 42, 39, 17],⟨areaIndex (2,5,9),true,(60281/500000)⟩⟩, .regular ⟨.polynomial 13,[39, 45, 29, 9, 38, 46, 21],⟨areaIndex (2,5,7),true,(184223/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 7, 25, 47, 3, 46, 20],⟨areaIndex (5,7,9),true,(7723/62500)⟩⟩, .regular ⟨.polynomial 15,[59, 40, 47, 56, 54, 50, 19],⟨areaIndex (0,1,7),true,(53379/500000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 41, 37, 51, 48, 42, 20],⟨areaIndex (1,5,7),true,(19193/100000)⟩⟩, .regular ⟨.polynomial 17,[13, 33, 50, 42, 14, 5, 20],⟨areaIndex (1,4,7),true,(58819/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 57, 50],⟨areaIndex (0,1,3),true,(146379/500000)⟩⟩, .regular ⟨.polynomial 19,[51, 1, 7],⟨areaIndex (1,3,4),true,(305167/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 10, 35],⟨areaIndex (1,4,5),true,(79203/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 46, 9],⟨areaIndex (2,3,4),true,(291763/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 14, 7],⟨areaIndex (3,5,7),false,(289841/500000)⟩⟩, .regular ⟨.polynomial 23,[41, 15, 34],⟨areaIndex (3,8,9),true,(296857/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(296857/1000000)⟩, ⟨areaIndex (3,5,7),false,(289841/500000)⟩, ⟨areaIndex (2,3,4),true,(291763/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(79203/250000)⟩, ⟨areaIndex (1,3,4),true,(305167/1000000)⟩, ⟨areaIndex (0,1,3),true,(146379/500000)⟩,
   ⟨areaIndex (1,4,7),true,(58819/500000)⟩, ⟨areaIndex (1,5,7),true,(19193/100000)⟩, ⟨areaIndex (0,1,7),true,(53379/500000)⟩,
   ⟨areaIndex (5,7,9),true,(7723/62500)⟩, ⟨areaIndex (2,5,7),true,(184223/1000000)⟩, ⟨areaIndex (2,5,9),true,(60281/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[64],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[68],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[49],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 26,[46],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24],⟨areaIndex (1,2,5),true,(123983/1000000)⟩⟩, .regular ⟨.polynomial 28,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (2,4,5),false,(708237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[40, 53, 68, 69, 6, 5],⟨areaIndex (1,3,8),false,(9714/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[39, 53, 15, 64, 12, 55],⟨areaIndex (3,4,7),true,(94721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[37, 0, 58, 27, 78, 14, 76],⟨areaIndex (0,1,7),true,(30221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[38, 1, 59, 28, 5, 67, 13],⟨areaIndex (1,5,7),true,(121059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 56, 21, 29, 5],⟨areaIndex (2,5,7),false,(261883/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(261883/500000)⟩, ⟨areaIndex (1,5,7),true,(121059/500000)⟩, ⟨areaIndex (0,1,7),true,(30221/200000)⟩,
   ⟨areaIndex (3,4,7),true,(94721/1000000)⟩, ⟨areaIndex (1,3,8),false,(9714/15625)⟩, ⟨areaIndex (2,4,5),false,(708237/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(123983/1000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[6, 57, 22, 30, 5, 8],⟨areaIndex (4,5,7),false,(520801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[14, 50, 55, 57, 70, 2],⟨areaIndex (1,5,8),true,(4913/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 51, 56, 58, 67, 24],⟨areaIndex (2,5,8),true,(18491/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[16, 52, 57, 59, 58, 24],⟨areaIndex (5,8,9),true,(32791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[13, 0, 16, 60, 13],⟨areaIndex (3,8,9),false,(562973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 52, 33, 59, 74, 3, 71],⟨areaIndex (1,5,7),true,(52653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 53, 34, 60, 71, 3, 29],⟨areaIndex (2,5,7),true,(2849/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 54, 35, 61, 62, 3],⟨areaIndex (5,7,9),true,(17559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[7, 57, 58, 59, 87, 86, 10],⟨areaIndex (0,1,8),true,(13659/100000)⟩⟩, .regular ⟨.polynomial 30,[11, 84, 77],⟨areaIndex (0,1,3),true,(67421/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 83, 77],⟨areaIndex (0,1,4),true,(32259/100000)⟩⟩, .regular ⟨.polynomial 1,[20, 39, 3],⟨areaIndex (3,5,7),false,(8372/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(8372/15625)⟩, ⟨areaIndex (0,1,4),true,(32259/100000)⟩, ⟨areaIndex (0,1,3),true,(67421/200000)⟩,
   ⟨areaIndex (0,1,8),true,(13659/100000)⟩, ⟨areaIndex (5,7,9),true,(17559/125000)⟩, ⟨areaIndex (2,5,7),true,(2849/12500)⟩,
   ⟨areaIndex (1,5,7),true,(52653/200000)⟩, ⟨areaIndex (3,8,9),false,(562973/1000000)⟩, ⟨areaIndex (5,8,9),true,(32791/250000)⟩,
   ⟨areaIndex (2,5,8),true,(18491/125000)⟩, ⟨areaIndex (1,5,8),true,(4913/31250)⟩, ⟨areaIndex (4,5,7),false,(520801/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[19, 75, 82, 77, 49],⟨areaIndex (1,2,3),true,(128213/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 70, 81, 78, 56],⟨areaIndex (2,3,7),true,(52713/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 69, 83, 77, 20],⟨areaIndex (1,3,9),true,(173757/1000000)⟩⟩, .regular ⟨.polynomial 7,[83, 70, 0, 72, 58],⟨areaIndex (3,7,9),true,(57071/500000)⟩⟩,
   .regular ⟨.polynomial 32,[81, 65, 9, 72, 4],⟨areaIndex (2,5,8),true,(1341/8000)⟩⟩, .regular ⟨.polynomial 10,[73, 9, 72, 66, 5],⟨areaIndex (5,8,9),true,(144839/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 70, 79, 75, 18],⟨areaIndex (3,4,7),true,(105697/1000000)⟩⟩, .regular ⟨.polynomial 14,[68, 4, 66, 88, 1, 87, 23],⟨areaIndex (5,7,9),true,(9877/62500)⟩⟩,
   .regular ⟨.polynomial 17,[7, 72, 89, 81, 27, 1, 26],⟨areaIndex (1,4,7),true,(64771/500000)⟩⟩, .regular ⟨.polynomial 19,[89, 0, 2],⟨areaIndex (1,3,4),true,(328239/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 83, 3],⟨areaIndex (2,3,4),true,(304123/1000000)⟩⟩, .regular ⟨.polynomial 33,[29, 9, 80],⟨areaIndex (2,5,7),false,(261287/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(261287/500000)⟩, ⟨areaIndex (2,3,4),true,(304123/1000000)⟩, ⟨areaIndex (1,3,4),true,(328239/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64771/500000)⟩, ⟨areaIndex (5,7,9),true,(9877/62500)⟩, ⟨areaIndex (3,4,7),true,(105697/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(144839/1000000)⟩, ⟨areaIndex (2,5,8),true,(1341/8000)⟩, ⟨areaIndex (3,7,9),true,(57071/500000)⟩,
   ⟨areaIndex (1,3,9),true,(173757/1000000)⟩, ⟨areaIndex (2,3,7),true,(52713/500000)⟩, ⟨areaIndex (1,2,3),true,(128213/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[30, 62, 79],⟨areaIndex (2,5,9),false,(38243/62500)⟩⟩, .regular ⟨.polynomial 35,[85, 8, 76],⟨areaIndex (2,4,5),true,(2829/8000)⟩⟩,
   .regular ⟨.polynomial 22,[35, 10, 6],⟨areaIndex (3,5,7),false,(514963/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 11, 74],⟨areaIndex (3,8,9),true,(150071/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (0,1,4),false,(671761/1000000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (1,3,4),false,(67741/100000)⟩⟩,
   .regular ⟨.polynomial 27,[17],⟨areaIndex (1,2,5),true,(128213/1000000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,4,5),false,(695877/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(5171/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 100, 106, 24, 44, 3],⟨areaIndex (1,3,8),false,(612321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 15, 95, 20, 115, 24, 23],⟨areaIndex (0,1,7),true,(2587/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[41, 92, 28, 21, 3, 43],⟨areaIndex (4,5,7),false,(486899/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(486899/1000000)⟩, ⟨areaIndex (0,1,7),true,(2587/15625)⟩, ⟨areaIndex (1,3,8),false,(612321/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(5171/8000)⟩, ⟨areaIndex (2,4,5),false,(695877/1000000)⟩, ⟨areaIndex (1,2,5),true,(128213/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(67741/100000)⟩, ⟨areaIndex (0,1,4),false,(671761/1000000)⟩, ⟨areaIndex (3,8,9),true,(150071/500000)⟩,
   ⟨areaIndex (3,5,7),false,(514963/1000000)⟩, ⟨areaIndex (2,4,5),true,(2829/8000)⟩, ⟨areaIndex (2,5,9),false,(38243/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 85, 90, 92, 105, 30],⟨areaIndex (1,5,8),true,(90397/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 86, 91, 93, 102, 30],⟨areaIndex (2,5,8),true,(174411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 87, 92, 94, 93, 18],⟨areaIndex (5,8,9),true,(153873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[48, 0, 11, 95, 48],⟨areaIndex (3,8,9),false,(67533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 87, 24, 94, 109, 3, 106],⟨areaIndex (1,5,7),true,(17699/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 88, 25, 95, 106, 3, 64],⟨areaIndex (2,5,7),true,(119097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 91, 92, 93, 31, 120, 7],⟨areaIndex (0,1,8),true,(150713/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 118, 111],⟨areaIndex (0,1,3),true,(21973/62500)⟩⟩,
   .regular ⟨.polynomial 31,[1, 117, 111],⟨areaIndex (0,1,4),true,(336713/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 108, 115, 110, 20],⟨areaIndex (1,2,3),true,(131629/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 103, 114, 111, 89],⟨areaIndex (2,3,7),true,(26597/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 102, 116, 110, 53],⟨areaIndex (1,3,9),true,(176371/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(176371/1000000)⟩, ⟨areaIndex (2,3,7),true,(26597/250000)⟩, ⟨areaIndex (1,2,3),true,(131629/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(336713/1000000)⟩, ⟨areaIndex (0,1,3),true,(21973/62500)⟩, ⟨areaIndex (0,1,8),true,(150713/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(119097/500000)⟩, ⟨areaIndex (1,5,7),true,(17699/62500)⟩, ⟨areaIndex (3,8,9),false,(67533/125000)⟩,
   ⟨areaIndex (5,8,9),true,(153873/1000000)⟩, ⟨areaIndex (2,5,8),true,(174411/1000000)⟩, ⟨areaIndex (1,5,8),true,(90397/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[116, 103, 0, 105, 91],⟨areaIndex (3,7,9),true,(57439/500000)⟩⟩, .regular ⟨.polynomial 32,[114, 98, 7, 105, 22],⟨areaIndex (2,5,8),true,(88133/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 102, 111, 107, 26],⟨areaIndex (3,4,7),true,(26613/250000)⟩⟩, .regular ⟨.polynomial 14,[100, 3, 98, 120, 12, 119, 17],⟨areaIndex (5,7,9),true,(162221/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 104, 121, 113, 21, 1, 58],⟨areaIndex (1,4,7),true,(16399/125000)⟩⟩, .regular ⟨.polynomial 36,[7, 104, 118, 120, 22, 111, 96],⟨areaIndex (2,4,8),true,(18741/200000)⟩⟩,
   .regular ⟨.polynomial 19,[122, 1, 3],⟨areaIndex (1,3,4),true,(82661/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 116, 4],⟨areaIndex (2,3,4),true,(3823/12500)⟩⟩,
   .regular ⟨.polynomial 33,[62, 9, 113],⟨areaIndex (2,5,7),false,(130403/250000)⟩⟩, .regular ⟨.polynomial 35,[3, 7, 108],⟨areaIndex (2,4,5),true,(362971/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 9, 6],⟨areaIndex (3,5,7),false,(255019/500000)⟩⟩, .regular ⟨.polynomial 22,[116, 68, 10],⟨areaIndex (5,7,9),false,(393259/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(393259/1000000)⟩, ⟨areaIndex (3,5,7),false,(255019/500000)⟩, ⟨areaIndex (2,4,5),true,(362971/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(130403/250000)⟩, ⟨areaIndex (2,3,4),true,(3823/12500)⟩, ⟨areaIndex (1,3,4),true,(82661/250000)⟩,
   ⟨areaIndex (2,4,8),true,(18741/200000)⟩, ⟨areaIndex (1,4,7),true,(16399/125000)⟩, ⟨areaIndex (5,7,9),true,(162221/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26613/250000)⟩, ⟨areaIndex (2,5,8),true,(88133/500000)⟩, ⟨areaIndex (3,7,9),true,(57439/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[114, 11, 107],⟨areaIndex (3,8,9),true,(150439/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,1,4),false,(167339/250000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (1,3,4),false,(663287/1000000)⟩⟩, .regular ⟨.polynomial 27,[17],⟨areaIndex (1,2,5),true,(131629/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (2,4,5),false,(8677/12500)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(637029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 133, 139, 23, 77, 3],⟨areaIndex (1,3,8),false,(60783/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 16, 128, 20, 148, 23, 22],⟨areaIndex (0,1,7),true,(3429/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[74, 125, 26, 21, 3, 76],⟨areaIndex (4,5,7),false,(239661/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 118, 123, 125, 138, 28],⟨areaIndex (1,5,8),true,(186171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 119, 124, 126, 135, 28],⟨areaIndex (2,5,8),true,(11123/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 120, 125, 127, 126, 19],⟨areaIndex (5,8,9),true,(78061/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(78061/500000)⟩, ⟨areaIndex (2,5,8),true,(11123/62500)⟩, ⟨areaIndex (1,5,8),true,(186171/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(239661/500000)⟩, ⟨areaIndex (0,1,7),true,(3429/20000)⟩, ⟨areaIndex (1,3,8),false,(60783/100000)⟩,
   ⟨areaIndex (2,3,4),false,(637029/1000000)⟩, ⟨areaIndex (2,4,5),false,(8677/12500)⟩, ⟨areaIndex (1,2,5),true,(131629/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(663287/1000000)⟩, ⟨areaIndex (0,1,4),false,(167339/250000)⟩, ⟨areaIndex (3,8,9),true,(150439/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[81, 0, 11, 128, 81],⟨areaIndex (3,8,9),false,(107603/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 120, 24, 127, 142, 3, 139],⟨areaIndex (1,5,7),true,(28713/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 121, 25, 128, 139, 3, 97],⟨areaIndex (2,5,7),true,(239519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 124, 125, 126, 30, 153, 7],⟨areaIndex (0,1,8),true,(155507/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 151, 144],⟨areaIndex (0,1,3),true,(7149/20000)⟩⟩, .regular ⟨.polynomial 31,[1, 150, 144],⟨areaIndex (0,1,4),true,(341507/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 141, 148, 143, 53],⟨areaIndex (1,2,3),true,(33037/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 136, 147, 144, 122],⟨areaIndex (2,3,7),true,(21307/200000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 135, 149, 143, 86],⟨areaIndex (1,3,9),true,(2762/15625)⟩⟩, .regular ⟨.polynomial 7,[149, 136, 0, 138, 124],⟨areaIndex (3,7,9),true,(11499/100000)⟩⟩,
   .regular ⟨.polynomial 32,[147, 131, 7, 138, 23],⟨areaIndex (2,5,8),true,(17821/100000)⟩⟩, .regular ⟨.polynomial 11,[3, 135, 144, 140, 26],⟨areaIndex (3,4,7),true,(106727/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(106727/1000000)⟩, ⟨areaIndex (2,5,8),true,(17821/100000)⟩, ⟨areaIndex (3,7,9),true,(11499/100000)⟩,
   ⟨areaIndex (1,3,9),true,(2762/15625)⟩, ⟨areaIndex (2,3,7),true,(21307/200000)⟩, ⟨areaIndex (1,2,3),true,(33037/250000)⟩,
   ⟨areaIndex (0,1,4),true,(341507/1000000)⟩, ⟨areaIndex (0,1,3),true,(7149/20000)⟩, ⟨areaIndex (0,1,8),true,(155507/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(239519/1000000)⟩, ⟨areaIndex (1,5,7),true,(28713/100000)⟩, ⟨areaIndex (3,8,9),false,(107603/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[141, 131, 2, 133, 24],⟨areaIndex (3,7,8),true,(23293/250000)⟩⟩, .regular ⟨.polynomial 14,[134, 4, 132, 154, 13, 153, 18],⟨areaIndex (5,7,9),true,(10239/62500)⟩⟩,
   .regular ⟨.polynomial 17,[7, 138, 155, 147, 22, 2, 92],⟨areaIndex (1,4,7),true,(131793/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 138, 152, 154, 23, 145, 130],⟨areaIndex (2,4,8),true,(47037/500000)⟩⟩,
   .regular ⟨.polynomial 19,[156, 1, 4],⟨areaIndex (1,3,4),true,(1036/3125)⟩⟩, .regular ⟨.polynomial 21,[9, 150, 5],⟨areaIndex (2,3,4),true,(153131/500000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 7, 141],⟨areaIndex (2,4,5),true,(91321/250000)⟩⟩, .regular ⟨.polynomial 38,[147, 6, 140],⟨areaIndex (3,5,7),true,(69793/250000)⟩⟩,
   .regular ⟨.polynomial 22,[101, 10, 6],⟨areaIndex (3,5,7),false,(508323/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 11, 140],⟨areaIndex (3,8,9),true,(150581/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (0,1,4),false,(2089/3125)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (1,3,4),false,(658493/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(658493/1000000)⟩, ⟨areaIndex (0,1,4),false,(2089/3125)⟩, ⟨areaIndex (3,8,9),true,(150581/500000)⟩,
   ⟨areaIndex (3,5,7),false,(508323/1000000)⟩, ⟨areaIndex (3,5,7),true,(69793/250000)⟩, ⟨areaIndex (2,4,5),true,(91321/250000)⟩,
   ⟨areaIndex (2,3,4),true,(153131/500000)⟩, ⟨areaIndex (1,3,4),true,(1036/3125)⟩, ⟨areaIndex (2,4,8),true,(47037/500000)⟩,
   ⟨areaIndex (1,4,7),true,(131793/1000000)⟩, ⟨areaIndex (5,7,9),true,(10239/62500)⟩, ⟨areaIndex (3,7,8),true,(23293/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[17],⟨areaIndex (1,2,5),true,(33037/250000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,4,5),false,(346869/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(158679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 166, 172, 23, 110, 3],⟨areaIndex (1,3,8),false,(606153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[143, 8, 26, 168, 21, 165],⟨areaIndex (2,3,7),true,(53279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[144, 9, 27, 169, 20, 156],⟨areaIndex (3,7,9),true,(115021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 18, 163, 1, 183, 25, 24],⟨areaIndex (0,1,7),true,(173467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[109, 11, 28, 2, 109],⟨areaIndex (2,5,7),false,(52127/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[110, 12, 29, 3, 6, 112],⟨areaIndex (4,5,7),false,(478189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[12, 154, 20, 161, 174, 31],⟨areaIndex (1,5,8),true,(187521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 155, 21, 162, 171, 31],⟨areaIndex (2,5,8),true,(178811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 156, 22, 163, 162, 21],⟨areaIndex (5,8,9),true,(78471/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(78471/500000)⟩, ⟨areaIndex (2,5,8),true,(178811/1000000)⟩, ⟨areaIndex (1,5,8),true,(187521/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(478189/1000000)⟩, ⟨areaIndex (2,5,7),false,(52127/100000)⟩, ⟨areaIndex (0,1,7),true,(173467/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(115021/1000000)⟩, ⟨areaIndex (2,3,7),true,(53279/500000)⟩, ⟨areaIndex (1,3,8),false,(606153/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(158679/250000)⟩, ⟨areaIndex (2,4,5),false,(346869/500000)⟩, ⟨areaIndex (1,2,5),true,(33037/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[117, 22, 6, 16, 117],⟨areaIndex (3,5,7),false,(127073/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[118, 23, 7, 17, 118],⟨areaIndex (5,7,9),false,(24559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[119, 2, 16, 166, 119],⟨areaIndex (3,8,9),false,(107439/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 158, 9, 26, 180, 5, 177],⟨areaIndex (1,5,7),true,(18011/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 159, 10, 27, 177, 5, 135],⟨areaIndex (2,5,7),true,(239897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[8, 162, 163, 164, 35, 191, 10],⟨areaIndex (0,1,8),true,(7849/50000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 187, 181],⟨areaIndex (0,1,4),true,(17149/50000)⟩⟩, .regular ⟨.polynomial 3,[18, 178, 185, 180, 90],⟨areaIndex (1,2,3),true,(132227/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 24, 184, 181, 159],⟨areaIndex (2,3,7),true,(5329/50000)⟩⟩, .regular ⟨.polynomial 6,[1, 172, 186, 180, 123],⟨areaIndex (1,3,9),true,(176829/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[186, 173, 0, 26, 161],⟨areaIndex (3,7,9),true,(57519/500000)⟩⟩, .regular ⟨.polynomial 32,[184, 168, 6, 175, 10],⟨areaIndex (2,5,8),true,(178891/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(178891/1000000)⟩, ⟨areaIndex (3,7,9),true,(57519/500000)⟩, ⟨areaIndex (1,3,9),true,(176829/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5329/50000)⟩, ⟨areaIndex (1,2,3),true,(132227/1000000)⟩, ⟨areaIndex (0,1,4),true,(17149/50000)⟩,
   ⟨areaIndex (0,1,8),true,(7849/50000)⟩, ⟨areaIndex (2,5,7),true,(239897/1000000)⟩, ⟨areaIndex (1,5,7),true,(18011/62500)⟩,
   ⟨areaIndex (3,8,9),false,(107439/200000)⟩, ⟨areaIndex (5,7,9),false,(24559/62500)⟩, ⟨areaIndex (3,5,7),false,(127073/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 10,[176, 34, 175, 169, 11],⟨areaIndex (5,8,9),true,(19619/125000)⟩⟩, .regular ⟨.polynomial 11,[4, 173, 182, 29, 17],⟨areaIndex (3,4,7),true,(26713/250000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 169, 3, 171, 12],⟨areaIndex (3,7,8),true,(93299/1000000)⟩⟩, .regular ⟨.polynomial 14,[172, 5, 170, 192, 2, 191, 23],⟨areaIndex (5,7,9),true,(82207/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 176, 193, 185, 27, 2, 130],⟨areaIndex (1,4,7),true,(16487/125000)⟩⟩, .regular ⟨.polynomial 36,[9, 176, 190, 192, 28, 183, 168],⟨areaIndex (2,4,8),true,(9413/100000)⟩⟩,
   .regular ⟨.polynomial 19,[194, 1, 4],⟨areaIndex (1,3,4),true,(82937/250000)⟩⟩, .regular ⟨.polynomial 21,[10, 188, 5],⟨areaIndex (2,3,4),true,(4788/15625)⟩⟩,
   .regular ⟨.polynomial 38,[184, 5, 177],⟨areaIndex (3,5,7),true,(279299/1000000)⟩⟩, .regular ⟨.polynomial 22,[138, 10, 5],⟨areaIndex (3,5,7),false,(101537/200000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 11, 177],⟨areaIndex (3,8,9),true,(301337/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,1,4),false,(167063/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(167063/250000)⟩, ⟨areaIndex (3,8,9),true,(301337/1000000)⟩, ⟨areaIndex (3,5,7),false,(101537/200000)⟩,
   ⟨areaIndex (3,5,7),true,(279299/1000000)⟩, ⟨areaIndex (2,3,4),true,(4788/15625)⟩, ⟨areaIndex (1,3,4),true,(82937/250000)⟩,
   ⟨areaIndex (2,4,8),true,(9413/100000)⟩, ⟨areaIndex (1,4,7),true,(16487/125000)⟩, ⟨areaIndex (5,7,9),true,(82207/500000)⟩,
   ⟨areaIndex (3,7,8),true,(93299/1000000)⟩, ⟨areaIndex (3,4,7),true,(26713/250000)⟩, ⟨areaIndex (5,8,9),true,(19619/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[17],⟨areaIndex (1,3,4),false,(32851/50000)⟩⟩, .regular ⟨.polynomial 27,[17],⟨areaIndex (1,2,5),true,(132227/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(10837/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 202, 208, 21, 146, 2],⟨areaIndex (1,3,8),false,(60563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[179, 7, 24, 204, 20, 201],⟨areaIndex (2,3,7),true,(106597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[180, 8, 25, 205, 19, 192],⟨areaIndex (3,7,9),true,(115061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[144, 9, 25, 1, 144],⟨areaIndex (2,5,7),false,(32569/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 190, 19, 13, 220, 24, 217],⟨areaIndex (0,1,8),true,(39369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 189, 17, 196, 209, 28],⟨areaIndex (1,5,8),true,(187949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 190, 18, 197, 206, 28],⟨areaIndex (2,5,8),true,(35821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 191, 19, 198, 197, 18],⟨areaIndex (5,8,9),true,(2457/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[152, 19, 5, 14, 152],⟨areaIndex (3,5,7),false,(253831/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(253831/500000)⟩, ⟨areaIndex (5,8,9),true,(2457/15625)⟩, ⟨areaIndex (2,5,8),true,(35821/200000)⟩,
   ⟨areaIndex (1,5,8),true,(187949/1000000)⟩, ⟨areaIndex (0,1,8),true,(39369/250000)⟩, ⟨areaIndex (2,5,7),false,(32569/62500)⟩,
   ⟨areaIndex (3,7,9),true,(115061/1000000)⟩, ⟨areaIndex (2,3,7),true,(106597/1000000)⟩, ⟨areaIndex (1,3,8),false,(60563/100000)⟩,
   ⟨areaIndex (2,4,5),false,(10837/15625)⟩, ⟨areaIndex (1,2,5),true,(132227/1000000)⟩, ⟨areaIndex (1,3,4),false,(32851/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[153, 20, 6, 15, 153],⟨areaIndex (5,7,9),false,(392777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[154, 2, 14, 201, 154],⟨areaIndex (3,8,9),false,(536889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 193, 8, 23, 215, 5, 212],⟨areaIndex (1,5,7),true,(288521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 194, 9, 24, 212, 5, 170],⟨areaIndex (2,5,7),true,(7501/31250)⟩⟩,
   .regular ⟨.polynomial 31,[8, 221, 215],⟨areaIndex (0,1,4),true,(85869/250000)⟩⟩, .regular ⟨.polynomial 3,[15, 212, 219, 214, 124],⟨areaIndex (1,2,3),true,(132239/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 21, 218, 215, 193],⟨areaIndex (2,3,7),true,(533/5000)⟩⟩, .regular ⟨.polynomial 6,[1, 206, 220, 214, 157],⟨areaIndex (1,3,9),true,(88419/500000)⟩⟩,
   .regular ⟨.polynomial 7,[220, 207, 0, 23, 195],⟨areaIndex (3,7,9),true,(115063/1000000)⟩⟩, .regular ⟨.polynomial 32,[218, 202, 5, 209, 9],⟨areaIndex (2,5,8),true,(89569/500000)⟩⟩,
   .regular ⟨.polynomial 10,[210, 30, 209, 203, 10],⟨areaIndex (5,8,9),true,(31451/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 207, 216, 26, 16],⟨areaIndex (3,4,7),true,(106919/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(106919/1000000)⟩, ⟨areaIndex (5,8,9),true,(31451/200000)⟩, ⟨areaIndex (2,5,8),true,(89569/500000)⟩,
   ⟨areaIndex (3,7,9),true,(115063/1000000)⟩, ⟨areaIndex (1,3,9),true,(88419/500000)⟩, ⟨areaIndex (2,3,7),true,(533/5000)⟩,
   ⟨areaIndex (1,2,3),true,(132239/1000000)⟩, ⟨areaIndex (0,1,4),true,(85869/250000)⟩, ⟨areaIndex (2,5,7),true,(7501/31250)⟩,
   ⟨areaIndex (1,5,7),true,(288521/1000000)⟩, ⟨areaIndex (3,8,9),false,(536889/1000000)⟩, ⟨areaIndex (5,7,9),false,(392777/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[27, 203, 3, 205, 11],⟨areaIndex (3,7,8),true,(747/8000)⟩⟩, .regular ⟨.polynomial 14,[206, 5, 204, 226, 2, 225, 21],⟨areaIndex (5,7,9),true,(41151/250000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 210, 227, 219, 24, 2, 164],⟨areaIndex (1,4,7),true,(131919/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 210, 224, 226, 25, 217, 202],⟨areaIndex (2,4,8),true,(94139/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[228, 1, 4],⟨areaIndex (1,3,4),true,(165919/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 222, 5],⟨areaIndex (2,3,4),true,(306519/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[218, 5, 211],⟨areaIndex (3,5,7),true,(447/1600)⟩⟩, .regular ⟨.polynomial 22,[172, 10, 5],⟨areaIndex (3,5,7),false,(50747/100000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 11, 211],⟨areaIndex (3,8,9),true,(150719/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,1,4),false,(334081/500000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (1,3,4),false,(164131/250000)⟩⟩, .regular ⟨.polynomial 27,[17],⟨areaIndex (1,2,5),true,(132239/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(132239/1000000)⟩, ⟨areaIndex (1,3,4),false,(164131/250000)⟩, ⟨areaIndex (0,1,4),false,(334081/500000)⟩,
   ⟨areaIndex (3,8,9),true,(150719/500000)⟩, ⟨areaIndex (3,5,7),false,(50747/100000)⟩, ⟨areaIndex (3,5,7),true,(447/1600)⟩,
   ⟨areaIndex (2,3,4),true,(306519/1000000)⟩, ⟨areaIndex (1,3,4),true,(165919/500000)⟩, ⟨areaIndex (2,4,8),true,(94139/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(131919/1000000)⟩, ⟨areaIndex (5,7,9),true,(41151/250000)⟩, ⟨areaIndex (3,7,8),true,(747/8000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(693481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 236, 242, 29, 180, 2],⟨areaIndex (1,3,8),false,(12109/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[213, 7, 23, 238, 20, 235],⟨areaIndex (2,3,7),true,(10661/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[214, 8, 24, 239, 19, 226],⟨areaIndex (3,7,9),true,(115077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[178, 9, 24, 1, 178],⟨areaIndex (2,5,7),false,(104203/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 224, 19, 13, 254, 24, 251],⟨areaIndex (0,1,8),true,(78851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 223, 17, 230, 243, 27],⟨areaIndex (1,5,8),true,(47023/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 224, 18, 231, 240, 27],⟨areaIndex (2,5,8),true,(35841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 225, 19, 232, 231, 18],⟨areaIndex (5,8,9),true,(157349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[186, 19, 5, 14, 186],⟨areaIndex (3,5,7),false,(7929/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[187, 20, 6, 15, 187],⟨areaIndex (5,7,9),false,(78537/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[188, 2, 14, 235, 188],⟨areaIndex (3,8,9),false,(134197/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(134197/250000)⟩, ⟨areaIndex (5,7,9),false,(78537/200000)⟩, ⟨areaIndex (3,5,7),false,(7929/15625)⟩,
   ⟨areaIndex (5,8,9),true,(157349/1000000)⟩, ⟨areaIndex (2,5,8),true,(35841/200000)⟩, ⟨areaIndex (1,5,8),true,(47023/250000)⟩,
   ⟨areaIndex (0,1,8),true,(78851/500000)⟩, ⟨areaIndex (2,5,7),false,(104203/200000)⟩, ⟨areaIndex (3,7,9),true,(115077/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10661/100000)⟩, ⟨areaIndex (1,3,8),false,(12109/20000)⟩, ⟨areaIndex (2,4,5),false,(693481/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 227, 8, 23, 249, 5, 246],⟨areaIndex (1,5,7),true,(288637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 228, 9, 24, 246, 5, 204],⟨areaIndex (2,5,7),true,(120039/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 255, 249],⟨areaIndex (0,1,4),true,(171851/500000)⟩⟩, .regular ⟨.polynomial 3,[15, 246, 253, 248, 158],⟨areaIndex (1,2,3),true,(132241/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 21, 252, 249, 227],⟨areaIndex (2,3,7),true,(106611/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 240, 254, 248, 191],⟨areaIndex (1,3,9),true,(4421/25000)⟩⟩,
   .regular ⟨.polynomial 32,[251, 235, 4, 242, 8],⟨areaIndex (2,5,8),true,(179219/1000000)⟩⟩, .regular ⟨.polynomial 10,[243, 29, 242, 236, 9],⟨areaIndex (5,8,9),true,(157353/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 240, 249, 25, 15],⟨areaIndex (3,4,7),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 37,[26, 236, 17, 238, 10],⟨areaIndex (3,7,8),true,(46709/500000)⟩⟩,
   .regular ⟨.polynomial 14,[239, 4, 237, 259, 2, 258, 20],⟨areaIndex (5,7,9),true,(41167/250000)⟩⟩, .regular ⟨.polynomial 17,[7, 243, 260, 252, 23, 2, 197],⟨areaIndex (1,4,7),true,(65963/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(65963/500000)⟩, ⟨areaIndex (5,7,9),true,(41167/250000)⟩, ⟨areaIndex (3,7,8),true,(46709/500000)⟩,
   ⟨areaIndex (3,4,7),true,(106957/1000000)⟩, ⟨areaIndex (5,8,9),true,(157353/1000000)⟩, ⟨areaIndex (2,5,8),true,(179219/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(4421/25000)⟩, ⟨areaIndex (2,3,7),true,(106611/1000000)⟩, ⟨areaIndex (1,2,3),true,(132241/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(171851/500000)⟩, ⟨areaIndex (2,5,7),true,(120039/500000)⟩, ⟨areaIndex (1,5,7),true,(288637/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[8, 243, 257, 259, 24, 250, 235],⟨areaIndex (2,4,8),true,(4707/50000)⟩⟩, .regular ⟨.polynomial 19,[261, 1, 4],⟨areaIndex (1,3,4),true,(331883/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 255, 5],⟨areaIndex (2,3,4),true,(38321/125000)⟩⟩, .regular ⟨.polynomial 38,[251, 5, 244],⟨areaIndex (3,5,7),true,(139709/500000)⟩⟩,
   .regular ⟨.polynomial 22,[205, 24, 5],⟨areaIndex (3,5,7),false,(7928/15625)⟩⟩, .regular ⟨.polynomial 23,[7, 25, 244],⟨areaIndex (3,8,9),true,(60299/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,1,4),false,(668117/1000000)⟩⟩, .regular ⟨.polynomial 25,[16],⟨areaIndex (1,3,4),false,(328149/500000)⟩⟩,
   .regular ⟨.polynomial 27,[16],⟨areaIndex (1,2,5),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(86679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 269, 275, 28, 213, 2],⟨areaIndex (1,3,8),false,(605367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[246, 7, 22, 271, 19, 268],⟨areaIndex (2,3,7),true,(106617/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(106617/1000000)⟩, ⟨areaIndex (1,3,8),false,(605367/1000000)⟩, ⟨areaIndex (2,4,5),false,(86679/125000)⟩,
   ⟨areaIndex (1,2,5),true,(132241/1000000)⟩, ⟨areaIndex (1,3,4),false,(328149/500000)⟩, ⟨areaIndex (0,1,4),false,(668117/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(60299/200000)⟩, ⟨areaIndex (3,5,7),false,(7928/15625)⟩, ⟨areaIndex (3,5,7),true,(139709/500000)⟩,
   ⟨areaIndex (2,3,4),true,(38321/125000)⟩, ⟨areaIndex (1,3,4),true,(331883/1000000)⟩, ⟨areaIndex (2,4,8),true,(4707/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[247, 8, 23, 272, 18, 259],⟨areaIndex (3,7,9),true,(23017/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[211, 9, 23, 1, 211],⟨areaIndex (2,5,7),false,(104193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 257, 19, 13, 287, 23, 284],⟨areaIndex (0,1,8),true,(78897/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 256, 17, 263, 276, 26],⟨areaIndex (1,5,8),true,(94071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 257, 18, 264, 273, 26],⟨areaIndex (2,5,8),true,(179241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 258, 19, 265, 264, 18],⟨areaIndex (5,8,9),true,(31477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[219, 19, 5, 14, 219],⟨areaIndex (3,5,7),false,(63423/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[220, 20, 6, 15, 220],⟨areaIndex (5,7,9),false,(196317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[221, 2, 14, 268, 221],⟨areaIndex (3,8,9),false,(33547/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 260, 8, 23, 282, 5, 279],⟨areaIndex (1,5,7),true,(288679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 261, 9, 24, 279, 5, 237],⟨areaIndex (2,5,7),true,(120047/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 288, 282],⟨areaIndex (0,1,4),true,(171897/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(171897/500000)⟩, ⟨areaIndex (2,5,7),true,(120047/500000)⟩, ⟨areaIndex (1,5,7),true,(288679/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(33547/62500)⟩, ⟨areaIndex (5,7,9),false,(196317/500000)⟩, ⟨areaIndex (3,5,7),false,(63423/125000)⟩,
   ⟨areaIndex (5,8,9),true,(31477/200000)⟩, ⟨areaIndex (2,5,8),true,(179241/1000000)⟩, ⟨areaIndex (1,5,8),true,(94071/500000)⟩,
   ⟨areaIndex (0,1,8),true,(78897/500000)⟩, ⟨areaIndex (2,5,7),false,(104193/200000)⟩, ⟨areaIndex (3,7,9),true,(23017/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[281, 265, 1, 272, 5],⟨areaIndex (2,5,8),true,(179247/1000000)⟩⟩, .regular ⟨.polynomial 10,[273, 26, 272, 266, 6],⟨areaIndex (5,8,9),true,(157387/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 270, 279, 22, 12],⟨areaIndex (3,4,7),true,(53489/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 266, 14, 268, 7],⟨areaIndex (3,7,8),true,(46721/500000)⟩⟩,
   .regular ⟨.polynomial 14,[269, 34, 267, 289, 2, 288, 17],⟨areaIndex (5,7,9),true,(20587/125000)⟩⟩, .regular ⟨.polynomial 17,[37, 273, 290, 282, 20, 2, 227],⟨areaIndex (1,4,7),true,(13193/100000)⟩⟩,
   .regular ⟨.polynomial 19,[290, 0, 3],⟨areaIndex (1,3,4),true,(82977/250000)⟩⟩, .regular ⟨.polynomial 21,[19, 284, 4],⟨areaIndex (2,3,4),true,(61319/200000)⟩⟩,
   .regular ⟨.polynomial 38,[280, 4, 273],⟨areaIndex (3,5,7),true,(139721/500000)⟩⟩, .regular ⟨.polynomial 22,[234, 20, 4],⟨areaIndex (3,5,7),false,(126839/250000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 21, 273],⟨areaIndex (3,8,9),true,(301527/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,1,4),false,(167023/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(167023/250000)⟩, ⟨areaIndex (3,8,9),true,(301527/1000000)⟩, ⟨areaIndex (3,5,7),false,(126839/250000)⟩,
   ⟨areaIndex (3,5,7),true,(139721/500000)⟩, ⟨areaIndex (2,3,4),true,(61319/200000)⟩, ⟨areaIndex (1,3,4),true,(82977/250000)⟩,
   ⟨areaIndex (1,4,7),true,(13193/100000)⟩, ⟨areaIndex (5,7,9),true,(20587/125000)⟩, ⟨areaIndex (3,7,8),true,(46721/500000)⟩,
   ⟨areaIndex (3,4,7),true,(53489/500000)⟩, ⟨areaIndex (5,8,9),true,(157387/1000000)⟩, ⟨areaIndex (2,5,8),true,(179247/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[12],⟨areaIndex (1,3,4),false,(328103/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(138681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[2, 297, 303, 23, 241, 1],⟨areaIndex (1,3,8),false,(151333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[274, 6, 17, 299, 47, 296],⟨areaIndex (2,3,7),true,(5331/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[275, 7, 18, 300, 46, 287],⟨areaIndex (3,7,9),true,(115089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[239, 8, 18, 1, 239],⟨areaIndex (2,5,7),false,(260469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 285, 17, 41, 315, 18, 312],⟨areaIndex (0,1,8),true,(15783/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 284, 15, 291, 304, 21],⟨areaIndex (1,5,8),true,(188163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[10, 285, 16, 292, 291, 15],⟨areaIndex (5,8,9),true,(157401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[246, 16, 4, 12, 246],⟨areaIndex (3,5,7),false,(63419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[247, 17, 5, 13, 247],⟨areaIndex (5,7,9),false,(196303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[248, 2, 12, 295, 248],⟨areaIndex (3,8,9),false,(16773/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(16773/31250)⟩, ⟨areaIndex (5,7,9),false,(196303/500000)⟩, ⟨areaIndex (3,5,7),false,(63419/125000)⟩,
   ⟨areaIndex (5,8,9),true,(157401/1000000)⟩, ⟨areaIndex (1,5,8),true,(188163/1000000)⟩, ⟨areaIndex (0,1,8),true,(15783/100000)⟩,
   ⟨areaIndex (2,5,7),false,(260469/500000)⟩, ⟨areaIndex (3,7,9),true,(115089/1000000)⟩, ⟨areaIndex (2,3,7),true,(5331/50000)⟩,
   ⟨areaIndex (1,3,8),false,(151333/250000)⟩, ⟨areaIndex (2,4,5),false,(138681/200000)⟩, ⟨areaIndex (1,3,4),false,(328103/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 287, 7, 20, 309, 4, 306],⟨areaIndex (1,5,7),true,(288697/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 314, 308],⟨areaIndex (0,1,4),true,(34383/100000)⟩⟩,
   .regular ⟨.polynomial 10,[298, 21, 297, 291, 4],⟨areaIndex (5,8,9),true,(157403/1000000)⟩⟩, .regular ⟨.polynomial 11,[11, 295, 304, 18, 9],⟨areaIndex (3,4,7),true,(106989/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 291, 11, 293, 5],⟨areaIndex (3,7,8),true,(18691/200000)⟩⟩, .regular ⟨.polynomial 14,[294, 59, 292, 314, 2, 313, 14],⟨areaIndex (5,7,9),true,(41177/250000)⟩⟩,
   .regular ⟨.polynomial 17,[62, 298, 315, 307, 45, 2, 252],⟨areaIndex (1,4,7),true,(131931/1000000)⟩⟩, .regular ⟨.polynomial 19,[315, 0, 3],⟨areaIndex (1,3,4),true,(4149/12500)⟩⟩,
   .regular ⟨.polynomial 38,[304, 3, 297],⟨areaIndex (3,5,7),true,(55891/200000)⟩⟩, .regular ⟨.polynomial 22,[258, 16, 3],⟨areaIndex (3,5,7),false,(25367/50000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 17, 297],⟨areaIndex (3,8,9),true,(37693/125000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (0,1,4),false,(8351/12500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(8351/12500)⟩, ⟨areaIndex (3,8,9),true,(37693/125000)⟩, ⟨areaIndex (3,5,7),false,(25367/50000)⟩,
   ⟨areaIndex (3,5,7),true,(55891/200000)⟩, ⟨areaIndex (1,3,4),true,(4149/12500)⟩, ⟨areaIndex (1,4,7),true,(131931/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(41177/250000)⟩, ⟨areaIndex (3,7,8),true,(18691/200000)⟩, ⟨areaIndex (3,4,7),true,(106989/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(157403/1000000)⟩, ⟨areaIndex (0,1,4),true,(34383/100000)⟩, ⟨areaIndex (1,5,7),true,(288697/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (1,3,4),false,(65617/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[1, 320, 326, 18, 264, 0],⟨areaIndex (1,3,8),false,(302659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[297, 5, 13, 322, 68, 309],⟨areaIndex (3,7,9),true,(28773/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 304, 10, 311, 324, 14],⟨areaIndex (1,5,8),true,(47043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 305, 11, 312, 311, 10],⟨areaIndex (5,8,9),true,(4919/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[266, 11, 2, 8, 266],⟨areaIndex (3,5,7),false,(507337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[267, 12, 3, 9, 267],⟨areaIndex (5,7,9),false,(39259/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[268, 2, 8, 315, 268],⟨areaIndex (3,8,9),false,(536729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 307, 5, 15, 329, 4, 326],⟨areaIndex (1,5,7),true,(57741/200000)⟩⟩, .regular ⟨.polynomial 10,[317, 15, 316, 310, 3],⟨areaIndex (5,8,9),true,(157409/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 309, 7, 311, 3],⟨areaIndex (3,7,8),true,(93463/1000000)⟩⟩, .regular ⟨.polynomial 14,[312, 77, 310, 332, 1, 331, 9],⟨areaIndex (5,7,9),true,(164713/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(164713/1000000)⟩, ⟨areaIndex (3,7,8),true,(93463/1000000)⟩, ⟨areaIndex (5,8,9),true,(157409/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(57741/200000)⟩, ⟨areaIndex (3,8,9),false,(536729/1000000)⟩, ⟨areaIndex (5,7,9),false,(39259/100000)⟩,
   ⟨areaIndex (3,5,7),false,(507337/1000000)⟩, ⟨areaIndex (5,8,9),true,(4919/31250)⟩, ⟨areaIndex (1,5,8),true,(47043/250000)⟩,
   ⟨areaIndex (3,7,9),true,(28773/250000)⟩, ⟨areaIndex (1,3,8),false,(302659/500000)⟩, ⟨areaIndex (1,3,4),false,(65617/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[273, 9, 0],⟨areaIndex (3,5,7),false,(126833/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[0, 314, 2, 321, 334, 4],⟨areaIndex (1,5,8),true,(188177/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(188177/1000000)⟩, ⟨areaIndex (3,5,7),false,(126833/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(188177/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(164713/1000000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpppStage1
