module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(287923/1000000)), ((21139/200000),(279287/500000)), ((214349/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((28237/200000),(5029/8000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184787/500000),(907/1000)), ((161147/500000),(165087/200000)), ((157961/1000000),(645551/1000000)), ((111471/250000),(42051/50000)), ((71/100),(1)), ((119863/1000000),(287831/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(204521787019/250000000000)⟩, ⟨areaIndex (2,4,5),false,(84463590803/125000000000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(4426208973/8000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(83833183913/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩, ⟨areaIndex (0,1,5),false,(245810822319/500000000000)⟩, ⟨areaIndex (0,1,4),false,(578743294073/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(316861658099/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(377889743/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(61700333799/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (204521787019/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (4426208973/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83833183913/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (245810822319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (578743294073/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (316861658099/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (377889743/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61700333799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 3 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 1 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,5,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (2,3,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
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
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation20 : Relation := .fan (0,1,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,5,7) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 0 3 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 3 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 0 1 2 3

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 0 1 3 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 0 3 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (1,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,0,3,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,4,5)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,4,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,5) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 8 0 1 3 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 7 0 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 0 1 3 4

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 7 0 1 3 4

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,2,4,7)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨1,0,2,3,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 9 0 2 3 4

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 3 4 0 1 5 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨1,2,3,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def terms68 : SignedPoly := [((1),[(1,2,8),(1,7,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,7)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .six 0 8 1 2 3 4

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,2,4,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,4,5,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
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
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 42, 21],⟨areaIndex (0,4,7),false,(163083/250000)⟩⟩, .regular ⟨.polynomial 1,[9, 40, 21],⟨areaIndex (0,3,8),false,(163083/250000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 43, 41],⟨areaIndex (3,4,8),false,(116583/250000)⟩⟩, .regular ⟨.polynomial 2,[53, 47, 52, 49, 12],⟨areaIndex (0,1,3),true,(39177/250000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 43, 45, 44, 12],⟨areaIndex (0,5,8),true,(107939/1000000)⟩⟩, .regular ⟨.polynomial 4,[55, 39, 53, 42, 17],⟨areaIndex (1,2,5),true,(115493/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 24, 48, 34, 13],⟨areaIndex (2,3,7),true,(9941/100000)⟩⟩, .regular ⟨.polynomial 6,[50, 23, 49, 24, 5],⟨areaIndex (3,5,7),true,(112199/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 39, 47, 43, 19],⟨areaIndex (3,4,8),true,(34449/200000)⟩⟩, .regular ⟨.polynomial 8,[50, 40, 48, 42, 6],⟨areaIndex (0,1,8),true,(111281/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 49, 23, 54, 26, 50, 9],⟨areaIndex (3,5,8),true,(64097/500000)⟩⟩, .regular ⟨.polynomial 10,[48, 25, 39, 42, 5, 2, 14],⟨areaIndex (2,4,8),true,(11751/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11751/125000)⟩, ⟨areaIndex (3,5,8),true,(64097/500000)⟩, ⟨areaIndex (0,1,8),true,(111281/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(34449/200000)⟩, ⟨areaIndex (3,5,7),true,(112199/1000000)⟩, ⟨areaIndex (2,3,7),true,(9941/100000)⟩,
   ⟨areaIndex (1,2,5),true,(115493/1000000)⟩, ⟨areaIndex (0,5,8),true,(107939/1000000)⟩, ⟨areaIndex (0,1,3),true,(39177/250000)⟩,
   ⟨areaIndex (3,4,8),false,(116583/250000)⟩, ⟨areaIndex (0,3,8),false,(163083/250000)⟩, ⟨areaIndex (0,4,7),false,(163083/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[2, 51, 43],⟨areaIndex (0,1,4),true,(297281/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 51, 26],⟨areaIndex (0,5,7),true,(293939/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 37, 30],⟨areaIndex (2,3,8),true,(28541/100000)⟩⟩, .regular ⟨.polynomial 14,[3, 39, 29],⟨areaIndex (2,4,5),true,(35001/125000)⟩⟩,
   .regular ⟨.polynomial 15,[60],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,3,4),false,(702719/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(89999/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[32, 52, 60, 11, 17, 29],⟨areaIndex (0,3,8),false,(271861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[33, 53, 61, 12, 32, 28],⟨areaIndex (0,5,8),false,(227231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[34, 54, 62, 13, 6, 5],⟨areaIndex (1,3,8),false,(16439/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(16439/31250)⟩, ⟨areaIndex (0,5,8),false,(227231/500000)⟩, ⟨areaIndex (0,3,8),false,(271861/500000)⟩,
   ⟨areaIndex (2,3,4),false,(89999/125000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,3,4),false,(702719/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (2,4,5),true,(35001/125000)⟩,
   ⟨areaIndex (2,3,8),true,(28541/100000)⟩, ⟨areaIndex (0,5,7),true,(293939/1000000)⟩, ⟨areaIndex (0,1,4),true,(297281/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[31, 16, 10, 66, 74, 61, 18],⟨areaIndex (1,2,7),true,(5961/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[32, 17, 11, 67, 21, 59],⟨areaIndex (1,3,7),true,(23327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[33, 18, 12, 68, 72, 54],⟨areaIndex (2,3,7),true,(104793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[34, 16, 22, 68, 77, 64, 21],⟨areaIndex (1,2,8),true,(10013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[6, 44, 66, 70, 35, 5],⟨areaIndex (0,5,7),false,(656787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[7, 45, 67, 71, 73, 20],⟨areaIndex (3,4,7),true,(29633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[1, 43, 68, 25, 74, 52, 0],⟨areaIndex (3,4,8),true,(93583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[7, 47, 60, 5, 65, 20],⟨areaIndex (3,5,7),true,(14543/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[34, 46, 62, 63, 7, 58, 57],⟨areaIndex (2,7,8),true,(30217/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[12, 3, 59, 6, 5, 66, 64],⟨areaIndex (1,7,8),true,(29623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 23, 58, 19, 15],⟨areaIndex (2,3,8),false,(342903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[36, 49, 59, 23, 85, 22, 83],⟨areaIndex (0,1,8),true,(24223/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(24223/200000)⟩, ⟨areaIndex (2,3,8),false,(342903/500000)⟩, ⟨areaIndex (1,7,8),true,(29623/250000)⟩,
   ⟨areaIndex (2,7,8),true,(30217/250000)⟩, ⟨areaIndex (3,5,7),true,(14543/100000)⟩, ⟨areaIndex (3,4,8),true,(93583/500000)⟩,
   ⟨areaIndex (3,4,7),true,(29633/200000)⟩, ⟨areaIndex (0,5,7),false,(656787/1000000)⟩, ⟨areaIndex (1,2,8),true,(10013/100000)⟩,
   ⟨areaIndex (2,3,7),true,(104793/1000000)⟩, ⟨areaIndex (1,3,7),true,(23327/250000)⟩, ⟨areaIndex (1,2,7),true,(5961/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 19 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [80, 47] ⟨areaIndex (1,3,4),true,(95691/250000)⟩, .regular ⟨.polynomial 20,[1, 76, 68],⟨areaIndex (0,1,4),true,(61423/200000)⟩⟩,
   .regular ⟨.polynomial 0,[46, 80, 8],⟨areaIndex (0,4,7),false,(597167/1000000)⟩⟩, .regular ⟨.polynomial 21,[63, 6, 52],⟨areaIndex (2,5,7),true,(76717/250000)⟩⟩,
   .regular ⟨.polynomial 2,[90, 84, 2, 86, 49],⟨areaIndex (0,1,3),true,(8243/50000)⟩⟩, .regular ⟨.polynomial 2,[91, 85, 3, 87, 24],⟨areaIndex (0,2,4),true,(229311/500000)⟩⟩,
   .regular ⟨.polynomial 2,[25, 51, 92, 86, 4],⟨areaIndex (0,2,3),false,(159503/250000)⟩⟩, .regular ⟨.polynomial 22,[93, 86, 91, 89, 26],⟨areaIndex (0,2,5),true,(285929/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[94, 7, 6, 81, 27],⟨areaIndex (1,2,4),true,(209669/1000000)⟩⟩, .regular ⟨.polynomial 4,[95, 79, 93, 82, 28],⟨areaIndex (1,2,5),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 73, 91, 74, 3],⟨areaIndex (2,5,9),true,(142839/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 74, 83, 75, 47],⟨areaIndex (1,2,3),true,(26521/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(26521/250000)⟩, ⟨areaIndex (2,5,9),true,(142839/1000000)⟩, ⟨areaIndex (1,2,5),true,(119593/500000)⟩,
   ⟨areaIndex (1,2,4),true,(209669/1000000)⟩, ⟨areaIndex (0,2,5),true,(285929/1000000)⟩, ⟨areaIndex (0,2,3),false,(159503/250000)⟩,
   ⟨areaIndex (0,2,4),true,(229311/500000)⟩, ⟨areaIndex (0,1,3),true,(8243/50000)⟩, ⟨areaIndex (2,5,7),true,(76717/250000)⟩,
   ⟨areaIndex (0,4,7),false,(597167/1000000)⟩, ⟨areaIndex (0,1,4),true,(61423/200000)⟩, ⟨areaIndex (1,3,4),true,(95691/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[92, 82, 31, 28, 55],⟨areaIndex (1,3,4),true,(11021/25000)⟩⟩, .regular ⟨.polynomial 27,[8, 17, 91, 83, 56],⟨areaIndex (1,3,7),true,(25143/250000)⟩⟩,
   .regular ⟨.polynomial 5,[96, 18, 92, 78, 57],⟨areaIndex (2,3,7),true,(1783/15625)⟩⟩, .regular ⟨.polynomial 28,[97, 66, 92, 78, 16],⟨areaIndex (0,3,9),true,(69119/500000)⟩⟩,
   .regular ⟨.polynomial 29,[86, 68, 2, 41, 28],⟨areaIndex (3,5,7),true,(92/625)⟩⟩, .regular ⟨.polynomial 30,[11, 84, 92, 8, 64],⟨areaIndex (2,4,8),true,(107389/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 43, 97, 78, 35],⟨areaIndex (0,5,8),true,(27893/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 44, 89, 79, 36],⟨areaIndex (1,5,8),true,(52483/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 95, 69, 100, 72, 96, 17],⟨areaIndex (3,5,8),true,(145487/1000000)⟩⟩, .regular ⟨.polynomial 33,[99, 3, 73, 15, 98, 83, 36],⟨areaIndex (0,7,8),true,(27287/250000)⟩⟩,
   .regular ⟨.polynomial 34,[99, 11, 73, 14, 6, 82, 39],⟨areaIndex (0,8,9),true,(73033/500000)⟩⟩, .regular ⟨.polynomial 35,[109, 28, 11, 98, 105, 90, 42],⟨areaIndex (2,4,8),true,(164133/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(164133/1000000)⟩, ⟨areaIndex (0,8,9),true,(73033/500000)⟩, ⟨areaIndex (0,7,8),true,(27287/250000)⟩,
   ⟨areaIndex (3,5,8),true,(145487/1000000)⟩, ⟨areaIndex (1,5,8),true,(52483/500000)⟩, ⟨areaIndex (0,5,8),true,(27893/250000)⟩,
   ⟨areaIndex (2,4,8),true,(107389/1000000)⟩, ⟨areaIndex (3,5,7),true,(92/625)⟩, ⟨areaIndex (0,3,9),true,(69119/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1783/15625)⟩, ⟨areaIndex (1,3,7),true,(25143/250000)⟩, ⟨areaIndex (1,3,4),true,(11021/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[92, 99, 8, 91, 107, 29, 43],⟨areaIndex (4,8,9),true,(63581/500000)⟩⟩, .regular ⟨.polynomial 37,[105, 74, 83, 3, 101, 77, 68],⟨areaIndex (4,7,8),true,(94691/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[69, 104, 9],⟨areaIndex (0,5,7),false,(639937/1000000)⟩⟩, .regular ⟨.polynomial 39,[105, 5, 79],⟨areaIndex (0,3,8),true,(73787/250000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 6, 77],⟨areaIndex (0,5,7),true,(7843/25000)⟩⟩, .regular ⟨.polynomial 40,[15, 31, 81],⟨areaIndex (1,3,8),true,(4876/15625)⟩⟩,
   .regular ⟨.polynomial 13,[15, 33, 82],⟨areaIndex (2,3,8),true,(16399/50000)⟩⟩, .regular ⟨.polynomial 14,[7, 91, 81],⟨areaIndex (2,4,5),true,(350133/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[27],⟨areaIndex (0,3,4),false,(41757/50000)⟩⟩, .regular ⟨.polynomial 16,[20],⟨areaIndex (0,1,4),false,(13979/25000)⟩⟩,
   .regular ⟨.polynomial 16,[32],⟨areaIndex (1,3,4),false,(138577/200000)⟩⟩, .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [86, 47] ⟨areaIndex (1,3,9),true,(33883/250000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(33883/250000)⟩, ⟨areaIndex (1,3,4),false,(138577/200000)⟩, ⟨areaIndex (0,1,4),false,(13979/25000)⟩,
   ⟨areaIndex (0,3,4),false,(41757/50000)⟩, ⟨areaIndex (2,4,5),true,(350133/1000000)⟩, ⟨areaIndex (2,3,8),true,(16399/50000)⟩,
   ⟨areaIndex (1,3,8),true,(4876/15625)⟩, ⟨areaIndex (0,5,7),true,(7843/25000)⟩, ⟨areaIndex (0,3,8),true,(73787/250000)⟩,
   ⟨areaIndex (0,5,7),false,(639937/1000000)⟩, ⟨areaIndex (4,7,8),true,(94691/1000000)⟩, ⟨areaIndex (4,8,9),true,(63581/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(649867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[3, 104, 112, 37, 32, 4],⟨areaIndex (0,3,8),false,(264959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 105, 113, 38, 57, 3],⟨areaIndex (1,3,8),false,(513297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[5, 106, 114, 39, 119, 26],⟨areaIndex (3,4,8),true,(188747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[7, 0, 115, 12, 35, 38],⟨areaIndex (0,1,8),true,(7931/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[8, 1, 116, 13, 8],⟨areaIndex (3,4,8),false,(27937/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,2, false⟩,[85, 25, 13, 120, 128, 30, 32],⟨areaIndex (1,2,7),true,(11311/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[86, 26, 14, 121, 38, 113],⟨areaIndex (1,3,7),true,(12613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[87, 27, 15, 122, 126, 108],⟨areaIndex (2,3,7),true,(7163/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[88, 24, 26, 17, 131, 33, 35],⟨areaIndex (1,2,8),true,(143681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[8, 98, 24, 124, 126, 6],⟨areaIndex (3,4,7),true,(154921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[88, 22, 24, 122, 40, 10, 110],⟨areaIndex (2,3,8),false,(569659/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(569659/1000000)⟩, ⟨areaIndex (3,4,7),true,(154921/1000000)⟩, ⟨areaIndex (1,2,8),true,(143681/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7163/62500)⟩, ⟨areaIndex (1,3,7),true,(12613/125000)⟩, ⟨areaIndex (1,2,7),true,(11311/100000)⟩,
   ⟨areaIndex (3,4,8),false,(27937/62500)⟩, ⟨areaIndex (0,1,8),true,(7931/62500)⟩, ⟨areaIndex (3,4,8),true,(188747/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(513297/1000000)⟩, ⟨areaIndex (0,3,8),false,(264959/500000)⟩, ⟨areaIndex (2,3,4),false,(649867/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[21, 97, 26, 29, 128, 106, 1],⟨areaIndex (3,4,8),true,(191137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[10, 101, 51, 5, 119, 28],⟨areaIndex (3,5,7),true,(154339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[88, 100, 30, 117, 7, 112, 46],⟨areaIndex (2,7,8),true,(25523/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 4, 113, 6, 5, 21, 118],⟨areaIndex (1,7,8),true,(136431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[69, 31, 112, 21, 44, 131],⟨areaIndex (0,5,8),true,(3657/31250)⟩⟩, .regular ⟨.polynomial 42,[105, 27],⟨areaIndex (0,3,4),true,(694541/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 129, 121],⟨areaIndex (0,1,4),true,(4889/15625)⟩⟩, .regular ⟨.polynomial 0,[22, 133, 8],⟨areaIndex (0,4,7),false,(587219/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 4, 108],⟨areaIndex (1,3,8),true,(66067/200000)⟩⟩, .regular ⟨.polynomial 21,[117, 6, 106],⟨areaIndex (2,5,7),true,(62723/200000)⟩⟩,
   .regular ⟨.polynomial 2,[144, 4, 3, 140, 103],⟨areaIndex (0,1,3),true,(33319/200000)⟩⟩, .regular ⟨.polynomial 2,[145, 5, 4, 141, 78],⟨areaIndex (0,2,4),true,(463449/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(463449/1000000)⟩, ⟨areaIndex (0,1,3),true,(33319/200000)⟩, ⟨areaIndex (2,5,7),true,(62723/200000)⟩,
   ⟨areaIndex (1,3,8),true,(66067/200000)⟩, ⟨areaIndex (0,4,7),false,(587219/1000000)⟩, ⟨areaIndex (0,1,4),true,(4889/15625)⟩,
   ⟨areaIndex (0,3,4),true,(694541/1000000)⟩, ⟨areaIndex (0,5,8),true,(3657/31250)⟩, ⟨areaIndex (1,7,8),true,(136431/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25523/200000)⟩, ⟨areaIndex (3,5,7),true,(154339/1000000)⟩, ⟨areaIndex (3,4,8),true,(191137/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 2,[79, 105, 146, 6, 5],⟨areaIndex (0,2,3),false,(626063/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 136, 6, 33, 28],⟨areaIndex (0,1,8),true,(32283/250000)⟩⟩,
   .regular ⟨.polynomial 23,[148, 49, 7, 50, 81],⟨areaIndex (1,2,4),true,(48491/200000)⟩⟩, .regular ⟨.polynomial 4,[149, 133, 147, 51, 82],⟨areaIndex (1,2,5),true,(121581/500000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 28, 147, 7, 83],⟨areaIndex (1,8,9),true,(15759/100000)⟩⟩, .regular ⟨.polynomial 25,[1, 128, 137, 129, 101],⟨areaIndex (1,2,3),true,(13317/125000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 136, 85, 82, 109],⟨areaIndex (1,3,4),true,(441267/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 17, 145, 137, 110],⟨areaIndex (1,3,7),true,(20509/200000)⟩⟩,
   .regular ⟨.polynomial 28,[150, 119, 40, 131, 20],⟨areaIndex (0,3,9),true,(169059/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 121, 147, 20, 31],⟨areaIndex (3,4,7),true,(31087/200000)⟩⟩,
   .regular ⟨.polynomial 29,[140, 122, 2, 49, 31],⟨areaIndex (3,5,7),true,(30961/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 50, 141, 131, 88],⟨areaIndex (1,5,8),true,(27541/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(27541/250000)⟩, ⟨areaIndex (3,5,7),true,(30961/200000)⟩, ⟨areaIndex (3,4,7),true,(31087/200000)⟩,
   ⟨areaIndex (0,3,9),true,(169059/1000000)⟩, ⟨areaIndex (1,3,7),true,(20509/200000)⟩, ⟨areaIndex (1,3,4),true,(441267/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(13317/125000)⟩, ⟨areaIndex (1,8,9),true,(15759/100000)⟩, ⟨areaIndex (1,2,5),true,(121581/500000)⟩,
   ⟨areaIndex (1,2,4),true,(48491/200000)⟩, ⟨areaIndex (0,1,8),true,(32283/250000)⟩, ⟨areaIndex (0,2,3),false,(626063/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[44, 139, 147, 15, 30],⟨areaIndex (0,1,8),true,(16267/125000)⟩⟩, .regular ⟨.polynomial 47,[0, 124, 45, 8, 34],⟨areaIndex (0,8,9),true,(161349/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 149, 123, 20, 126, 150, 18],⟨areaIndex (3,5,8),true,(74621/500000)⟩⟩, .regular ⟨.polynomial 33,[153, 51, 127, 15, 47, 137, 38],⟨areaIndex (0,7,8),true,(8253/62500)⟩⟩,
   .regular ⟨.polynomial 35,[162, 27, 10, 151, 158, 143, 95],⟨areaIndex (2,4,8),true,(165477/1000000)⟩⟩, .regular ⟨.polynomial 36,[41, 152, 8, 144, 160, 28, 96],⟨areaIndex (4,8,9),true,(75331/500000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 127, 136, 2, 154, 130, 121],⟨areaIndex (4,7,8),true,(6073/62500)⟩⟩, .regular ⟨.polynomial 11,[6, 154, 146],⟨areaIndex (0,1,4),true,(39517/125000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 123, 96],⟨areaIndex (0,4,5),false,(122899/250000)⟩⟩, .regular ⟨.polynomial 38,[124, 159, 10],⟨areaIndex (0,5,7),false,(158083/250000)⟩⟩,
   .regular ⟨.polynomial 39,[160, 6, 134],⟨areaIndex (0,3,8),true,(9939/31250)⟩⟩, .regular ⟨.polynomial 49,[158, 7, 4],⟨areaIndex (0,4,7),true,(40277/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(40277/125000)⟩, ⟨areaIndex (0,3,8),true,(9939/31250)⟩, ⟨areaIndex (0,5,7),false,(158083/250000)⟩,
   ⟨areaIndex (0,4,5),false,(122899/250000)⟩, ⟨areaIndex (0,1,4),true,(39517/125000)⟩, ⟨areaIndex (4,7,8),true,(6073/62500)⟩,
   ⟨areaIndex (4,8,9),true,(75331/500000)⟩, ⟨areaIndex (2,4,8),true,(165477/1000000)⟩, ⟨areaIndex (0,7,8),true,(8253/62500)⟩,
   ⟨areaIndex (3,5,8),true,(74621/500000)⟩, ⟨areaIndex (0,8,9),true,(161349/1000000)⟩, ⟨areaIndex (0,1,8),true,(16267/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[159, 10, 6],⟨areaIndex (0,4,9),true,(405011/1000000)⟩⟩, .regular ⟨.polynomial 12,[32, 9, 134],⟨areaIndex (0,5,7),true,(42759/125000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 34, 138],⟨areaIndex (1,3,8),true,(41497/125000)⟩⟩, .regular ⟨.polynomial 14,[10, 147, 137],⟨areaIndex (2,4,5),true,(351477/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[34],⟨areaIndex (0,1,3),false,(305459/1000000)⟩⟩, .regular ⟨.polynomial 15,[30],⟨areaIndex (0,3,4),false,(166681/200000)⟩⟩,
   .regular ⟨.polynomial 16,[23],⟨areaIndex (0,1,4),false,(558733/1000000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (1,3,4),false,(85483/125000)⟩⟩,
   .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [143, 53] ⟨areaIndex (1,3,9),true,(139009/1000000)⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,3,4),false,(648523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[3, 161, 169, 21, 35, 4],⟨areaIndex (0,3,8),false,(528239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 162, 170, 22, 6, 3],⟨areaIndex (1,3,8),false,(126763/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(126763/250000)⟩, ⟨areaIndex (0,3,8),false,(528239/1000000)⟩, ⟨areaIndex (2,3,4),false,(648523/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(139009/1000000)⟩, ⟨areaIndex (1,3,4),false,(85483/125000)⟩, ⟨areaIndex (0,1,4),false,(558733/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(166681/200000)⟩, ⟨areaIndex (0,1,3),false,(305459/1000000)⟩, ⟨areaIndex (2,4,5),true,(351477/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(41497/125000)⟩, ⟨areaIndex (0,5,7),true,(42759/125000)⟩, ⟨areaIndex (0,4,9),true,(405011/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[6, 26, 12, 174, 182, 30, 33],⟨areaIndex (1,2,7),true,(114911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[7, 48, 172, 14, 38, 17],⟨areaIndex (0,1,8),true,(27847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[8, 49, 173, 15, 29, 13],⟨areaIndex (0,8,9),true,(173427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[9, 50, 174, 16, 185, 33, 36],⟨areaIndex (1,2,8),true,(75773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[10, 51, 175, 17, 10],⟨areaIndex (3,4,8),false,(422357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[11, 52, 176, 18, 20, 117],⟨areaIndex (4,5,8),false,(283281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[145, 31, 16, 180, 43, 172],⟨areaIndex (1,3,7),true,(102633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[146, 32, 17, 181, 185, 167],⟨areaIndex (2,3,7),true,(116741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[9, 156, 28, 182, 50, 55],⟨areaIndex (3,4,7),true,(155929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[146, 27, 6, 180, 44, 11, 168],⟨areaIndex (2,3,8),false,(22653/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[24, 155, 30, 53, 52, 164, 1],⟨areaIndex (3,4,8),true,(193117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[11, 159, 55, 4, 177, 32],⟨areaIndex (3,5,7),true,(19687/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(19687/125000)⟩, ⟨areaIndex (3,4,8),true,(193117/1000000)⟩, ⟨areaIndex (2,3,8),false,(22653/40000)⟩,
   ⟨areaIndex (3,4,7),true,(155929/1000000)⟩, ⟨areaIndex (2,3,7),true,(116741/1000000)⟩, ⟨areaIndex (1,3,7),true,(102633/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(283281/1000000)⟩, ⟨areaIndex (3,4,8),false,(422357/1000000)⟩, ⟨areaIndex (1,2,8),true,(75773/500000)⟩,
   ⟨areaIndex (0,8,9),true,(173427/1000000)⟩, ⟨areaIndex (0,1,8),true,(27847/200000)⟩, ⟨areaIndex (1,2,7),true,(114911/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[146, 158, 36, 175, 11, 170, 50],⟨areaIndex (2,7,8),true,(128879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 4, 171, 5, 9, 22, 176],⟨areaIndex (1,7,8),true,(70673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[4, 162, 1, 6, 22, 168, 160],⟨areaIndex (4,5,7),true,(67723/500000)⟩⟩, .regular ⟨.polynomial 42,[163, 32],⟨areaIndex (0,3,4),true,(348509/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 187, 179],⟨areaIndex (0,1,4),true,(65047/200000)⟩⟩, .regular ⟨.polynomial 0,[23, 191, 8],⟨areaIndex (0,4,7),false,(146119/250000)⟩⟩,
   .regular ⟨.polynomial 51,[157, 192, 6],⟨areaIndex (0,5,7),false,(629641/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 5, 167],⟨areaIndex (1,3,8),true,(336979/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[176, 7, 165],⟨areaIndex (2,5,7),true,(314879/1000000)⟩⟩, .regular ⟨.polynomial 2,[203, 5, 4, 199, 162],⟨areaIndex (0,1,3),true,(170443/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[204, 6, 5, 200, 29],⟨areaIndex (0,2,4),true,(474993/1000000)⟩⟩, .regular ⟨.polynomial 2,[30, 164, 205, 7, 6],⟨areaIndex (0,2,3),false,(600187/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(600187/1000000)⟩, ⟨areaIndex (0,2,4),true,(474993/1000000)⟩, ⟨areaIndex (0,1,3),true,(170443/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(314879/1000000)⟩, ⟨areaIndex (1,3,8),true,(336979/1000000)⟩, ⟨areaIndex (0,5,7),false,(629641/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(146119/250000)⟩, ⟨areaIndex (0,1,4),true,(65047/200000)⟩, ⟨areaIndex (0,3,4),true,(348509/500000)⟩,
   ⟨areaIndex (4,5,7),true,(67723/500000)⟩, ⟨areaIndex (1,7,8),true,(70673/500000)⟩, ⟨areaIndex (2,7,8),true,(128879/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[206, 199, 204, 202, 31],⟨areaIndex (0,2,5),true,(71609/250000)⟩⟩, .regular ⟨.polynomial 44,[3, 196, 8, 38, 31],⟨areaIndex (0,1,8),true,(143137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[208, 55, 9, 56, 33],⟨areaIndex (1,2,4),true,(247781/1000000)⟩⟩, .regular ⟨.polynomial 4,[209, 193, 207, 57, 34],⟨areaIndex (1,2,5),true,(243731/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 31, 207, 8, 35],⟨areaIndex (1,8,9),true,(33547/200000)⟩⟩, .regular ⟨.polynomial 25,[1, 188, 197, 189, 161],⟨areaIndex (1,2,3),true,(106601/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 196, 37, 142, 169],⟨areaIndex (1,3,4),true,(27713/62500)⟩⟩, .regular ⟨.polynomial 27,[9, 19, 205, 197, 170],⟨areaIndex (1,3,7),true,(103831/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 179, 45, 35, 32],⟨areaIndex (0,3,9),true,(180977/1000000)⟩⟩, .regular ⟨.polynomial 5,[211, 21, 207, 193, 172],⟨areaIndex (2,3,7),true,(23499/200000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 182, 208, 23, 35],⟨areaIndex (3,4,7),true,(78357/500000)⟩⟩, .regular ⟨.polynomial 29,[201, 183, 3, 56, 35],⟨areaIndex (3,5,7),true,(157849/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(157849/1000000)⟩, ⟨areaIndex (3,4,7),true,(78357/500000)⟩, ⟨areaIndex (2,3,7),true,(23499/200000)⟩,
   ⟨areaIndex (0,3,9),true,(180977/1000000)⟩, ⟨areaIndex (1,3,7),true,(103831/1000000)⟩, ⟨areaIndex (1,3,4),true,(27713/62500)⟩,
   ⟨areaIndex (1,2,3),true,(106601/1000000)⟩, ⟨areaIndex (1,8,9),true,(33547/200000)⟩, ⟨areaIndex (1,2,5),true,(243731/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(247781/1000000)⟩, ⟨areaIndex (0,1,8),true,(143137/1000000)⟩, ⟨areaIndex (0,2,5),true,(71609/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[11, 57, 211, 192, 149],⟨areaIndex (0,5,8),true,(118291/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 58, 203, 193, 150],⟨areaIndex (1,5,8),true,(3477/31250)⟩⟩,
   .regular ⟨.polynomial 8,[51, 201, 209, 18, 33],⟨areaIndex (0,1,8),true,(18029/125000)⟩⟩, .regular ⟨.polynomial 47,[0, 186, 52, 10, 39],⟨areaIndex (0,8,9),true,(184573/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 211, 185, 24, 188, 212, 22],⟨areaIndex (3,5,8),true,(150821/1000000)⟩⟩, .regular ⟨.polynomial 33,[215, 60, 189, 18, 54, 199, 43],⟨areaIndex (0,7,8),true,(68727/500000)⟩⟩,
   .regular ⟨.polynomial 35,[224, 31, 12, 213, 220, 205, 49],⟨areaIndex (2,4,8),true,(166393/1000000)⟩⟩, .regular ⟨.polynomial 53,[209, 214, 218, 206, 50, 37, 38],⟨areaIndex (0,1,5),true,(100751/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[47, 215, 11, 207, 223, 33, 51],⟨areaIndex (4,8,9),true,(156219/1000000)⟩⟩, .regular ⟨.polynomial 54,[29, 190, 216, 9, 58, 30, 26],⟨areaIndex (3,4,8),true,(194683/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 191, 200, 4, 218, 194, 185],⟨areaIndex (4,7,8),true,(98001/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 218, 210],⟨areaIndex (0,1,4),true,(41279/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(41279/125000)⟩, ⟨areaIndex (4,7,8),true,(98001/1000000)⟩, ⟨areaIndex (3,4,8),true,(194683/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(156219/1000000)⟩, ⟨areaIndex (0,1,5),true,(100751/1000000)⟩, ⟨areaIndex (2,4,8),true,(166393/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(68727/500000)⟩, ⟨areaIndex (3,5,8),true,(150821/1000000)⟩, ⟨areaIndex (0,8,9),true,(184573/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(18029/125000)⟩, ⟨areaIndex (1,5,8),true,(3477/31250)⟩, ⟨areaIndex (0,5,8),true,(118291/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[32, 187, 160],⟨areaIndex (0,4,5),false,(489119/1000000)⟩⟩, .regular ⟨.polynomial 39,[223, 7, 197],⟨areaIndex (0,3,8),true,(161727/500000)⟩⟩,
   .regular ⟨.polynomial 49,[221, 8, 3],⟨areaIndex (0,4,7),true,(65691/200000)⟩⟩, .regular ⟨.polynomial 50,[222, 11, 6],⟨areaIndex (0,4,9),true,(6778/15625)⟩⟩,
   .regular ⟨.polynomial 12,[15, 10, 197],⟨areaIndex (0,5,7),true,(69749/200000)⟩⟩, .regular ⟨.polynomial 40,[21, 39, 201],⟨areaIndex (1,3,8),true,(338177/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 212, 19],⟨areaIndex (2,3,4),true,(367209/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 211, 201],⟨areaIndex (2,4,5),true,(352393/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[40],⟨areaIndex (0,1,3),false,(151491/500000)⟩⟩, .regular ⟨.polynomial 15,[35],⟨areaIndex (0,3,4),false,(829557/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[27],⟨areaIndex (0,1,4),false,(34787/62500)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (1,3,4),false,(83721/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(83721/125000)⟩, ⟨areaIndex (0,1,4),false,(34787/62500)⟩, ⟨areaIndex (0,3,4),false,(829557/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(151491/500000)⟩, ⟨areaIndex (2,4,5),true,(352393/1000000)⟩, ⟨areaIndex (2,3,4),true,(367209/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(338177/1000000)⟩, ⟨areaIndex (0,5,7),true,(69749/200000)⟩, ⟨areaIndex (0,4,9),true,(6778/15625)⟩,
   ⟨areaIndex (0,4,7),true,(65691/200000)⟩, ⟨areaIndex (0,3,8),true,(161727/500000)⟩, ⟨areaIndex (0,4,5),false,(489119/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [207, 60] ⟨areaIndex (1,3,9),true,(140713/1000000)⟩, .regular ⟨.polynomial 56,[17],⟨areaIndex (0,4,5),true,(100751/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(632791/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(647607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 227, 235, 25, 246, 205],⟨areaIndex (0,2,8),false,(34453/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[6, 228, 236, 26, 43, 7],⟨areaIndex (0,3,8),false,(26193/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 229, 237, 27, 9, 6],⟨areaIndex (1,3,8),false,(124143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[9, 32, 16, 241, 249, 37, 40],⟨areaIndex (1,2,7),true,(115737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[10, 22, 239, 18, 46, 20],⟨areaIndex (0,1,8),true,(147869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[11, 23, 240, 19, 36, 17],⟨areaIndex (0,8,9),true,(189429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[12, 24, 241, 20, 252, 40, 43],⟨areaIndex (1,2,8),true,(1239/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[13, 25, 242, 21, 13],⟨areaIndex (3,4,8),false,(413103/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(413103/1000000)⟩, ⟨areaIndex (1,2,8),true,(1239/8000)⟩, ⟨areaIndex (0,8,9),true,(189429/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(147869/1000000)⟩, ⟨areaIndex (1,2,7),true,(115737/1000000)⟩, ⟨areaIndex (1,3,8),false,(124143/250000)⟩,
   ⟨areaIndex (0,3,8),false,(26193/50000)⟩, ⟨areaIndex (0,2,8),false,(34453/62500)⟩, ⟨areaIndex (2,3,4),false,(647607/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(632791/1000000)⟩, ⟨areaIndex (0,4,5),true,(100751/1000000)⟩, ⟨areaIndex (1,3,9),true,(140713/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[14, 26, 243, 22, 23, 184],⟨areaIndex (4,5,8),false,(277877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[212, 37, 20, 247, 51, 239],⟨areaIndex (1,3,7),true,(1039/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[213, 38, 21, 248, 252, 234],⟨areaIndex (2,3,7),true,(58797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[9, 223, 33, 249, 27, 15, 238],⟨areaIndex (1,4,7),false,(356827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[10, 224, 34, 250, 60, 30],⟨areaIndex (3,4,7),true,(79151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[214, 32, 7, 248, 53, 13, 236],⟨areaIndex (2,3,8),false,(280467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[11, 226, 64, 4, 260, 54, 13],⟨areaIndex (0,2,7),false,(3681/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[12, 227, 65, 5, 245, 38],⟨areaIndex (3,5,7),true,(40383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[214, 226, 42, 243, 12, 238, 59],⟨areaIndex (2,7,8),true,(32297/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 4, 239, 6, 10, 27, 244],⟨areaIndex (1,7,8),true,(143333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[4, 230, 1, 7, 26, 236, 228],⟨areaIndex (4,5,7),true,(68003/500000)⟩⟩, .regular ⟨.polynomial 42,[231, 36],⟨areaIndex (0,3,4),true,(697851/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(697851/1000000)⟩, ⟨areaIndex (4,5,7),true,(68003/500000)⟩, ⟨areaIndex (1,7,8),true,(143333/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(32297/250000)⟩, ⟨areaIndex (3,5,7),true,(40383/250000)⟩, ⟨areaIndex (0,2,7),false,(3681/8000)⟩,
   ⟨areaIndex (2,3,8),false,(280467/500000)⟩, ⟨areaIndex (3,4,7),true,(79151/500000)⟩, ⟨areaIndex (1,4,7),false,(356827/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(58797/500000)⟩, ⟨areaIndex (1,3,7),true,(1039/10000)⟩, ⟨areaIndex (4,5,8),false,(277877/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[15, 255, 247],⟨areaIndex (0,1,4),true,(333869/1000000)⟩⟩, .regular ⟨.polynomial 0,[27, 259, 8],⟨areaIndex (0,4,7),false,(115651/200000)⟩⟩,
   .regular ⟨.polynomial 51,[225, 260, 6],⟨areaIndex (0,5,7),false,(125121/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 5, 235],⟨areaIndex (1,3,8),true,(340233/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[244, 7, 233],⟨areaIndex (2,5,7),true,(78797/250000)⟩⟩, .regular ⟨.polynomial 2,[271, 5, 4, 267, 230],⟨areaIndex (0,1,3),true,(173037/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[272, 6, 5, 268, 33],⟨areaIndex (0,2,4),true,(97233/200000)⟩⟩, .regular ⟨.polynomial 2,[34, 232, 273, 7, 6],⟨areaIndex (0,2,3),false,(289059/500000)⟩⟩,
   .regular ⟨.polynomial 22,[274, 267, 48, 270, 35],⟨areaIndex (0,2,5),true,(295091/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 264, 8, 43, 35],⟨areaIndex (0,1,8),true,(74789/500000)⟩⟩,
   .regular ⟨.polynomial 23,[276, 63, 9, 64, 37],⟨areaIndex (1,2,4),true,(253571/1000000)⟩⟩, .regular ⟨.polynomial 4,[277, 261, 51, 65, 38],⟨areaIndex (1,2,5),true,(24847/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(24847/100000)⟩, ⟨areaIndex (1,2,4),true,(253571/1000000)⟩, ⟨areaIndex (0,1,8),true,(74789/500000)⟩,
   ⟨areaIndex (0,2,5),true,(295091/1000000)⟩, ⟨areaIndex (0,2,3),false,(289059/500000)⟩, ⟨areaIndex (0,2,4),true,(97233/200000)⟩,
   ⟨areaIndex (0,1,3),true,(173037/1000000)⟩, ⟨areaIndex (2,5,7),true,(78797/250000)⟩, ⟨areaIndex (1,3,8),true,(340233/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(125121/200000)⟩, ⟨areaIndex (0,4,7),false,(115651/200000)⟩, ⟨areaIndex (0,1,4),true,(333869/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 57,[11, 35, 275, 65, 39],⟨areaIndex (1,4,9),true,(291161/1000000)⟩⟩, .regular ⟨.polynomial 45,[3, 36, 276, 9, 40],⟨areaIndex (1,8,9),true,(86951/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 257, 266, 258, 230],⟨areaIndex (1,2,3),true,(107139/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 265, 42, 211, 238],⟨areaIndex (1,3,4),true,(222463/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 20, 274, 266, 239],⟨areaIndex (1,3,7),true,(105089/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 248, 51, 40, 34],⟨areaIndex (0,3,9),true,(188877/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[280, 22, 276, 262, 241],⟨areaIndex (2,3,7),true,(118627/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 251, 277, 57, 37],⟨areaIndex (3,4,7),true,(3169/20000)⟩⟩,
   .regular ⟨.polynomial 29,[270, 252, 3, 63, 37],⟨areaIndex (3,5,7),true,(161893/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 64, 280, 261, 218],⟨areaIndex (0,5,8),true,(120229/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 65, 272, 262, 219],⟨areaIndex (1,5,8),true,(28119/250000)⟩⟩, .regular ⟨.polynomial 47,[13, 254, 57, 9, 40],⟨areaIndex (0,8,9),true,(39463/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(39463/200000)⟩, ⟨areaIndex (1,5,8),true,(28119/250000)⟩, ⟨areaIndex (0,5,8),true,(120229/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(161893/1000000)⟩, ⟨areaIndex (3,4,7),true,(3169/20000)⟩, ⟨areaIndex (2,3,7),true,(118627/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(188877/1000000)⟩, ⟨areaIndex (1,3,7),true,(105089/1000000)⟩, ⟨areaIndex (1,3,4),true,(222463/500000)⟩,
   ⟨areaIndex (1,2,3),true,(107139/1000000)⟩, ⟨areaIndex (1,8,9),true,(86951/500000)⟩, ⟨areaIndex (1,4,9),true,(291161/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 9,[3, 279, 253, 24, 256, 46, 22],⟨areaIndex (3,5,8),true,(6179/40000)⟩⟩, .regular ⟨.polynomial 33,[283, 66, 257, 18, 59, 267, 45],⟨areaIndex (0,7,8),true,(438/3125)⟩⟩,
   .regular ⟨.polynomial 58,[26, 14, 25, 270, 53, 47, 50],⟨areaIndex (0,2,5),true,(318581/1000000)⟩⟩, .regular ⟨.polynomial 59,[51, 32, 21, 269, 26, 8, 27],⟨areaIndex (1,2,7),false,(72359/200000)⟩⟩,
   .regular ⟨.polynomial 35,[294, 66, 13, 283, 290, 275, 55],⟨areaIndex (2,4,8),true,(168399/1000000)⟩⟩, .regular ⟨.polynomial 53,[279, 284, 288, 276, 56, 40, 41],⟨areaIndex (0,1,5),true,(10867/100000)⟩⟩,
   .regular ⟨.polynomial 36,[53, 285, 12, 277, 293, 68, 57],⟨areaIndex (4,8,9),true,(6437/40000)⟩⟩, .regular ⟨.polynomial 54,[31, 260, 286, 10, 65, 32, 28],⟨areaIndex (3,4,8),true,(49531/250000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 261, 270, 6, 54, 264, 255],⟨areaIndex (4,7,8),true,(49597/500000)⟩⟩, .regular ⟨.polynomial 11,[23, 288, 280],⟨areaIndex (0,1,4),true,(167789/500000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 257, 230],⟨areaIndex (0,4,5),false,(244143/500000)⟩⟩, .regular ⟨.polynomial 39,[293, 9, 267],⟨areaIndex (0,3,8),true,(4077/12500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(4077/12500)⟩, ⟨areaIndex (0,4,5),false,(244143/500000)⟩, ⟨areaIndex (0,1,4),true,(167789/500000)⟩,
   ⟨areaIndex (4,7,8),true,(49597/500000)⟩, ⟨areaIndex (3,4,8),true,(49531/250000)⟩, ⟨areaIndex (4,8,9),true,(6437/40000)⟩,
   ⟨areaIndex (0,1,5),true,(10867/100000)⟩, ⟨areaIndex (2,4,8),true,(168399/1000000)⟩, ⟨areaIndex (1,2,7),false,(72359/200000)⟩,
   ⟨areaIndex (0,2,5),true,(318581/1000000)⟩, ⟨areaIndex (0,7,8),true,(438/3125)⟩, ⟨areaIndex (3,5,8),true,(6179/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 49,[291, 10, 3],⟨areaIndex (0,4,7),true,(166177/500000)⟩⟩, .regular ⟨.polynomial 50,[292, 13, 6],⟨areaIndex (0,4,9),true,(11281/25000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 12, 267],⟨areaIndex (0,5,7),true,(353389/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 47, 281],⟨areaIndex (1,2,4),false,(312811/500000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 42, 272],⟨areaIndex (1,3,8),true,(170711/500000)⟩⟩, .regular ⟨.polynomial 55,[22, 283, 21],⟨areaIndex (2,3,4),true,(370077/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 45, 274],⟨areaIndex (2,3,8),true,(68163/200000)⟩⟩, .regular ⟨.polynomial 14,[14, 283, 273],⟨areaIndex (2,4,5),true,(354399/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[44],⟨areaIndex (0,1,3),false,(302149/1000000)⟩⟩, .regular ⟨.polynomial 15,[39],⟨areaIndex (0,3,4),false,(826963/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (0,1,4),false,(277537/500000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (1,3,4),false,(332211/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(332211/500000)⟩, ⟨areaIndex (0,1,4),false,(277537/500000)⟩, ⟨areaIndex (0,3,4),false,(826963/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(302149/1000000)⟩, ⟨areaIndex (2,4,5),true,(354399/1000000)⟩, ⟨areaIndex (2,3,8),true,(68163/200000)⟩,
   ⟨areaIndex (2,3,4),true,(370077/1000000)⟩, ⟨areaIndex (1,3,8),true,(170711/500000)⟩, ⟨areaIndex (1,2,4),false,(312811/500000)⟩,
   ⟨areaIndex (0,5,7),true,(353389/1000000)⟩, ⟨areaIndex (0,4,9),true,(11281/25000)⟩, ⟨areaIndex (0,4,7),true,(166177/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [279, 65] ⟨areaIndex (1,3,9),true,(143571/1000000)⟩, .regular ⟨.polynomial 56,[19],⟨areaIndex (0,4,5),true,(10867/100000)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,5),false,(629923/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(645601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 299, 307, 42, 318, 277],⟨areaIndex (0,2,8),false,(137607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[6, 300, 308, 43, 47, 7],⟨areaIndex (0,3,8),false,(104173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 301, 309, 44, 9, 6],⟨areaIndex (1,3,8),false,(98481/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[9, 35, 18, 313, 321, 40, 44],⟨areaIndex (1,2,7),true,(5837/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[10, 24, 311, 20, 50, 22],⟨areaIndex (0,1,8),true,(75907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[11, 25, 312, 21, 39, 19],⟨areaIndex (0,8,9),true,(199213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[12, 26, 313, 22, 324, 43, 47],⟨areaIndex (1,2,8),true,(987/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[13, 27, 314, 23, 13],⟨areaIndex (3,4,8),false,(407803/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(407803/1000000)⟩, ⟨areaIndex (1,2,8),true,(987/6250)⟩, ⟨areaIndex (0,8,9),true,(199213/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(75907/500000)⟩, ⟨areaIndex (1,2,7),true,(5837/50000)⟩, ⟨areaIndex (1,3,8),false,(98481/200000)⟩,
   ⟨areaIndex (0,3,8),false,(104173/200000)⟩, ⟨areaIndex (0,2,8),false,(137607/250000)⟩, ⟨areaIndex (2,3,4),false,(645601/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(629923/1000000)⟩, ⟨areaIndex (0,4,5),true,(10867/100000)⟩, ⟨areaIndex (1,3,9),true,(143571/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[14, 28, 315, 24, 25, 256],⟨areaIndex (4,5,8),false,(275203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[284, 40, 22, 319, 55, 311],⟨areaIndex (1,3,7),true,(2629/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[285, 41, 23, 320, 324, 306],⟨areaIndex (2,3,7),true,(14841/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[9, 295, 37, 321, 29, 15, 310],⟨areaIndex (1,4,7),false,(87659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[10, 296, 38, 322, 64, 32],⟨areaIndex (3,4,7),true,(6399/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[286, 34, 7, 320, 57, 13, 308],⟨areaIndex (2,3,8),false,(277609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[11, 298, 68, 4, 332, 58, 13],⟨areaIndex (0,2,7),false,(111363/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[12, 299, 69, 5, 317, 42],⟨areaIndex (3,5,7),true,(32813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[286, 298, 45, 315, 12, 310, 63],⟨areaIndex (2,7,8),true,(129383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 4, 311, 6, 10, 28, 316],⟨areaIndex (1,7,8),true,(18109/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[267, 45, 310, 27, 43, 329],⟨areaIndex (0,5,8),true,(62709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 303, 2, 8, 27, 309, 301],⟨areaIndex (4,5,7),true,(8549/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(8549/62500)⟩, ⟨areaIndex (0,5,8),true,(62709/500000)⟩, ⟨areaIndex (1,7,8),true,(18109/125000)⟩,
   ⟨areaIndex (2,7,8),true,(129383/1000000)⟩, ⟨areaIndex (3,5,7),true,(32813/200000)⟩, ⟨areaIndex (0,2,7),false,(111363/250000)⟩,
   ⟨areaIndex (2,3,8),false,(277609/500000)⟩, ⟨areaIndex (3,4,7),true,(6399/40000)⟩, ⟨areaIndex (1,4,7),false,(87659/250000)⟩,
   ⟨areaIndex (2,3,7),true,(14841/125000)⟩, ⟨areaIndex (1,3,7),true,(2629/25000)⟩, ⟨areaIndex (4,5,8),false,(275203/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[304, 39],⟨areaIndex (0,3,4),true,(174761/250000)⟩⟩, .regular ⟨.polynomial 20,[16, 328, 320],⟨areaIndex (0,1,4),true,(168907/500000)⟩⟩,
   .regular ⟨.polynomial 0,[28, 332, 9],⟨areaIndex (0,4,7),false,(143497/250000)⟩⟩, .regular ⟨.polynomial 51,[298, 333, 7],⟨areaIndex (0,5,7),false,(19471/31250)⟩⟩,
   .regular ⟨.polynomial 43,[14, 6, 308],⟨areaIndex (1,3,8),true,(42879/125000)⟩⟩, .regular ⟨.polynomial 61,[14, 319, 12],⟨areaIndex (2,3,4),true,(371703/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[318, 9, 307],⟨areaIndex (2,5,7),true,(315383/1000000)⟩⟩, .regular ⟨.polynomial 2,[345, 6, 5, 341, 304],⟨areaIndex (0,1,3),true,(174311/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[346, 7, 6, 342, 35],⟨areaIndex (0,2,4),true,(98219/200000)⟩⟩, .regular ⟨.polynomial 2,[36, 306, 347, 8, 7],⟨areaIndex (0,2,3),false,(568939/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 337, 8, 46, 36],⟨areaIndex (0,1,8),true,(152839/1000000)⟩⟩, .regular ⟨.polynomial 23,[349, 67, 9, 68, 38],⟨areaIndex (1,2,4),true,(256731/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(256731/1000000)⟩, ⟨areaIndex (0,1,8),true,(152839/1000000)⟩, ⟨areaIndex (0,2,3),false,(568939/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(98219/200000)⟩, ⟨areaIndex (0,1,3),true,(174311/1000000)⟩, ⟨areaIndex (2,5,7),true,(315383/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(371703/1000000)⟩, ⟨areaIndex (1,3,8),true,(42879/125000)⟩, ⟨areaIndex (0,5,7),false,(19471/31250)⟩,
   ⟨areaIndex (0,4,7),false,(143497/250000)⟩, ⟨areaIndex (0,1,4),true,(168907/500000)⟩, ⟨areaIndex (0,3,4),true,(174761/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[350, 334, 54, 69, 39],⟨areaIndex (1,2,5),true,(252143/1000000)⟩⟩, .regular ⟨.polynomial 62,[351, 8, 2, 70, 40],⟨areaIndex (1,2,8),true,(79889/500000)⟩⟩,
   .regular ⟨.polynomial 63,[352, 73, 12, 338, 46],⟨areaIndex (0,1,9),true,(46749/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 38, 0, 10, 42],⟨areaIndex (1,8,9),true,(44693/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 331, 340, 332, 304],⟨areaIndex (1,2,3),true,(107557/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 339, 44, 285, 312],⟨areaIndex (1,3,4),true,(111539/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 22, 348, 340, 313],⟨areaIndex (1,3,7),true,(3307/31250)⟩⟩, .regular ⟨.polynomial 52,[11, 322, 55, 42, 36],⟨areaIndex (0,3,9),true,(24233/125000)⟩⟩,
   .regular ⟨.polynomial 5,[354, 24, 350, 336, 315],⟨areaIndex (2,3,7),true,(119337/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 325, 351, 61, 39],⟨areaIndex (3,4,7),true,(40047/250000)⟩⟩,
   .regular ⟨.polynomial 29,[344, 326, 3, 69, 39],⟨areaIndex (3,5,7),true,(164273/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 70, 345, 335, 292],⟨areaIndex (1,5,8),true,(114103/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(114103/1000000)⟩, ⟨areaIndex (3,5,7),true,(164273/1000000)⟩, ⟨areaIndex (3,4,7),true,(40047/250000)⟩,
   ⟨areaIndex (2,3,7),true,(119337/1000000)⟩, ⟨areaIndex (0,3,9),true,(24233/125000)⟩, ⟨areaIndex (1,3,7),true,(3307/31250)⟩,
   ⟨areaIndex (1,3,4),true,(111539/250000)⟩, ⟨areaIndex (1,2,3),true,(107557/1000000)⟩, ⟨areaIndex (1,8,9),true,(44693/250000)⟩,
   ⟨areaIndex (0,1,9),true,(46749/500000)⟩, ⟨areaIndex (1,2,8),true,(79889/500000)⟩, ⟨areaIndex (1,2,5),true,(252143/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[13, 327, 60, 8, 41],⟨areaIndex (0,8,9),true,(102507/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 352, 326, 24, 329, 47, 22],⟨areaIndex (3,5,8),true,(31497/200000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 11, 25, 350, 17, 49, 16],⟨areaIndex (1,4,9),true,(299279/1000000)⟩⟩, .regular ⟨.polynomial 33,[357, 70, 331, 18, 63, 341, 47],⟨areaIndex (0,7,8),true,(28397/200000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 15, 26, 344, 55, 49, 52],⟨areaIndex (0,2,5),true,(331673/1000000)⟩⟩, .regular ⟨.polynomial 59,[53, 34, 21, 343, 27, 8, 28],⟨areaIndex (1,2,7),false,(34253/100000)⟩⟩,
   .regular ⟨.polynomial 35,[368, 70, 13, 357, 364, 349, 57],⟨areaIndex (2,4,8),true,(170051/1000000)⟩⟩, .regular ⟨.polynomial 53,[353, 358, 362, 350, 58, 42, 43],⟨areaIndex (0,1,5),true,(14079/125000)⟩⟩,
   .regular ⟨.polynomial 36,[55, 359, 12, 351, 17, 72, 59],⟨areaIndex (4,8,9),true,(165169/1000000)⟩⟩, .regular ⟨.polynomial 54,[32, 334, 360, 10, 69, 33, 29],⟨areaIndex (3,4,8),true,(200461/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[33, 335, 344, 6, 56, 338, 329],⟨areaIndex (4,7,8),true,(2007/20000)⟩⟩, .regular ⟨.polynomial 11,[24, 362, 354],⟨areaIndex (0,1,4),true,(338839/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(338839/1000000)⟩, ⟨areaIndex (4,7,8),true,(2007/20000)⟩, ⟨areaIndex (3,4,8),true,(200461/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(165169/1000000)⟩, ⟨areaIndex (0,1,5),true,(14079/125000)⟩, ⟨areaIndex (2,4,8),true,(170051/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(34253/100000)⟩, ⟨areaIndex (0,2,5),true,(331673/1000000)⟩, ⟨areaIndex (0,7,8),true,(28397/200000)⟩,
   ⟨areaIndex (1,4,9),true,(299279/1000000)⟩, ⟨areaIndex (3,5,8),true,(31497/200000)⟩, ⟨areaIndex (0,8,9),true,(102507/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 48,[35, 331, 304],⟨areaIndex (0,4,5),false,(487093/1000000)⟩⟩, .regular ⟨.polynomial 39,[367, 9, 341],⟨areaIndex (0,3,8),true,(65597/200000)⟩⟩,
   .regular ⟨.polynomial 49,[365, 10, 3],⟨areaIndex (0,4,7),true,(67067/200000)⟩⟩, .regular ⟨.polynomial 50,[366, 14, 6],⟨areaIndex (0,4,9),true,(463183/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[41, 12, 341],⟨areaIndex (0,5,7),true,(360403/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 49, 355],⟨areaIndex (1,2,4),false,(300083/500000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 44, 346],⟨areaIndex (1,3,8),true,(21481/62500)⟩⟩, .regular ⟨.polynomial 55,[22, 357, 21],⟨areaIndex (2,3,4),true,(14901/40000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 47, 348],⟨areaIndex (2,3,8),true,(8543/25000)⟩⟩, .regular ⟨.polynomial 14,[14, 357, 347],⟨areaIndex (2,4,5),true,(356051/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[45],⟨areaIndex (0,1,3),false,(75239/250000)⟩⟩, .regular ⟨.polynomial 15,[39],⟨areaIndex (0,3,4),false,(825689/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(825689/1000000)⟩, ⟨areaIndex (0,1,3),false,(75239/250000)⟩, ⟨areaIndex (2,4,5),true,(356051/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(8543/25000)⟩, ⟨areaIndex (2,3,4),true,(14901/40000)⟩, ⟨areaIndex (1,3,8),true,(21481/62500)⟩,
   ⟨areaIndex (1,2,4),false,(300083/500000)⟩, ⟨areaIndex (0,5,7),true,(360403/1000000)⟩, ⟨areaIndex (0,4,9),true,(463183/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(67067/200000)⟩, ⟨areaIndex (0,3,8),true,(65597/200000)⟩, ⟨areaIndex (0,4,5),false,(487093/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[30],⟨areaIndex (0,1,4),false,(138461/250000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (1,3,4),false,(661161/1000000)⟩⟩,
   .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [353, 67] ⟨areaIndex (1,3,9),true,(144707/1000000)⟩, .regular ⟨.polynomial 56,[19],⟨areaIndex (0,4,5),true,(14079/125000)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,5),false,(25099/40000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(643949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 373, 381, 43, 5],⟨areaIndex (0,1,8),false,(91961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[6, 374, 382, 44, 393, 352],⟨areaIndex (0,2,8),false,(1718/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[7, 375, 383, 45, 48, 8],⟨areaIndex (0,3,8),false,(4153/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 376, 384, 46, 10, 7],⟨areaIndex (1,3,8),false,(61207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[10, 36, 19, 388, 396, 41, 46],⟨areaIndex (1,2,7),true,(117353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[11, 25, 386, 21, 51, 23],⟨areaIndex (0,1,8),true,(38557/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(38557/250000)⟩, ⟨areaIndex (1,2,7),true,(117353/1000000)⟩, ⟨areaIndex (1,3,8),false,(61207/125000)⟩,
   ⟨areaIndex (0,3,8),false,(4153/8000)⟩, ⟨areaIndex (0,2,8),false,(1718/3125)⟩, ⟨areaIndex (0,1,8),false,(91961/250000)⟩,
   ⟨areaIndex (2,3,4),false,(643949/1000000)⟩, ⟨areaIndex (2,4,5),false,(25099/40000)⟩, ⟨areaIndex (0,4,5),true,(14079/125000)⟩,
   ⟨areaIndex (1,3,9),true,(144707/1000000)⟩, ⟨areaIndex (1,3,4),false,(661161/1000000)⟩, ⟨areaIndex (0,1,4),false,(138461/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[12, 26, 387, 22, 40, 20],⟨areaIndex (0,8,9),true,(205823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[13, 27, 388, 23, 13],⟨areaIndex (3,4,8),false,(12647/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[14, 28, 389, 24, 25, 330],⟨areaIndex (4,5,8),false,(27321/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[358, 40, 22, 393, 55, 385],⟨areaIndex (1,3,7),true,(52933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[359, 41, 23, 394, 398, 380],⟨areaIndex (2,3,7),true,(23879/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[8, 369, 37, 395, 29, 15, 384],⟨areaIndex (1,4,7),false,(86727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[9, 370, 38, 396, 65, 32],⟨areaIndex (3,4,7),true,(20143/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[360, 34, 6, 394, 57, 13, 382],⟨areaIndex (2,3,8),false,(552003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[10, 372, 70, 4, 21, 13],⟨areaIndex (0,1,7),false,(27819/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[11, 373, 71, 5, 407, 59, 13],⟨areaIndex (0,2,7),false,(439071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[12, 374, 72, 6, 392, 44],⟨areaIndex (3,5,7),true,(165859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[361, 373, 47, 390, 12, 385, 64],⟨areaIndex (2,7,8),true,(64751/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(64751/500000)⟩, ⟨areaIndex (3,5,7),true,(165859/1000000)⟩, ⟨areaIndex (0,2,7),false,(439071/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(27819/100000)⟩, ⟨areaIndex (2,3,8),false,(552003/1000000)⟩, ⟨areaIndex (3,4,7),true,(20143/125000)⟩,
   ⟨areaIndex (1,4,7),false,(86727/250000)⟩, ⟨areaIndex (2,3,7),true,(23879/200000)⟩, ⟨areaIndex (1,3,7),true,(52933/500000)⟩,
   ⟨areaIndex (4,5,8),false,(27321/100000)⟩, ⟨areaIndex (3,4,8),false,(12647/31250)⟩, ⟨areaIndex (0,8,9),true,(205823/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[18, 5, 386, 7, 58, 29, 391],⟨areaIndex (1,7,8),true,(36479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[342, 47, 385, 28, 44, 404],⟨areaIndex (0,5,8),true,(128749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 378, 2, 9, 28, 384, 376],⟨areaIndex (4,5,7),true,(68659/500000)⟩⟩, .regular ⟨.polynomial 42,[379, 40],⟨areaIndex (0,3,4),true,(3501/5000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 403, 395],⟨areaIndex (0,1,4),true,(85057/250000)⟩⟩, .regular ⟨.polynomial 0,[29, 407, 10],⟨areaIndex (0,4,7),false,(114309/200000)⟩⟩,
   .regular ⟨.polynomial 51,[373, 408, 7],⟨areaIndex (0,5,7),false,(310639/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 6, 383],⟨areaIndex (1,3,8),true,(172391/500000)⟩⟩,
   .regular ⟨.polynomial 21,[392, 8, 381],⟨areaIndex (2,5,7),true,(157751/500000)⟩⟩, .regular ⟨.polynomial 2,[419, 5, 4, 415, 378],⟨areaIndex (0,1,3),true,(175137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[420, 6, 5, 416, 35],⟨areaIndex (0,2,4),true,(495379/1000000)⟩⟩, .regular ⟨.polynomial 2,[36, 380, 421, 7, 6],⟨areaIndex (0,2,3),false,(280801/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(280801/500000)⟩, ⟨areaIndex (0,2,4),true,(495379/1000000)⟩, ⟨areaIndex (0,1,3),true,(175137/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157751/500000)⟩, ⟨areaIndex (1,3,8),true,(172391/500000)⟩, ⟨areaIndex (0,5,7),false,(310639/500000)⟩,
   ⟨areaIndex (0,4,7),false,(114309/200000)⟩, ⟨areaIndex (0,1,4),true,(85057/250000)⟩, ⟨areaIndex (0,3,4),true,(3501/5000)⟩,
   ⟨areaIndex (4,5,7),true,(68659/500000)⟩, ⟨areaIndex (0,5,8),true,(128749/1000000)⟩, ⟨areaIndex (1,7,8),true,(36479/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[2, 411, 7, 46, 36],⟨areaIndex (0,1,8),true,(154873/1000000)⟩⟩, .regular ⟨.polynomial 65,[38, 378, 8, 65, 9],⟨areaIndex (0,1,9),false,(284097/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[424, 68, 9, 69, 39],⟨areaIndex (1,2,4),true,(259461/1000000)⟩⟩, .regular ⟨.polynomial 4,[425, 409, 55, 70, 40],⟨areaIndex (1,2,5),true,(254709/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[426, 8, 3, 71, 41],⟨areaIndex (1,2,8),true,(40473/250000)⟩⟩, .regular ⟨.polynomial 63,[427, 62, 12, 413, 47],⟨areaIndex (0,1,9),true,(12387/125000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 39, 0, 72, 43],⟨areaIndex (1,4,9),true,(9703/31250)⟩⟩, .regular ⟨.polynomial 45,[6, 40, 1, 11, 44],⟨areaIndex (1,8,9),true,(187993/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 407, 416, 408, 380],⟨areaIndex (1,2,3),true,(107849/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 415, 46, 361, 388],⟨areaIndex (1,3,4),true,(223741/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 23, 424, 416, 389],⟨areaIndex (1,3,7),true,(21267/200000)⟩⟩, .regular ⟨.polynomial 52,[13, 398, 57, 44, 37],⟨areaIndex (0,3,9),true,(196719/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(196719/1000000)⟩, ⟨areaIndex (1,3,7),true,(21267/200000)⟩, ⟨areaIndex (1,3,4),true,(223741/500000)⟩,
   ⟨areaIndex (1,2,3),true,(107849/1000000)⟩, ⟨areaIndex (1,8,9),true,(187993/1000000)⟩, ⟨areaIndex (1,4,9),true,(9703/31250)⟩,
   ⟨areaIndex (0,1,9),true,(12387/125000)⟩, ⟨areaIndex (1,2,8),true,(40473/250000)⟩, ⟨areaIndex (1,2,5),true,(254709/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(259461/1000000)⟩, ⟨areaIndex (0,1,9),false,(284097/1000000)⟩, ⟨areaIndex (0,1,8),true,(154873/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 5,[430, 25, 426, 412, 391],⟨areaIndex (2,3,7),true,(749/6250)⟩⟩, .regular ⟨.polynomial 46,[21, 401, 427, 63, 40],⟨areaIndex (3,4,7),true,(161351/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[420, 402, 3, 72, 40],⟨areaIndex (3,5,7),true,(16601/100000)⟩⟩, .regular ⟨.polynomial 32,[11, 73, 421, 411, 368],⟨areaIndex (1,5,8),true,(23077/200000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 403, 62, 8, 42],⟨areaIndex (0,8,9),true,(214167/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 428, 402, 25, 405, 49, 23],⟨areaIndex (3,5,8),true,(79637/500000)⟩⟩,
   .regular ⟨.polynomial 33,[432, 71, 406, 19, 64, 416, 48],⟨areaIndex (0,7,8),true,(14347/100000)⟩⟩, .regular ⟨.polynomial 58,[27, 15, 26, 419, 56, 50, 53],⟨areaIndex (0,2,5),true,(85313/250000)⟩⟩,
   .regular ⟨.polynomial 59,[54, 34, 22, 418, 27, 7, 28],⟨areaIndex (1,2,7),false,(3331/10000)⟩⟩, .regular ⟨.polynomial 66,[397, 55, 19, 373, 73, 412, 29],⟨areaIndex (1,5,9),false,(470131/500000)⟩⟩,
   .regular ⟨.polynomial 35,[444, 72, 13, 433, 440, 425, 59],⟨areaIndex (2,4,8),true,(171537/1000000)⟩⟩, .regular ⟨.polynomial 53,[429, 434, 438, 426, 60, 44, 45],⟨areaIndex (0,1,5),true,(115787/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(115787/1000000)⟩, ⟨areaIndex (2,4,8),true,(171537/1000000)⟩, ⟨areaIndex (1,5,9),false,(470131/500000)⟩,
   ⟨areaIndex (1,2,7),false,(3331/10000)⟩, ⟨areaIndex (0,2,5),true,(85313/250000)⟩, ⟨areaIndex (0,7,8),true,(14347/100000)⟩,
   ⟨areaIndex (3,5,8),true,(79637/500000)⟩, ⟨areaIndex (0,8,9),true,(214167/1000000)⟩, ⟨areaIndex (1,5,8),true,(23077/200000)⟩,
   ⟨areaIndex (3,5,7),true,(16601/100000)⟩, ⟨areaIndex (3,4,7),true,(161351/1000000)⟩, ⟨areaIndex (2,3,7),true,(749/6250)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[57, 435, 12, 427, 18, 74, 61],⟨areaIndex (4,8,9),true,(171511/1000000)⟩⟩, .regular ⟨.polynomial 54,[33, 410, 436, 10, 71, 34, 30],⟨areaIndex (3,4,8),true,(202157/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[34, 411, 420, 7, 58, 414, 405],⟨areaIndex (4,7,8),true,(12631/125000)⟩⟩, .regular ⟨.polynomial 11,[26, 438, 430],⟨areaIndex (0,1,4),true,(340873/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 407, 380],⟨areaIndex (0,4,5),false,(485937/1000000)⟩⟩, .regular ⟨.polynomial 39,[443, 10, 417],⟨areaIndex (0,3,8),true,(32947/100000)⟩⟩,
   .regular ⟨.polynomial 49,[441, 11, 3],⟨areaIndex (0,4,7),true,(168759/500000)⟩⟩, .regular ⟨.polynomial 12,[41, 12, 416],⟨areaIndex (0,5,7),true,(365219/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 50, 430],⟨areaIndex (1,2,4),false,(9172/15625)⟩⟩, .regular ⟨.polynomial 40,[22, 44, 421],⟨areaIndex (1,3,8),true,(345251/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 432, 20],⟨areaIndex (2,3,4),true,(374191/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 47, 423],⟨areaIndex (2,3,8),true,(171171/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(171171/500000)⟩, ⟨areaIndex (2,3,4),true,(374191/1000000)⟩, ⟨areaIndex (1,3,8),true,(345251/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(9172/15625)⟩, ⟨areaIndex (0,5,7),true,(365219/1000000)⟩, ⟨areaIndex (0,4,7),true,(168759/500000)⟩,
   ⟨areaIndex (0,3,8),true,(32947/100000)⟩, ⟨areaIndex (0,4,5),false,(485937/1000000)⟩, ⟨areaIndex (0,1,4),true,(340873/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12631/125000)⟩, ⟨areaIndex (3,4,8),true,(202157/1000000)⟩, ⟨areaIndex (4,8,9),true,(171511/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 14,[13, 432, 422],⟨areaIndex (2,4,5),true,(357537/1000000)⟩⟩, .regular ⟨.polynomial 15,[45],⟨areaIndex (0,1,3),false,(1499/5000)⟩⟩,
   .regular ⟨.polynomial 15,[40],⟨areaIndex (0,3,4),false,(824863/1000000)⟩⟩, .regular ⟨.polynomial 16,[29],⟨areaIndex (0,1,4),false,(276259/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (1,3,4),false,(659127/1000000)⟩⟩, .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [428, 67] ⟨areaIndex (1,3,9),true,(145457/1000000)⟩,
   .regular ⟨.polynomial 56,[18],⟨areaIndex (0,4,5),true,(115787/1000000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,5),false,(625809/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(642463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 448, 456, 44, 5],⟨areaIndex (0,1,8),false,(183259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[6, 449, 457, 45, 468, 427],⟨areaIndex (0,2,8),false,(137259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[7, 450, 458, 46, 49, 8],⟨areaIndex (0,3,8),false,(258851/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(258851/500000)⟩, ⟨areaIndex (0,2,8),false,(137259/250000)⟩, ⟨areaIndex (0,1,8),false,(183259/500000)⟩,
   ⟨areaIndex (2,3,4),false,(642463/1000000)⟩, ⟨areaIndex (2,4,5),false,(625809/1000000)⟩, ⟨areaIndex (0,4,5),true,(115787/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(145457/1000000)⟩, ⟨areaIndex (1,3,4),false,(659127/1000000)⟩, ⟨areaIndex (0,1,4),false,(276259/500000)⟩,
   ⟨areaIndex (0,3,4),false,(824863/1000000)⟩, ⟨areaIndex (0,1,3),false,(1499/5000)⟩, ⟨areaIndex (2,4,5),true,(357537/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 451, 459, 47, 10, 7],⟨areaIndex (1,3,8),false,(487701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[10, 35, 18, 463, 471, 40, 46],⟨areaIndex (1,2,7),true,(117843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[11, 24, 461, 20, 52, 22],⟨areaIndex (0,1,8),true,(77949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[12, 25, 462, 21, 12],⟨areaIndex (3,4,8),false,(402393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[13, 26, 463, 22, 23, 404],⟨areaIndex (4,5,8),false,(54311/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[432, 38, 21, 467, 14, 10],⟨areaIndex (0,4,7),false,(113977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[433, 39, 22, 468, 56, 460],⟨areaIndex (1,3,7),true,(21273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[434, 40, 23, 469, 473, 455],⟨areaIndex (2,3,7),true,(119883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[8, 444, 37, 470, 28, 15, 459],⟨areaIndex (1,4,7),false,(551/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[9, 445, 38, 471, 65, 31],⟨areaIndex (3,4,7),true,(162099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[4, 31, 39, 469, 73, 1],⟨areaIndex (1,7,8),false,(276441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[436, 34, 42, 470, 59, 14, 458],⟨areaIndex (2,3,8),false,(548993/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(548993/1000000)⟩, ⟨areaIndex (1,7,8),false,(276441/1000000)⟩, ⟨areaIndex (3,4,7),true,(162099/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(551/1600)⟩, ⟨areaIndex (2,3,7),true,(119883/1000000)⟩, ⟨areaIndex (1,3,7),true,(21273/200000)⟩,
   ⟨areaIndex (0,4,7),false,(113977/200000)⟩, ⟨areaIndex (4,5,8),false,(54311/200000)⟩, ⟨areaIndex (3,4,8),false,(402393/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(77949/500000)⟩, ⟨areaIndex (1,2,7),true,(117843/1000000)⟩, ⟨areaIndex (1,3,8),false,(487701/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[11, 448, 71, 5, 22, 14],⟨areaIndex (0,1,7),false,(138333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[12, 449, 72, 6, 483, 61, 14],⟨areaIndex (0,2,7),false,(86807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[13, 450, 73, 7, 468, 44],⟨areaIndex (3,5,7),true,(41769/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[437, 449, 47, 466, 13, 461, 66],⟨areaIndex (2,7,8),true,(16199/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[19, 6, 462, 8, 59, 30, 467],⟨areaIndex (1,7,8),true,(9181/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[418, 47, 461, 29, 45, 480],⟨areaIndex (0,5,8),true,(26217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 454, 2, 10, 29, 460, 452],⟨areaIndex (4,5,7),true,(34453/250000)⟩⟩, .regular ⟨.polynomial 42,[455, 40],⟨areaIndex (0,3,4),true,(350449/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 479, 471],⟨areaIndex (0,1,4),true,(170949/500000)⟩⟩, .regular ⟨.polynomial 0,[30, 483, 11],⟨areaIndex (0,4,7),false,(142441/250000)⟩⟩,
   .regular ⟨.polynomial 51,[449, 484, 7],⟨areaIndex (0,5,7),false,(620061/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 6, 459],⟨areaIndex (1,3,8),true,(346261/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(346261/1000000)⟩, ⟨areaIndex (0,5,7),false,(620061/1000000)⟩, ⟨areaIndex (0,4,7),false,(142441/250000)⟩,
   ⟨areaIndex (0,1,4),true,(170949/500000)⟩, ⟨areaIndex (0,3,4),true,(350449/500000)⟩, ⟨areaIndex (4,5,7),true,(34453/250000)⟩,
   ⟨areaIndex (0,5,8),true,(26217/200000)⟩, ⟨areaIndex (1,7,8),true,(9181/62500)⟩, ⟨areaIndex (2,7,8),true,(16199/125000)⟩,
   ⟨areaIndex (3,5,7),true,(41769/250000)⟩, ⟨areaIndex (0,2,7),false,(86807/200000)⟩, ⟨areaIndex (0,1,7),false,(138333/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 21,[468, 8, 457],⟨areaIndex (2,5,7),true,(39449/125000)⟩⟩, .regular ⟨.polynomial 2,[495, 5, 4, 491, 454],⟨areaIndex (0,1,3),true,(87849/500000)⟩⟩,
   .regular ⟨.polynomial 2,[496, 6, 5, 492, 36],⟨areaIndex (0,2,4),true,(1559/3125)⟩⟩, .regular ⟨.polynomial 2,[37, 456, 497, 7, 6],⟨areaIndex (0,2,3),false,(55579/100000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 487, 7, 46, 37],⟨areaIndex (0,1,8),true,(156371/1000000)⟩⟩, .regular ⟨.polynomial 65,[39, 454, 8, 65, 9],⟨areaIndex (0,1,9),false,(70127/250000)⟩⟩,
   .regular ⟨.polynomial 4,[500, 484, 54, 69, 40],⟨areaIndex (1,2,5),true,(32117/125000)⟩⟩, .regular ⟨.polynomial 62,[501, 7, 2, 70, 41],⟨areaIndex (1,2,8),true,(10229/62500)⟩⟩,
   .regular ⟨.polynomial 63,[502, 73, 11, 488, 47],⟨areaIndex (0,1,9),true,(103359/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 39, 0, 71, 43],⟨areaIndex (1,4,9),true,(64031/200000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 40, 1, 10, 44],⟨areaIndex (1,8,9),true,(48811/250000)⟩⟩, .regular ⟨.polynomial 67,[4, 41, 491, 489, 61],⟨areaIndex (1,2,3),true,(10839/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(10839/100000)⟩, ⟨areaIndex (1,8,9),true,(48811/250000)⟩, ⟨areaIndex (1,4,9),true,(64031/200000)⟩,
   ⟨areaIndex (0,1,9),true,(103359/1000000)⟩, ⟨areaIndex (1,2,8),true,(10229/62500)⟩, ⟨areaIndex (1,2,5),true,(32117/125000)⟩,
   ⟨areaIndex (0,1,9),false,(70127/250000)⟩, ⟨areaIndex (0,1,8),true,(156371/1000000)⟩, ⟨areaIndex (0,2,3),false,(55579/100000)⟩,
   ⟨areaIndex (0,2,4),true,(1559/3125)⟩, ⟨areaIndex (0,1,3),true,(87849/500000)⟩, ⟨areaIndex (2,5,7),true,(39449/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 26,[16, 490, 46, 436, 463],⟨areaIndex (1,3,4),true,(89687/200000)⟩⟩, .regular ⟨.polynomial 27,[11, 22, 499, 491, 464],⟨areaIndex (1,3,7),true,(26671/250000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 473, 56, 44, 37],⟨areaIndex (0,3,9),true,(24847/125000)⟩⟩, .regular ⟨.polynomial 5,[505, 24, 501, 487, 466],⟨areaIndex (2,3,7),true,(120181/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 476, 502, 62, 40],⟨areaIndex (3,4,7),true,(10139/62500)⟩⟩, .regular ⟨.polynomial 29,[495, 477, 3, 71, 40],⟨areaIndex (3,5,7),true,(8359/50000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 72, 496, 486, 443],⟨areaIndex (1,5,8),true,(116279/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 478, 61, 8, 42],⟨areaIndex (0,8,9),true,(221353/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 503, 477, 24, 480, 49, 22],⟨areaIndex (3,5,8),true,(160591/1000000)⟩⟩, .regular ⟨.polynomial 33,[507, 70, 481, 18, 63, 491, 48],⟨areaIndex (0,7,8),true,(144739/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 15, 25, 494, 56, 50, 53],⟨areaIndex (0,2,5),true,(4357/12500)⟩⟩, .regular ⟨.polynomial 59,[54, 33, 21, 493, 26, 7, 27],⟨areaIndex (1,2,7),false,(326231/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(326231/1000000)⟩, ⟨areaIndex (0,2,5),true,(4357/12500)⟩, ⟨areaIndex (0,7,8),true,(144739/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(160591/1000000)⟩, ⟨areaIndex (0,8,9),true,(221353/1000000)⟩, ⟨areaIndex (1,5,8),true,(116279/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8359/50000)⟩, ⟨areaIndex (3,4,7),true,(10139/62500)⟩, ⟨areaIndex (2,3,7),true,(120181/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(24847/125000)⟩, ⟨areaIndex (1,3,7),true,(26671/250000)⟩, ⟨areaIndex (1,3,4),true,(89687/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 66,[472, 55, 18, 448, 72, 487, 28],⟨areaIndex (1,5,9),false,(467393/500000)⟩⟩, .regular ⟨.polynomial 35,[519, 71, 13, 508, 515, 500, 59],⟨areaIndex (2,4,8),true,(172893/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[504, 509, 513, 501, 60, 45, 46],⟨areaIndex (0,1,5),true,(11847/100000)⟩⟩, .regular ⟨.polynomial 36,[57, 510, 12, 502, 18, 73, 61],⟨areaIndex (4,8,9),true,(176479/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 485, 511, 10, 70, 33, 29],⟨areaIndex (3,4,8),true,(8137/40000)⟩⟩, .regular ⟨.polynomial 37,[33, 486, 495, 7, 58, 489, 480],⟨areaIndex (4,7,8),true,(101589/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 513, 505],⟨areaIndex (0,1,4),true,(342371/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 482, 455],⟨areaIndex (0,4,5),false,(485239/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[518, 10, 492],⟨areaIndex (0,3,8),true,(330739/1000000)⟩⟩, .regular ⟨.polynomial 12,[39, 11, 490],⟨areaIndex (0,5,7),true,(46103/125000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 49, 504],⟨areaIndex (1,2,4),false,(288803/500000)⟩⟩, .regular ⟨.polynomial 40,[21, 42, 495],⟨areaIndex (1,3,8),true,(17329/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(17329/50000)⟩, ⟨areaIndex (1,2,4),false,(288803/500000)⟩, ⟨areaIndex (0,5,7),true,(46103/125000)⟩,
   ⟨areaIndex (0,3,8),true,(330739/1000000)⟩, ⟨areaIndex (0,4,5),false,(485239/1000000)⟩, ⟨areaIndex (0,1,4),true,(342371/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101589/1000000)⟩, ⟨areaIndex (3,4,8),true,(8137/40000)⟩, ⟨areaIndex (4,8,9),true,(176479/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(11847/100000)⟩, ⟨areaIndex (2,4,8),true,(172893/1000000)⟩, ⟨areaIndex (1,5,9),false,(467393/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 55,[20, 506, 19],⟨areaIndex (2,3,4),true,(75081/200000)⟩⟩, .regular ⟨.polynomial 13,[21, 45, 497],⟨areaIndex (2,3,8),true,(342773/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 506, 496],⟨areaIndex (2,4,5),true,(358893/1000000)⟩⟩, .regular ⟨.polynomial 15,[43],⟨areaIndex (0,1,3),false,(149551/500000)⟩⟩,
   .regular ⟨.polynomial 15,[38],⟨areaIndex (0,3,4),false,(412151/500000)⟩⟩, .regular ⟨.polynomial 16,[28],⟨areaIndex (0,1,4),false,(110313/200000)⟩⟩,
   .regular ⟨.polynomial 16,[11],⟨areaIndex (1,3,4),false,(657629/1000000)⟩⟩, .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [502, 66] ⟨areaIndex (1,3,9),true,(14599/100000)⟩,
   .support 68 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [36, 57] ⟨areaIndex (1,2,7),true,(119437/1000000)⟩, .regular ⟨.polynomial 56,[18],⟨areaIndex (0,4,5),true,(11847/100000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,5),false,(124919/200000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,3,4),false,(641107/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(641107/1000000)⟩, ⟨areaIndex (2,4,5),false,(124919/200000)⟩, ⟨areaIndex (0,4,5),true,(11847/100000)⟩,
   ⟨areaIndex (1,2,7),true,(119437/1000000)⟩, ⟨areaIndex (1,3,9),true,(14599/100000)⟩, ⟨areaIndex (1,3,4),false,(657629/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(110313/200000)⟩, ⟨areaIndex (0,3,4),false,(412151/500000)⟩, ⟨areaIndex (0,1,3),false,(149551/500000)⟩,
   ⟨areaIndex (2,4,5),true,(358893/1000000)⟩, ⟨areaIndex (2,3,8),true,(342773/1000000)⟩, ⟨areaIndex (2,3,4),true,(75081/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[6, 523, 531, 43, 46, 7],⟨areaIndex (0,3,8),false,(103341/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 524, 532, 44, 9, 6],⟨areaIndex (1,3,8),false,(243147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[9, 21, 533, 17, 48, 19],⟨areaIndex (0,1,8),true,(78597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[10, 22, 534, 18, 10],⟨areaIndex (3,4,8),false,(400563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[11, 23, 535, 19, 20, 476],⟨areaIndex (4,5,8),false,(135161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[504, 35, 19, 539, 12, 7],⟨areaIndex (0,4,7),false,(56811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[505, 36, 20, 540, 52, 532],⟨areaIndex (1,3,7),true,(21341/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[506, 37, 21, 541, 545, 527],⟨areaIndex (2,3,7),true,(120211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[7, 516, 34, 542, 25, 13, 531],⟨areaIndex (1,4,7),false,(17127/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[8, 517, 35, 543, 61, 28],⟨areaIndex (3,4,7),true,(81383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[4, 28, 36, 541, 69, 1],⟨areaIndex (1,7,8),false,(274687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[508, 31, 39, 542, 55, 11, 530],⟨areaIndex (2,3,8),false,(546431/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(546431/1000000)⟩, ⟨areaIndex (1,7,8),false,(274687/1000000)⟩, ⟨areaIndex (3,4,7),true,(81383/500000)⟩,
   ⟨areaIndex (1,4,7),false,(17127/50000)⟩, ⟨areaIndex (2,3,7),true,(120211/1000000)⟩, ⟨areaIndex (1,3,7),true,(21341/200000)⟩,
   ⟨areaIndex (0,4,7),false,(56811/100000)⟩, ⟨areaIndex (4,5,8),false,(135161/500000)⟩, ⟨areaIndex (3,4,8),false,(400563/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(78597/500000)⟩, ⟨areaIndex (1,3,8),false,(243147/500000)⟩, ⟨areaIndex (0,3,8),false,(103341/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[10, 520, 67, 5, 538, 39],⟨areaIndex (3,5,7),true,(167959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[507, 519, 42, 536, 16, 531, 60],⟨areaIndex (2,7,8),true,(129841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 4, 532, 6, 54, 26, 537],⟨areaIndex (1,7,8),true,(5909/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[488, 42, 531, 25, 40, 550],⟨areaIndex (0,5,8),true,(66437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[4, 524, 2, 8, 25, 530, 522],⟨areaIndex (4,5,7),true,(138253/1000000)⟩⟩, .regular ⟨.polynomial 42,[525, 35],⟨areaIndex (0,3,4),true,(701439/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 549, 541],⟨areaIndex (0,1,4),true,(171597/500000)⟩⟩, .regular ⟨.polynomial 51,[518, 553, 6],⟨areaIndex (0,5,7),false,(309589/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 5, 528],⟨areaIndex (1,3,8),true,(34743/100000)⟩⟩, .regular ⟨.polynomial 61,[13, 539, 11],⟨areaIndex (2,3,4),true,(375977/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[538, 8, 527],⟨areaIndex (2,5,7),true,(315841/1000000)⟩⟩, .regular ⟨.polynomial 2,[565, 5, 4, 561, 524],⟨areaIndex (0,1,3),true,(176133/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(176133/1000000)⟩, ⟨areaIndex (2,5,7),true,(315841/1000000)⟩, ⟨areaIndex (2,3,4),true,(375977/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(34743/100000)⟩, ⟨areaIndex (0,5,7),false,(309589/500000)⟩, ⟨areaIndex (0,1,4),true,(171597/500000)⟩,
   ⟨areaIndex (0,3,4),true,(701439/1000000)⟩, ⟨areaIndex (4,5,7),true,(138253/1000000)⟩, ⟨areaIndex (0,5,8),true,(66437/500000)⟩,
   ⟨areaIndex (1,7,8),true,(5909/40000)⟩, ⟨areaIndex (2,7,8),true,(129841/1000000)⟩, ⟨areaIndex (3,5,7),true,(167959/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 2,[566, 6, 5, 562, 32],⟨areaIndex (0,2,4),true,(250641/500000)⟩⟩, .regular ⟨.polynomial 2,[33, 526, 567, 7, 6],⟨areaIndex (0,2,3),false,(275907/500000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 557, 7, 41, 33],⟨areaIndex (0,1,8),true,(157573/1000000)⟩⟩, .regular ⟨.polynomial 65,[35, 524, 8, 60, 9],⟨areaIndex (0,1,9),false,(139023/500000)⟩⟩,
   .regular ⟨.polynomial 23,[570, 63, 9, 64, 36],⟨areaIndex (1,2,4),true,(1319/5000)⟩⟩, .regular ⟨.polynomial 4,[571, 555, 50, 65, 37],⟨areaIndex (1,2,5),true,(258717/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[572, 9, 3, 66, 38],⟨areaIndex (1,2,8),true,(20641/125000)⟩⟩, .regular ⟨.polynomial 63,[573, 69, 12, 559, 44],⟨areaIndex (0,1,9),true,(21361/200000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 36, 0, 11, 40],⟨areaIndex (1,8,9),true,(50243/250000)⟩⟩, .regular ⟨.polynomial 67,[3, 37, 561, 559, 56],⟨areaIndex (1,2,3),true,(109449/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 560, 42, 506, 533],⟨areaIndex (1,3,4),true,(28069/62500)⟩⟩, .regular ⟨.polynomial 27,[11, 22, 569, 561, 534],⟨areaIndex (1,3,7),true,(106943/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(106943/1000000)⟩, ⟨areaIndex (1,3,4),true,(28069/62500)⟩, ⟨areaIndex (1,2,3),true,(109449/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(50243/250000)⟩, ⟨areaIndex (0,1,9),true,(21361/200000)⟩, ⟨areaIndex (1,2,8),true,(20641/125000)⟩,
   ⟨areaIndex (1,2,5),true,(258717/1000000)⟩, ⟨areaIndex (1,2,4),true,(1319/5000)⟩, ⟨areaIndex (0,1,9),false,(139023/500000)⟩,
   ⟨areaIndex (0,1,8),true,(157573/1000000)⟩, ⟨areaIndex (0,2,3),false,(275907/500000)⟩, ⟨areaIndex (0,2,4),true,(250641/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 52,[12, 543, 51, 40, 34],⟨areaIndex (0,3,9),true,(200343/1000000)⟩⟩, .regular ⟨.polynomial 5,[575, 24, 571, 557, 536],⟨areaIndex (2,3,7),true,(120429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[564, 546, 2, 65, 36],⟨areaIndex (3,5,7),true,(84019/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 66, 565, 555, 512],⟨areaIndex (1,5,8),true,(116967/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 547, 55, 7, 38],⟨areaIndex (0,8,9),true,(227089/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 572, 546, 23, 549, 43, 35],⟨areaIndex (3,5,8),true,(161727/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[8, 573, 20, 15, 13, 57, 47],⟨areaIndex (0,2,8),true,(59559/250000)⟩⟩, .regular ⟨.polynomial 33,[577, 65, 551, 18, 58, 561, 43],⟨areaIndex (0,7,8),true,(72887/500000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 14, 25, 564, 52, 45, 49],⟨areaIndex (0,2,5),true,(354049/1000000)⟩⟩, .regular ⟨.polynomial 66,[541, 50, 17, 517, 66, 556, 27],⟨areaIndex (1,5,9),false,(232689/250000)⟩⟩,
   .regular ⟨.polynomial 35,[588, 65, 12, 577, 584, 569, 54],⟨areaIndex (2,4,8),true,(8701/50000)⟩⟩, .regular ⟨.polynomial 53,[573, 578, 582, 570, 55, 42, 43],⟨areaIndex (0,1,5),true,(24081/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(24081/200000)⟩, ⟨areaIndex (2,4,8),true,(8701/50000)⟩, ⟨areaIndex (1,5,9),false,(232689/250000)⟩,
   ⟨areaIndex (0,2,5),true,(354049/1000000)⟩, ⟨areaIndex (0,7,8),true,(72887/500000)⟩, ⟨areaIndex (0,2,8),true,(59559/250000)⟩,
   ⟨areaIndex (3,5,8),true,(161727/1000000)⟩, ⟨areaIndex (0,8,9),true,(227089/1000000)⟩, ⟨areaIndex (1,5,8),true,(116967/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84019/500000)⟩, ⟨areaIndex (2,3,7),true,(120429/1000000)⟩, ⟨areaIndex (0,3,9),true,(200343/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 36,[52, 579, 11, 571, 16, 67, 56],⟨areaIndex (4,8,9),true,(7213/40000)⟩⟩, .regular ⟨.polynomial 54,[31, 554, 580, 10, 64, 32, 29],⟨areaIndex (3,4,8),true,(204443/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 555, 564, 6, 52, 558, 549],⟨areaIndex (4,7,8),true,(102039/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 582, 574],⟨areaIndex (0,1,4),true,(343573/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 583, 5],⟨areaIndex (0,2,4),true,(63157/125000)⟩⟩, .regular ⟨.polynomial 48,[35, 552, 525],⟨areaIndex (0,4,5),false,(242349/500000)⟩⟩,
   .regular ⟨.polynomial 39,[588, 10, 562],⟨areaIndex (0,3,8),true,(165887/500000)⟩⟩, .regular ⟨.polynomial 12,[39, 11, 560],⟨areaIndex (0,5,7),true,(5807/15625)⟩⟩,
   .regular ⟨.polynomial 40,[20, 41, 564],⟨areaIndex (1,3,8),true,(86917/250000)⟩⟩, .regular ⟨.polynomial 13,[19, 43, 565],⟨areaIndex (2,3,8),true,(34327/100000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 574, 564],⟨areaIndex (2,4,5),true,(18001/50000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (0,1,3),false,(298561/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(298561/1000000)⟩, ⟨areaIndex (2,4,5),true,(18001/50000)⟩, ⟨areaIndex (2,3,8),true,(34327/100000)⟩,
   ⟨areaIndex (1,3,8),true,(86917/250000)⟩, ⟨areaIndex (0,5,7),true,(5807/15625)⟩, ⟨areaIndex (0,3,8),true,(165887/500000)⟩,
   ⟨areaIndex (0,4,5),false,(242349/500000)⟩, ⟨areaIndex (0,2,4),true,(63157/125000)⟩, ⟨areaIndex (0,1,4),true,(343573/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(102039/1000000)⟩, ⟨areaIndex (3,4,8),true,(204443/1000000)⟩, ⟨areaIndex (4,8,9),true,(7213/40000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 15,[36],⟨areaIndex (0,3,4),false,(823867/1000000)⟩⟩, .regular ⟨.polynomial 16,[26],⟨areaIndex (0,1,4),false,(34431/62500)⟩⟩,
   .regular ⟨.polynomial 16,[10],⟨areaIndex (1,3,4),false,(656427/1000000)⟩⟩, .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [570, 61] ⟨areaIndex (1,3,9),true,(73187/500000)⟩,
   .support 68 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [33, 53] ⟨areaIndex (1,2,7),true,(120789/1000000)⟩, .regular ⟨.polynomial 56,[17],⟨areaIndex (0,4,5),true,(24081/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(31999/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[5, 590, 598, 40, 43, 6],⟨areaIndex (0,3,8),false,(51597/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 591, 599, 41, 8, 5],⟨areaIndex (1,3,8),false,(485199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[8, 19, 600, 14, 45, 17],⟨areaIndex (0,1,8),true,(989/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[9, 20, 601, 15, 9],⟨areaIndex (3,4,8),false,(399093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[10, 21, 602, 16, 17, 543],⟨areaIndex (4,5,8),false,(269337/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(269337/1000000)⟩, ⟨areaIndex (3,4,8),false,(399093/1000000)⟩, ⟨areaIndex (0,1,8),true,(989/6250)⟩,
   ⟨areaIndex (1,3,8),false,(485199/1000000)⟩, ⟨areaIndex (0,3,8),false,(51597/100000)⟩, ⟨areaIndex (2,3,4),false,(31999/50000)⟩,
   ⟨areaIndex (0,4,5),true,(24081/200000)⟩, ⟨areaIndex (1,2,7),true,(120789/1000000)⟩, ⟨areaIndex (1,3,9),true,(73187/500000)⟩,
   ⟨areaIndex (1,3,4),false,(656427/1000000)⟩, ⟨areaIndex (0,1,4),false,(34431/62500)⟩, ⟨areaIndex (0,3,4),false,(823867/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[571, 33, 16, 606, 11, 6],⟨areaIndex (0,4,7),false,(141699/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[572, 34, 17, 607, 49, 599],⟨areaIndex (1,3,7),true,(106959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[573, 35, 18, 608, 612, 594],⟨areaIndex (2,3,7),true,(120451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[7, 583, 31, 609, 57, 25],⟨areaIndex (3,4,7),true,(81639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[573, 27, 35, 607, 50, 9, 595],⟨areaIndex (2,3,8),false,(272233/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[8, 585, 62, 3, 603, 35],⟨areaIndex (3,5,7),true,(168673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[572, 584, 38, 601, 13, 596, 55],⟨areaIndex (2,7,8),true,(65039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[12, 3, 597, 4, 48, 22, 602],⟨areaIndex (1,7,8),true,(148409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[553, 38, 596, 22, 35, 615],⟨areaIndex (0,5,8),true,(13429/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[4, 589, 2, 6, 22, 595, 587],⟨areaIndex (4,5,7),true,(138609/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[590, 31],⟨areaIndex (0,3,4),true,(701889/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 614, 606],⟨areaIndex (0,1,4),true,(4303/12500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(4303/12500)⟩, ⟨areaIndex (0,3,4),true,(701889/1000000)⟩, ⟨areaIndex (4,5,7),true,(138609/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13429/100000)⟩, ⟨areaIndex (1,7,8),true,(148409/1000000)⟩, ⟨areaIndex (2,7,8),true,(65039/500000)⟩,
   ⟨areaIndex (3,5,7),true,(168673/1000000)⟩, ⟨areaIndex (2,3,8),false,(272233/500000)⟩, ⟨areaIndex (3,4,7),true,(81639/500000)⟩,
   ⟨areaIndex (2,3,7),true,(120451/1000000)⟩, ⟨areaIndex (1,3,7),true,(106959/1000000)⟩, ⟨areaIndex (0,4,7),false,(141699/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 51,[583, 618, 6],⟨areaIndex (0,5,7),false,(19327/31250)⟩⟩, .regular ⟨.polynomial 61,[10, 603, 9],⟨areaIndex (2,3,4),true,(376729/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[602, 7, 591],⟨areaIndex (2,5,7),true,(158039/500000)⟩⟩, .regular ⟨.polynomial 2,[629, 4, 3, 625, 588],⟨areaIndex (0,1,3),true,(35297/200000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 619, 4, 33, 27],⟨areaIndex (0,1,8),true,(39637/250000)⟩⟩, .regular ⟨.polynomial 23,[631, 54, 5, 55, 29],⟨areaIndex (1,2,4),true,(266087/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[632, 616, 42, 56, 30],⟨areaIndex (1,2,5),true,(65079/250000)⟩⟩, .regular ⟨.polynomial 67,[0, 27, 619, 617, 45],⟨areaIndex (1,2,3),true,(110281/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 618, 32, 564, 591],⟨areaIndex (1,3,4),true,(449647/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 15, 627, 619, 592],⟨areaIndex (1,3,7),true,(53577/500000)⟩⟩,
   .regular ⟨.polynomial 29,[620, 602, 0, 52, 25],⟨areaIndex (3,5,7),true,(84369/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 53, 621, 611, 568],⟨areaIndex (1,5,8),true,(14697/125000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(14697/125000)⟩, ⟨areaIndex (3,5,7),true,(84369/500000)⟩, ⟨areaIndex (1,3,7),true,(53577/500000)⟩,
   ⟨areaIndex (1,3,4),true,(449647/1000000)⟩, ⟨areaIndex (1,2,3),true,(110281/1000000)⟩, ⟨areaIndex (1,2,5),true,(65079/250000)⟩,
   ⟨areaIndex (1,2,4),true,(266087/1000000)⟩, ⟨areaIndex (0,1,8),true,(39637/250000)⟩, ⟨areaIndex (0,1,3),true,(35297/200000)⟩,
   ⟨areaIndex (2,5,7),true,(158039/500000)⟩, ⟨areaIndex (2,3,4),true,(376729/1000000)⟩, ⟨areaIndex (0,5,7),false,(19327/31250)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 9,[1, 627, 601, 13, 604, 30, 23],⟨areaIndex (3,5,8),true,(10163/62500)⟩⟩, .regular ⟨.polynomial 69,[5, 628, 11, 8, 7, 42, 34],⟨areaIndex (0,2,8),true,(120551/500000)⟩⟩,
   .regular ⟨.polynomial 33,[632, 51, 606, 45, 43, 616, 31],⟨areaIndex (0,7,8),true,(73461/500000)⟩⟩, .regular ⟨.polynomial 35,[641, 49, 7, 630, 637, 622, 39],⟨areaIndex (2,4,8),true,(174911/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[626, 631, 635, 623, 40, 28, 29],⟨areaIndex (0,1,5),true,(3811/31250)⟩⟩, .regular ⟨.polynomial 54,[18, 606, 632, 6, 46, 19, 16],⟨areaIndex (3,4,8),true,(102637/500000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 607, 616, 3, 36, 610, 601],⟨areaIndex (4,7,8),true,(25603/250000)⟩⟩, .regular ⟨.polynomial 11,[14, 634, 626],⟨areaIndex (0,1,4),true,(86137/250000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 635, 4],⟨areaIndex (0,2,4),true,(509013/1000000)⟩⟩, .regular ⟨.polynomial 39,[639, 6, 613],⟨areaIndex (0,3,8),true,(166461/500000)⟩⟩,
   .regular ⟨.polynomial 49,[637, 7, 3],⟨areaIndex (0,4,7),true,(171167/500000)⟩⟩, .regular ⟨.polynomial 12,[26, 8, 612],⟨areaIndex (0,5,7),true,(93553/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(93553/250000)⟩, ⟨areaIndex (0,4,7),true,(171167/500000)⟩, ⟨areaIndex (0,3,8),true,(166461/500000)⟩,
   ⟨areaIndex (0,2,4),true,(509013/1000000)⟩, ⟨areaIndex (0,1,4),true,(86137/250000)⟩, ⟨areaIndex (4,7,8),true,(25603/250000)⟩,
   ⟨areaIndex (3,4,8),true,(102637/500000)⟩, ⟨areaIndex (0,1,5),true,(3811/31250)⟩, ⟨areaIndex (2,4,8),true,(174911/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(73461/500000)⟩, ⟨areaIndex (0,2,8),true,(120551/500000)⟩, ⟨areaIndex (3,5,8),true,(10163/62500)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 71,[631, 12, 614],⟨areaIndex (1,4,5),true,(37947/125000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (0,1,3),false,(298111/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22],⟨areaIndex (0,3,4),false,(164703/200000)⟩⟩, .regular ⟨.polynomial 16,[18],⟨areaIndex (0,1,4),false,(550353/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8],⟨areaIndex (1,3,4),false,(163863/250000)⟩⟩, .support 41 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [620, 44] ⟨areaIndex (1,3,9),true,(146673/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[2, 637, 645, 25, 26, 3],⟨areaIndex (0,3,8),false,(515373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 638, 646, 26, 5, 2],⟨areaIndex (1,3,8),false,(121077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[615, 21, 8, 650, 28, 642],⟨areaIndex (1,3,7),true,(107167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[2, 625, 18, 651, 13, 4, 640],⟨areaIndex (1,4,7),false,(339941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[3, 626, 19, 652, 35, 16],⟨areaIndex (3,4,7),true,(163699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[3, 627, 39, 2, 645, 22],⟨areaIndex (3,5,7),true,(5289/31250)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(5289/31250)⟩, ⟨areaIndex (3,4,7),true,(163699/1000000)⟩, ⟨areaIndex (1,4,7),false,(339941/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(107167/1000000)⟩, ⟨areaIndex (1,3,8),false,(121077/250000)⟩, ⟨areaIndex (0,3,8),false,(515373/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146673/1000000)⟩, ⟨areaIndex (1,3,4),false,(163863/250000)⟩, ⟨areaIndex (0,1,4),false,(550353/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(164703/200000)⟩, ⟨areaIndex (0,1,3),false,(298111/1000000)⟩, ⟨areaIndex (1,4,5),true,(37947/125000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(298111/1000000)⟩, ⟨areaIndex (0,1,4),true,(86137/250000)⟩,
   ⟨areaIndex (0,1,5),true,(3811/31250)⟩, ⟨areaIndex (0,2,4),true,(509013/1000000)⟩, ⟨areaIndex (0,3,4),true,(701889/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(166461/500000)⟩, ⟨areaIndex (0,4,7),true,(171167/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93553/250000)⟩, ⟨areaIndex (0,7,8),true,(73461/500000)⟩, ⟨areaIndex (1,2,4),true,(266087/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(163863/250000)⟩, ⟨areaIndex (1,3,8),false,(121077/250000)⟩,
   ⟨areaIndex (1,3,9),true,(146673/1000000)⟩, ⟨areaIndex (1,4,5),true,(37947/125000)⟩, ⟨areaIndex (1,4,7),false,(339941/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(174911/1000000)⟩, ⟨areaIndex (2,5,7),true,(158039/500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(163699/1000000)⟩, ⟨areaIndex (3,5,7),true,(5289/31250)⟩,
   ⟨areaIndex (3,5,8),true,(10163/62500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmppStage0
