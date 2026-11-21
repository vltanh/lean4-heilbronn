module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(714987/1000000)), ((21139/200000),(262867/500000)), ((117979/250000),(881577/1000000)), ((421691/1000000),(907/1000)), ((117979/250000),(881577/1000000)), ((114471/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((126173/500000),(732399/1000000)), ((146499/1000000),(38397/62500)), ((112497/1000000),(739731/1000000)), ((193113/500000),(448269/500000)), ((71/100),(1)), ((119863/1000000),(85591/125000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(26600565589/31250000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(239027953/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(132021/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(142357754999/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(780157119041/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(407967381271/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (26600565589/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239027953/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (132021/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142357754999/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (780157119041/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407967381271/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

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

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 7 2 3 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 4 2 5 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 7 2 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .affine (0,1,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,5,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 20],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 15],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 45, 55, 52, 11],⟨areaIndex (0,2,5),true,(18763/200000)⟩⟩, .regular ⟨.polynomial 3,[58, 24, 0, 39, 10],⟨areaIndex (1,2,5),true,(51451/500000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 21, 53, 24, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 20, 51, 27, 8],⟨areaIndex (0,3,9),true,(24567/250000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 21, 28, 22, 9],⟨areaIndex (3,5,9),true,(138597/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 34, 48, 43, 16],⟨areaIndex (2,4,8),true,(28997/250000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 31, 53, 4, 12],⟨areaIndex (0,2,5),true,(94177/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 23, 41, 27, 11],⟨areaIndex (1,5,8),true,(212523/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 24, 28, 26, 12],⟨areaIndex (4,5,8),true,(47321/500000)⟩⟩, .regular ⟨.polynomial 11,[0, 66, 29, 65, 3, 64, 12],⟨areaIndex (0,1,8),true,(110517/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(110517/1000000)⟩, ⟨areaIndex (4,5,8),true,(47321/500000)⟩, ⟨areaIndex (1,5,8),true,(212523/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(94177/1000000)⟩, ⟨areaIndex (2,4,8),true,(28997/250000)⟩, ⟨areaIndex (3,5,9),true,(138597/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(24567/250000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(51451/500000)⟩,
   ⟨areaIndex (0,2,5),true,(18763/200000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 50, 5, 61, 34, 52, 12],⟨areaIndex (0,3,7),true,(50563/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 30, 27, 48, 43, 32, 11],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 25, 30, 31, 37, 26, 15],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 15,[47, 53, 60, 40, 68, 28, 25],⟨areaIndex (5,7,9),true,(60751/500000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 3, 2],⟨areaIndex (0,2,3),true,(354499/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 45, 12],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 44, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 31, 30],⟨areaIndex (4,5,7),true,(140321/500000)⟩⟩,
   .regular ⟨.polynomial 20,[66],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[54],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 22,[43],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(140321/500000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩,
   ⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,2,3),true,(354499/1000000)⟩, ⟨areaIndex (5,7,9),true,(60751/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (0,3,7),true,(50563/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 57, 13, 78, 73, 60, 48],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 54, 68, 15, 82, 34],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 55, 69, 16, 78, 10],⟨areaIndex (2,4,8),true,(127081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[7, 56, 70, 17, 23, 58, 44],⟨areaIndex (3,8,9),true,(93679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[38, 55, 68, 82, 76, 63, 45],⟨areaIndex (3,4,7),true,(35401/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[39, 56, 69, 83, 75, 12, 1],⟨areaIndex (3,7,8),true,(117719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[4, 49, 71, 81, 82, 3],⟨areaIndex (2,4,7),true,(1858/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[37, 47, 23, 14, 70, 56],⟨areaIndex (2,3,8),true,(41209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[38, 48, 24, 15, 30, 10],⟨areaIndex (2,5,8),false,(277139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 49, 53, 1, 26, 80],⟨areaIndex (0,5,8),true,(95479/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(95479/1000000)⟩, ⟨areaIndex (2,5,8),false,(277139/500000)⟩, ⟨areaIndex (2,3,8),true,(41209/200000)⟩,
   ⟨areaIndex (2,4,7),true,(1858/15625)⟩, ⟨areaIndex (3,7,8),true,(117719/1000000)⟩, ⟨areaIndex (3,4,7),true,(35401/250000)⟩,
   ⟨areaIndex (3,8,9),true,(93679/1000000)⟩, ⟨areaIndex (2,4,8),true,(127081/1000000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[12, 50, 54, 2, 32, 68],⟨areaIndex (1,5,8),true,(22403/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 51, 55, 3, 13],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 52, 56, 4, 59, 54],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[40, 19, 58, 6, 13, 14],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[41, 1, 58, 11, 14, 15],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[42, 2, 59, 12, 63, 56, 34],⟨areaIndex (3,8,9),true,(24893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 53, 59, 61, 63, 13],⟨areaIndex (2,4,7),true,(27553/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 54, 60, 62, 65, 36, 1],⟨areaIndex (3,7,9),true,(101753/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 12],⟨areaIndex (2,3,5),true,(717569/1000000)⟩⟩, .regular ⟨.polynomial 26,[94, 83, 18],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[90, 10, 60],⟨areaIndex (0,3,5),true,(281479/1000000)⟩⟩, .regular ⟨.polynomial 28,[82, 75, 4],⟨areaIndex (1,2,4),true,(64753/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(64753/200000)⟩, ⟨areaIndex (0,3,5),true,(281479/1000000)⟩, ⟨areaIndex (0,2,9),true,(302991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(717569/1000000)⟩, ⟨areaIndex (3,7,9),true,(101753/1000000)⟩, ⟨areaIndex (2,4,7),true,(27553/200000)⟩,
   ⟨areaIndex (3,8,9),true,(24893/250000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩,
   ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(22403/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[79, 76, 17],⟨areaIndex (1,3,4),true,(81901/250000)⟩⟩, .regular ⟨.polynomial 30,[80, 75, 17],⟨areaIndex (1,3,8),true,(303719/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[77, 13, 11],⟨areaIndex (1,4,5),true,(416797/1000000)⟩⟩, .regular ⟨.polynomial 32,[52, 8, 70],⟨areaIndex (4,5,7),false,(162703/250000)⟩⟩,
   .regular ⟨.polynomial 33,[71, 25, 36],⟨areaIndex (2,5,9),true,(331493/1000000)⟩⟩, .regular ⟨.polynomial 2,[108, 96, 106, 103, 31],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[109, 75, 0, 6, 61],⟨areaIndex (1,2,5),true,(110493/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 77, 89, 79, 32],⟨areaIndex (1,2,3),true,(13439/100000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 3, 78, 77, 32],⟨areaIndex (2,4,9),true,(114441/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 72, 103, 79, 31],⟨areaIndex (0,3,9),true,(96267/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 73, 9, 80, 32],⟨areaIndex (1,3,9),true,(140409/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 73, 9, 14, 63],⟨areaIndex (2,3,8),true,(9309/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(9309/40000)⟩, ⟨areaIndex (1,3,9),true,(140409/1000000)⟩, ⟨areaIndex (0,3,9),true,(96267/500000)⟩,
   ⟨areaIndex (2,4,9),true,(114441/1000000)⟩, ⟨areaIndex (1,2,3),true,(13439/100000)⟩, ⟨areaIndex (1,2,5),true,(110493/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (2,5,9),true,(331493/1000000)⟩, ⟨areaIndex (4,5,7),false,(162703/250000)⟩,
   ⟨areaIndex (1,4,5),true,(416797/1000000)⟩, ⟨areaIndex (1,3,8),true,(303719/1000000)⟩, ⟨areaIndex (1,3,4),true,(81901/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[15, 75, 82, 76, 34],⟨areaIndex (3,5,9),true,(246349/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 75, 93, 79, 37],⟨areaIndex (1,5,8),true,(224809/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[49, 90, 104, 93, 22],⟨areaIndex (0,1,7),true,(2018/15625)⟩⟩, .regular ⟨.polynomial 39,[94, 20, 91, 49, 23],⟨areaIndex (1,2,7),true,(6331/62500)⟩⟩,
   .regular ⟨.polynomial 40,[108, 91, 105, 14, 23],⟨areaIndex (0,1,8),true,(176397/1000000)⟩⟩, .regular ⟨.polynomial 41,[113, 79, 109, 83, 27],⟨areaIndex (0,5,8),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 42,[110, 78, 107, 34, 25],⟨areaIndex (0,7,8),true,(46847/500000)⟩⟩, .regular ⟨.polynomial 43,[91, 105, 82, 116, 89, 109, 44],⟨areaIndex (0,3,7),true,(2981/20000)⟩⟩,
   .regular ⟨.polynomial 44,[87, 95, 85, 17, 86, 96, 73],⟨areaIndex (5,7,8),true,(23637/250000)⟩⟩, .regular ⟨.polynomial 45,[84, 5, 12, 100, 91, 97, 43],⟨areaIndex (1,7,9),true,(93831/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[102, 108, 23, 0, 123, 26, 49],⟨areaIndex (5,7,9),true,(139273/1000000)⟩⟩, .regular ⟨.polynomial 46,[115, 5, 85],⟨areaIndex (0,3,5),true,(141499/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(141499/500000)⟩, ⟨areaIndex (5,7,9),true,(139273/1000000)⟩, ⟨areaIndex (1,7,9),true,(93831/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(23637/250000)⟩, ⟨areaIndex (0,3,7),true,(2981/20000)⟩, ⟨areaIndex (0,7,8),true,(46847/500000)⟩,
   ⟨areaIndex (0,5,8),true,(48499/500000)⟩, ⟨areaIndex (0,1,8),true,(176397/1000000)⟩, ⟨areaIndex (1,2,7),true,(6331/62500)⟩,
   ⟨areaIndex (0,1,7),true,(2018/15625)⟩, ⟨areaIndex (1,5,8),true,(224809/1000000)⟩, ⟨areaIndex (3,5,9),true,(246349/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[113, 5, 84],⟨areaIndex (0,4,7),true,(139847/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 101, 30],⟨areaIndex (1,2,4),true,(332061/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[78, 24, 88],⟨areaIndex (1,5,8),false,(148363/250000)⟩⟩, .regular ⟨.polynomial 49,[94, 92, 6],⟨areaIndex (2,5,8),true,(70137/250000)⟩⟩,
   .regular ⟨.polynomial 19,[37, 88, 7],⟨areaIndex (4,5,7),true,(57463/200000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (0,1,4),false,(168099/250000)⟩⟩,
   .regular ⟨.polynomial 50,[22],⟨areaIndex (1,2,5),true,(13439/100000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(282431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[59, 111, 12, 17, 34, 114, 102],⟨areaIndex (2,7,9),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 108, 122, 16, 131, 7],⟨areaIndex (2,4,8),true,(28383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[4, 109, 123, 17, 24, 23, 97],⟨areaIndex (3,8,9),true,(113323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[91, 13, 121, 20, 129, 34, 98],⟨areaIndex (3,4,7),true,(148171/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(148171/1000000)⟩, ⟨areaIndex (3,8,9),true,(113323/1000000)⟩, ⟨areaIndex (2,4,8),true,(28383/200000)⟩,
   ⟨areaIndex (2,7,9),true,(60043/500000)⟩, ⟨areaIndex (3,4,5),false,(282431/1000000)⟩, ⟨areaIndex (1,2,5),true,(13439/100000)⟩,
   ⟨areaIndex (0,1,4),false,(168099/250000)⟩, ⟨areaIndex (4,5,7),true,(57463/200000)⟩, ⟨areaIndex (2,5,8),true,(70137/250000)⟩,
   ⟨areaIndex (1,5,8),false,(148363/250000)⟩, ⟨areaIndex (1,2,4),true,(332061/1000000)⟩, ⟨areaIndex (0,4,7),true,(139847/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[92, 14, 122, 21, 128, 34, 1],⟨areaIndex (3,7,8),true,(124219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[89, 99, 23, 35, 6, 61],⟨areaIndex (2,5,8),false,(265491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[62, 100, 10, 26, 32, 14],⟨areaIndex (0,5,8),true,(12243/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[63, 101, 11, 27, 8, 119],⟨areaIndex (1,5,8),true,(228443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[64, 102, 12, 28, 109, 104],⟨areaIndex (4,5,8),true,(49963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[90, 12, 108, 46, 63, 9],⟨areaIndex (3,4,7),false,(270037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[91, 1, 14, 8, 64, 10],⟨areaIndex (3,4,8),false,(204827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[92, 2, 15, 9, 113, 106, 30],⟨areaIndex (3,8,9),true,(23537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 23, 109, 111, 113, 10],⟨areaIndex (2,4,7),true,(18301/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 24, 110, 112, 115, 32, 1],⟨areaIndex (3,7,9),true,(62091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[42, 25, 106, 5, 109, 33, 0],⟨areaIndex (3,8,9),true,(119701/1000000)⟩⟩, .regular ⟨.polynomial 51,[121, 26],⟨areaIndex (1,3,5),true,(347199/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(347199/500000)⟩, ⟨areaIndex (3,8,9),true,(119701/1000000)⟩, ⟨areaIndex (3,7,9),true,(62091/500000)⟩,
   ⟨areaIndex (2,4,7),true,(18301/125000)⟩, ⟨areaIndex (3,8,9),true,(23537/200000)⟩, ⟨areaIndex (3,4,8),false,(204827/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(270037/1000000)⟩, ⟨areaIndex (4,5,8),true,(49963/500000)⟩, ⟨areaIndex (1,5,8),true,(228443/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(12243/125000)⟩, ⟨areaIndex (2,5,8),false,(265491/500000)⟩, ⟨areaIndex (3,7,8),true,(124219/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[113, 11],⟨areaIndex (2,3,5),true,(724069/1000000)⟩⟩, .regular ⟨.polynomial 26,[146, 135, 16],⟨areaIndex (0,2,9),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 27,[142, 11, 112],⟨areaIndex (0,3,5),true,(35493/125000)⟩⟩, .regular ⟨.polynomial 28,[35, 127, 6],⟨areaIndex (1,2,4),true,(10647/31250)⟩⟩,
   .regular ⟨.polynomial 29,[131, 128, 16],⟨areaIndex (1,3,4),true,(334171/1000000)⟩⟩, .regular ⟨.polynomial 30,[132, 127, 16],⟨areaIndex (1,3,8),true,(310219/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[129, 14, 13],⟨areaIndex (1,4,5),true,(421369/1000000)⟩⟩, .regular ⟨.polynomial 32,[104, 10, 122],⟨areaIndex (4,5,7),false,(642169/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[123, 23, 33],⟨areaIndex (2,5,9),true,(352359/1000000)⟩⟩, .regular ⟨.polynomial 2,[160, 148, 158, 155, 27],⟨areaIndex (0,2,5),true,(108851/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 128, 140, 130, 83],⟨areaIndex (1,2,3),true,(69769/500000)⟩⟩, .regular ⟨.polynomial 35,[131, 2, 129, 128, 83],⟨areaIndex (2,4,9),true,(23433/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(23433/200000)⟩, ⟨areaIndex (1,2,3),true,(69769/500000)⟩, ⟨areaIndex (0,2,5),true,(108851/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(352359/1000000)⟩, ⟨areaIndex (4,5,7),false,(642169/1000000)⟩, ⟨areaIndex (1,4,5),true,(421369/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(310219/1000000)⟩, ⟨areaIndex (1,3,4),true,(334171/1000000)⟩, ⟨areaIndex (1,2,4),true,(10647/31250)⟩,
   ⟨areaIndex (0,3,5),true,(35493/125000)⟩, ⟨areaIndex (0,2,9),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(724069/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 52,[11, 125, 48, 127, 22],⟨areaIndex (2,3,7),true,(167579/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 123, 7, 12, 113],⟨areaIndex (2,3,8),true,(47991/200000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 125, 132, 126, 84],⟨areaIndex (3,5,9),true,(62081/250000)⟩⟩, .regular ⟨.polynomial 53,[5, 125, 12, 35, 87],⟨areaIndex (0,5,8),true,(98989/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 126, 16, 36, 88],⟨areaIndex (1,5,8),true,(114283/500000)⟩⟩, .regular ⟨.polynomial 38,[45, 141, 40, 144, 23],⟨areaIndex (0,1,7),true,(73829/500000)⟩⟩,
   .regular ⟨.polynomial 39,[145, 21, 142, 5, 24],⟨areaIndex (1,2,7),true,(13517/125000)⟩⟩, .regular ⟨.polynomial 40,[159, 142, 156, 13, 24],⟨areaIndex (0,1,8),true,(91539/500000)⟩⟩,
   .regular ⟨.polynomial 42,[160, 128, 157, 31, 25],⟨areaIndex (0,7,8),true,(49313/500000)⟩⟩, .regular ⟨.polynomial 43,[141, 155, 132, 166, 139, 44, 94],⟨areaIndex (0,3,7),true,(149261/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[137, 145, 135, 15, 42, 146, 123],⟨areaIndex (5,7,8),true,(95281/1000000)⟩⟩, .regular ⟨.polynomial 45,[134, 4, 11, 150, 141, 147, 93],⟨areaIndex (1,7,9),true,(48369/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(48369/500000)⟩, ⟨areaIndex (5,7,8),true,(95281/1000000)⟩, ⟨areaIndex (0,3,7),true,(149261/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(49313/500000)⟩, ⟨areaIndex (0,1,8),true,(91539/500000)⟩, ⟨areaIndex (1,2,7),true,(13517/125000)⟩,
   ⟨areaIndex (0,1,7),true,(73829/500000)⟩, ⟨areaIndex (1,5,8),true,(114283/500000)⟩, ⟨areaIndex (0,5,8),true,(98989/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(62081/250000)⟩, ⟨areaIndex (2,3,8),true,(47991/200000)⟩, ⟨areaIndex (2,3,7),true,(167579/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[24, 137, 134, 5, 18, 139, 45],⟨areaIndex (2,3,7),true,(174379/1000000)⟩⟩, .regular ⟨.polynomial 15,[25, 159, 22, 1, 174, 27, 100],⟨areaIndex (5,7,9),true,(143683/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[166, 10, 136],⟨areaIndex (0,3,5),true,(284989/1000000)⟩⟩, .regular ⟨.polynomial 47,[164, 6, 135],⟨areaIndex (0,4,7),true,(142313/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 152, 31],⟨areaIndex (1,2,4),true,(43443/125000)⟩⟩, .regular ⟨.polynomial 54,[10, 151, 142],⟨areaIndex (1,2,8),true,(36767/125000)⟩⟩,
   .regular ⟨.polynomial 48,[130, 24, 140],⟨areaIndex (1,5,8),false,(73369/125000)⟩⟩, .regular ⟨.polynomial 49,[146, 144, 8],⟨areaIndex (2,5,8),true,(281281/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 140, 9],⟨areaIndex (4,5,7),true,(288207/1000000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (0,1,4),false,(665829/1000000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 44] ⟨areaIndex (1,2,5),true,(70733/500000)⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(275931/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(275931/1000000)⟩, ⟨areaIndex (1,2,5),true,(70733/500000)⟩, ⟨areaIndex (0,1,4),false,(665829/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288207/1000000)⟩, ⟨areaIndex (2,5,8),true,(281281/1000000)⟩, ⟨areaIndex (1,5,8),false,(73369/125000)⟩,
   ⟨areaIndex (1,2,8),true,(36767/125000)⟩, ⟨areaIndex (1,2,4),true,(43443/125000)⟩, ⟨areaIndex (0,4,7),true,(142313/500000)⟩,
   ⟨areaIndex (0,3,5),true,(284989/1000000)⟩, ⟨areaIndex (5,7,9),true,(143683/1000000)⟩, ⟨areaIndex (2,3,7),true,(174379/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[111, 163, 14, 18, 34, 166, 154],⟨areaIndex (2,7,9),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 160, 174, 17, 183, 8],⟨areaIndex (2,4,8),true,(72739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[142, 14, 172, 20, 180, 33, 149],⟨areaIndex (3,4,7),true,(149789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[143, 15, 173, 21, 179, 33, 40],⟨areaIndex (3,7,8),true,(3173/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[140, 150, 23, 34, 5, 112],⟨areaIndex (2,5,8),false,(524363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[113, 151, 9, 27, 31, 14],⟨areaIndex (0,5,8),true,(49771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[114, 152, 10, 28, 7, 42],⟨areaIndex (1,5,8),true,(229853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[115, 153, 11, 29, 113, 7],⟨areaIndex (3,4,8),false,(50787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[116, 154, 12, 30, 161, 156],⟨areaIndex (4,5,8),true,(100001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[142, 12, 160, 48, 115, 9],⟨areaIndex (3,4,7),false,(134363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 23, 159, 161, 163, 8],⟨areaIndex (2,4,7),true,(18611/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 24, 160, 162, 165, 32, 48],⟨areaIndex (3,7,9),true,(125283/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125283/1000000)⟩, ⟨areaIndex (2,4,7),true,(18611/125000)⟩, ⟨areaIndex (3,4,7),false,(134363/500000)⟩,
   ⟨areaIndex (4,5,8),true,(100001/1000000)⟩, ⟨areaIndex (3,4,8),false,(50787/250000)⟩, ⟨areaIndex (1,5,8),true,(229853/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49771/500000)⟩, ⟨areaIndex (2,5,8),false,(524363/1000000)⟩, ⟨areaIndex (3,7,8),true,(3173/25000)⟩,
   ⟨areaIndex (3,4,7),true,(149789/1000000)⟩, ⟨areaIndex (2,4,8),true,(72739/500000)⟩, ⟨areaIndex (2,7,9),true,(24097/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[40, 25, 156, 3, 159, 33, 0],⟨areaIndex (3,8,9),true,(120521/1000000)⟩⟩, .regular ⟨.polynomial 51,[171, 26],⟨areaIndex (1,3,5),true,(695131/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[163, 10],⟨areaIndex (2,3,5),true,(72677/100000)⟩⟩, .regular ⟨.polynomial 26,[196, 185, 14],⟨areaIndex (0,2,9),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 27,[192, 10, 162],⟨areaIndex (0,3,5),true,(142771/500000)⟩⟩, .regular ⟨.polynomial 28,[34, 177, 6],⟨areaIndex (1,2,4),true,(43753/125000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 178, 15],⟨areaIndex (1,3,4),true,(335789/1000000)⟩⟩, .regular ⟨.polynomial 30,[182, 177, 15],⟨areaIndex (1,3,8),true,(7823/25000)⟩⟩,
   .regular ⟨.polynomial 31,[179, 13, 11],⟨areaIndex (1,4,5),true,(211427/500000)⟩⟩, .regular ⟨.polynomial 32,[154, 10, 172],⟨areaIndex (4,5,7),false,(639689/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[173, 21, 32],⟨areaIndex (2,5,9),true,(22323/62500)⟩⟩, .regular ⟨.polynomial 2,[210, 198, 208, 205, 25],⟨areaIndex (0,2,5),true,(27481/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(27481/250000)⟩, ⟨areaIndex (2,5,9),true,(22323/62500)⟩, ⟨areaIndex (4,5,7),false,(639689/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(211427/500000)⟩, ⟨areaIndex (1,3,8),true,(7823/25000)⟩, ⟨areaIndex (1,3,4),true,(335789/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(43753/125000)⟩, ⟨areaIndex (0,3,5),true,(142771/500000)⟩, ⟨areaIndex (0,2,9),true,(61297/200000)⟩,
   ⟨areaIndex (2,3,5),true,(72677/100000)⟩, ⟨areaIndex (1,3,5),true,(695131/1000000)⟩, ⟨areaIndex (3,8,9),true,(120521/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[6, 178, 190, 180, 133],⟨areaIndex (1,2,3),true,(142371/1000000)⟩⟩, .regular ⟨.polynomial 35,[181, 2, 179, 178, 133],⟨areaIndex (2,4,9),true,(117793/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 172, 6, 11, 162],⟨areaIndex (2,3,8),true,(4861/20000)⟩⟩, .regular ⟨.polynomial 6,[12, 174, 181, 175, 133],⟨areaIndex (3,5,9),true,(49829/200000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 174, 11, 32, 136],⟨areaIndex (0,5,8),true,(6239/62500)⟩⟩, .regular ⟨.polynomial 9,[30, 175, 15, 33, 137],⟨areaIndex (1,5,8),true,(230081/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 190, 38, 193, 20],⟨areaIndex (0,1,7),true,(75079/500000)⟩⟩, .regular ⟨.polynomial 39,[194, 20, 191, 42, 21],⟨areaIndex (1,2,7),true,(179/1600)⟩⟩,
   .regular ⟨.polynomial 40,[208, 191, 205, 12, 24],⟨areaIndex (0,1,8),true,(185827/1000000)⟩⟩, .regular ⟨.polynomial 42,[209, 177, 206, 29, 25],⟨areaIndex (0,7,8),true,(50339/500000)⟩⟩,
   .regular ⟨.polynomial 43,[190, 204, 181, 215, 188, 42, 143],⟨areaIndex (0,3,7),true,(150759/1000000)⟩⟩, .regular ⟨.polynomial 44,[186, 194, 184, 14, 39, 195, 172],⟨areaIndex (5,7,8),true,(95547/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95547/1000000)⟩, ⟨areaIndex (0,3,7),true,(150759/1000000)⟩, ⟨areaIndex (0,7,8),true,(50339/500000)⟩,
   ⟨areaIndex (0,1,8),true,(185827/1000000)⟩, ⟨areaIndex (1,2,7),true,(179/1600)⟩, ⟨areaIndex (0,1,7),true,(75079/500000)⟩,
   ⟨areaIndex (1,5,8),true,(230081/1000000)⟩, ⟨areaIndex (0,5,8),true,(6239/62500)⟩, ⟨areaIndex (3,5,9),true,(49829/200000)⟩,
   ⟨areaIndex (2,3,8),true,(4861/20000)⟩, ⟨areaIndex (2,4,9),true,(117793/1000000)⟩, ⟨areaIndex (1,2,3),true,(142371/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[183, 4, 10, 199, 190, 196, 142],⟨areaIndex (1,7,9),true,(19613/200000)⟩⟩, .regular ⟨.polynomial 13,[23, 186, 183, 5, 17, 188, 42],⟨areaIndex (2,3,7),true,(177447/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 208, 21, 1, 223, 26, 149],⟨areaIndex (5,7,9),true,(7233/50000)⟩⟩, .regular ⟨.polynomial 46,[215, 10, 185],⟨areaIndex (0,3,5),true,(4466/15625)⟩⟩,
   .regular ⟨.polynomial 47,[213, 6, 184],⟨areaIndex (0,4,7),true,(143339/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 201, 30],⟨areaIndex (1,2,4),true,(353763/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 200, 191],⟨areaIndex (1,2,8),true,(2383/8000)⟩⟩, .regular ⟨.polynomial 48,[179, 23, 189],⟨areaIndex (1,5,8),false,(584251/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[195, 193, 8],⟨areaIndex (2,5,8),true,(281547/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 189, 9],⟨areaIndex (4,5,7),true,(72137/250000)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (0,1,4),false,(664211/1000000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 42] ⟨areaIndex (1,2,5),true,(18149/125000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(18149/125000)⟩, ⟨areaIndex (0,1,4),false,(664211/1000000)⟩, ⟨areaIndex (4,5,7),true,(72137/250000)⟩,
   ⟨areaIndex (2,5,8),true,(281547/1000000)⟩, ⟨areaIndex (1,5,8),false,(584251/1000000)⟩, ⟨areaIndex (1,2,8),true,(2383/8000)⟩,
   ⟨areaIndex (1,2,4),true,(353763/1000000)⟩, ⟨areaIndex (0,4,7),true,(143339/500000)⟩, ⟨areaIndex (0,3,5),true,(4466/15625)⟩,
   ⟨areaIndex (5,7,9),true,(7233/50000)⟩, ⟨areaIndex (2,3,7),true,(177447/1000000)⟩, ⟨areaIndex (1,7,9),true,(19613/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(27323/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[160, 212, 14, 18, 33, 215, 203],⟨areaIndex (2,7,9),true,(15067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 209, 223, 17, 232, 8],⟨areaIndex (2,4,8),true,(146703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[191, 14, 221, 20, 229, 32, 198],⟨areaIndex (3,4,7),true,(150347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[192, 15, 222, 21, 228, 32, 39],⟨areaIndex (3,7,8),true,(127539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[189, 199, 23, 33, 5, 161],⟨areaIndex (2,5,8),false,(521539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[162, 200, 9, 27, 30, 14],⟨areaIndex (0,5,8),true,(19999/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[163, 201, 10, 28, 7, 41],⟨areaIndex (1,5,8),true,(115333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[164, 202, 11, 29, 162, 7],⟨areaIndex (3,4,8),false,(25279/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[165, 203, 12, 30, 210, 205],⟨areaIndex (4,5,8),true,(25007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[191, 12, 209, 47, 164, 9],⟨areaIndex (3,4,7),false,(53637/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 23, 208, 210, 212, 8],⟨areaIndex (2,4,7),true,(18739/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(18739/125000)⟩, ⟨areaIndex (3,4,7),false,(53637/200000)⟩, ⟨areaIndex (4,5,8),true,(25007/250000)⟩,
   ⟨areaIndex (3,4,8),false,(25279/125000)⟩, ⟨areaIndex (1,5,8),true,(115333/500000)⟩, ⟨areaIndex (0,5,8),true,(19999/200000)⟩,
   ⟨areaIndex (2,5,8),false,(521539/1000000)⟩, ⟨areaIndex (3,7,8),true,(127539/1000000)⟩, ⟨areaIndex (3,4,7),true,(150347/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146703/1000000)⟩, ⟨areaIndex (2,7,9),true,(15067/125000)⟩, ⟨areaIndex (3,4,5),false,(27323/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 24, 209, 211, 214, 32, 47],⟨areaIndex (3,7,9),true,(125751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[39, 25, 205, 3, 208, 33, 0],⟨areaIndex (3,8,9),true,(60411/500000)⟩⟩,
   .regular ⟨.polynomial 51,[220, 26],⟨areaIndex (1,3,5),true,(695397/1000000)⟩⟩, .regular ⟨.polynomial 25,[212, 10],⟨areaIndex (2,3,5),true,(727389/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[245, 234, 14],⟨areaIndex (0,2,9),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 27,[241, 10, 211],⟨areaIndex (0,3,5),true,(57199/200000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 226, 6],⟨areaIndex (1,2,4),true,(354787/1000000)⟩⟩, .regular ⟨.polynomial 29,[230, 227, 15],⟨areaIndex (1,3,4),true,(336347/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[231, 226, 15],⟨areaIndex (1,3,8),true,(313539/1000000)⟩⟩, .regular ⟨.polynomial 31,[228, 13, 11],⟨areaIndex (1,4,5),true,(211847/500000)⟩⟩,
   .regular ⟨.polynomial 32,[203, 10, 221],⟨areaIndex (4,5,7),false,(127733/200000)⟩⟩, .regular ⟨.polynomial 33,[222, 21, 32],⟨areaIndex (2,5,9),true,(89549/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(89549/250000)⟩, ⟨areaIndex (4,5,7),false,(127733/200000)⟩, ⟨areaIndex (1,4,5),true,(211847/500000)⟩,
   ⟨areaIndex (1,3,8),true,(313539/1000000)⟩, ⟨areaIndex (1,3,4),true,(336347/1000000)⟩, ⟨areaIndex (1,2,4),true,(354787/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(57199/200000)⟩, ⟨areaIndex (0,2,9),true,(38317/125000)⟩, ⟨areaIndex (2,3,5),true,(727389/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695397/1000000)⟩, ⟨areaIndex (3,8,9),true,(60411/500000)⟩, ⟨areaIndex (3,7,9),true,(125751/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[5, 226, 238, 228, 181],⟨areaIndex (1,2,3),true,(71909/500000)⟩⟩, .regular ⟨.polynomial 35,[229, 1, 227, 226, 181],⟨areaIndex (2,4,9),true,(117927/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 220, 5, 10, 210],⟨areaIndex (2,3,8),true,(60959/250000)⟩⟩, .regular ⟨.polynomial 6,[11, 222, 229, 223, 181],⟨areaIndex (3,5,9),true,(249333/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[261, 12, 10, 28, 212],⟨areaIndex (0,2,5),true,(22051/200000)⟩⟩, .regular ⟨.polynomial 53,[0, 223, 11, 32, 185],⟨areaIndex (0,5,8),true,(50041/500000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 224, 15, 33, 186],⟨areaIndex (1,5,8),true,(230749/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 239, 38, 242, 20],⟨areaIndex (0,1,7),true,(37923/250000)⟩⟩,
   .regular ⟨.polynomial 39,[243, 20, 240, 42, 21],⟨areaIndex (1,2,7),true,(1419/12500)⟩⟩, .regular ⟨.polynomial 40,[257, 240, 254, 12, 24],⟨areaIndex (0,1,8),true,(93477/500000)⟩⟩,
   .regular ⟨.polynomial 42,[258, 226, 255, 29, 25],⟨areaIndex (0,7,8),true,(50709/500000)⟩⟩, .regular ⟨.polynomial 43,[239, 253, 230, 264, 237, 42, 192],⟨areaIndex (0,3,7),true,(151383/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(151383/1000000)⟩, ⟨areaIndex (0,7,8),true,(50709/500000)⟩, ⟨areaIndex (0,1,8),true,(93477/500000)⟩,
   ⟨areaIndex (1,2,7),true,(1419/12500)⟩, ⟨areaIndex (0,1,7),true,(37923/250000)⟩, ⟨areaIndex (1,5,8),true,(230749/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(50041/500000)⟩, ⟨areaIndex (0,2,5),true,(22051/200000)⟩, ⟨areaIndex (3,5,9),true,(249333/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(60959/250000)⟩, ⟨areaIndex (2,4,9),true,(117927/1000000)⟩, ⟨areaIndex (1,2,3),true,(71909/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[235, 243, 233, 14, 39, 244, 221],⟨areaIndex (5,7,8),true,(299/3125)⟩⟩, .regular ⟨.polynomial 45,[232, 4, 11, 248, 239, 245, 191],⟨areaIndex (1,7,9),true,(49303/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 235, 232, 5, 17, 237, 42],⟨areaIndex (2,3,7),true,(17867/100000)⟩⟩, .regular ⟨.polynomial 15,[24, 257, 21, 1, 272, 26, 198],⟨areaIndex (5,7,9),true,(145031/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[264, 10, 234],⟨areaIndex (0,3,5),true,(143041/500000)⟩⟩, .regular ⟨.polynomial 47,[262, 6, 233],⟨areaIndex (0,4,7),true,(143709/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 250, 30],⟨areaIndex (1,2,4),true,(22277/62500)⟩⟩, .regular ⟨.polynomial 54,[10, 249, 240],⟨areaIndex (1,2,8),true,(936/3125)⟩⟩,
   .regular ⟨.polynomial 48,[228, 23, 238],⟨areaIndex (1,5,8),false,(36477/62500)⟩⟩, .regular ⟨.polynomial 49,[244, 242, 8],⟨areaIndex (2,5,8),true,(3521/12500)⟩⟩,
   .regular ⟨.polynomial 19,[36, 238, 9],⟨areaIndex (4,5,7),true,(72177/250000)⟩⟩, .regular ⟨.polynomial 21,[27],⟨areaIndex (0,1,4),false,(663653/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(663653/1000000)⟩, ⟨areaIndex (4,5,7),true,(72177/250000)⟩, ⟨areaIndex (2,5,8),true,(3521/12500)⟩,
   ⟨areaIndex (1,5,8),false,(36477/62500)⟩, ⟨areaIndex (1,2,8),true,(936/3125)⟩, ⟨areaIndex (1,2,4),true,(22277/62500)⟩,
   ⟨areaIndex (0,4,7),true,(143709/500000)⟩, ⟨areaIndex (0,3,5),true,(143041/500000)⟩, ⟨areaIndex (5,7,9),true,(145031/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(17867/100000)⟩, ⟨areaIndex (1,7,9),true,(49303/500000)⟩, ⟨areaIndex (5,7,8),true,(299/3125)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 42] ⟨areaIndex (1,2,5),true,(7341/50000)⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(272611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[209, 261, 14, 18, 33, 264, 252],⟨areaIndex (2,7,9),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 258, 272, 17, 281, 8],⟨areaIndex (2,4,8),true,(92/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[240, 14, 270, 20, 278, 32, 247],⟨areaIndex (3,4,7),true,(75281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[241, 15, 271, 21, 277, 32, 39],⟨areaIndex (3,7,8),true,(1996/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[238, 248, 23, 33, 5, 210],⟨areaIndex (2,5,8),false,(520819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[211, 249, 9, 28, 26, 14],⟨areaIndex (0,5,8),true,(100151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[212, 250, 10, 29, 7, 41],⟨areaIndex (1,5,8),true,(115509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[213, 251, 11, 30, 211, 7],⟨areaIndex (3,4,8),false,(25249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[214, 252, 12, 31, 259, 254],⟨areaIndex (4,5,8),true,(50021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[240, 12, 258, 47, 213, 9],⟨areaIndex (3,4,7),false,(134021/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(134021/500000)⟩, ⟨areaIndex (4,5,8),true,(50021/500000)⟩, ⟨areaIndex (3,4,8),false,(25249/125000)⟩,
   ⟨areaIndex (1,5,8),true,(115509/500000)⟩, ⟨areaIndex (0,5,8),true,(100151/1000000)⟩, ⟨areaIndex (2,5,8),false,(520819/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1996/15625)⟩, ⟨areaIndex (3,4,7),true,(75281/500000)⟩, ⟨areaIndex (2,4,8),true,(92/625)⟩,
   ⟨areaIndex (2,7,9),true,(120543/1000000)⟩, ⟨areaIndex (3,4,5),false,(272611/1000000)⟩, ⟨areaIndex (1,2,5),true,(7341/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 23, 257, 259, 261, 8],⟨areaIndex (2,4,7),true,(2347/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 24, 258, 260, 263, 33, 47],⟨areaIndex (3,7,9),true,(125883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[39, 25, 254, 3, 257, 34, 0],⟨areaIndex (3,8,9),true,(24183/200000)⟩⟩, .regular ⟨.polynomial 51,[269, 26],⟨areaIndex (1,3,5),true,(69553/100000)⟩⟩,
   .regular ⟨.polynomial 25,[261, 10],⟨areaIndex (2,3,5),true,(363797/500000)⟩⟩, .regular ⟨.polynomial 26,[294, 283, 14],⟨areaIndex (0,2,9),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[290, 10, 260],⟨areaIndex (0,3,5),true,(286151/1000000)⟩⟩, .regular ⟨.polynomial 28,[34, 275, 6],⟨areaIndex (1,2,4),true,(44591/125000)⟩⟩,
   .regular ⟨.polynomial 29,[279, 276, 15],⟨areaIndex (1,3,4),true,(168281/500000)⟩⟩, .regular ⟨.polynomial 30,[280, 275, 15],⟨areaIndex (1,3,8),true,(19609/62500)⟩⟩,
   .regular ⟨.polynomial 31,[277, 13, 11],⟨areaIndex (1,4,5),true,(21203/50000)⟩⟩, .regular ⟨.polynomial 32,[252, 10, 270],⟨areaIndex (4,5,7),false,(638369/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(638369/1000000)⟩, ⟨areaIndex (1,4,5),true,(21203/50000)⟩, ⟨areaIndex (1,3,8),true,(19609/62500)⟩,
   ⟨areaIndex (1,3,4),true,(168281/500000)⟩, ⟨areaIndex (1,2,4),true,(44591/125000)⟩, ⟨areaIndex (0,3,5),true,(286151/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(306543/1000000)⟩, ⟨areaIndex (2,3,5),true,(363797/500000)⟩, ⟨areaIndex (1,3,5),true,(69553/100000)⟩,
   ⟨areaIndex (3,8,9),true,(24183/200000)⟩, ⟨areaIndex (3,7,9),true,(125883/1000000)⟩, ⟨areaIndex (2,4,7),true,(2347/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[271, 21, 32],⟨areaIndex (2,5,9),true,(179287/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 275, 287, 277, 230],⟨areaIndex (1,2,3),true,(18051/125000)⟩⟩,
   .regular ⟨.polynomial 35,[278, 1, 276, 275, 230],⟨areaIndex (2,4,9),true,(117977/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 269, 5, 10, 259],⟨areaIndex (2,3,8),true,(244107/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 271, 278, 272, 230],⟨areaIndex (3,5,9),true,(62349/250000)⟩⟩, .regular ⟨.polynomial 8,[310, 12, 10, 28, 261],⟨areaIndex (0,2,5),true,(110767/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 272, 11, 32, 234],⟨areaIndex (0,5,8),true,(4009/40000)⟩⟩, .regular ⟨.polynomial 9,[30, 273, 15, 33, 235],⟨areaIndex (1,5,8),true,(231059/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 288, 38, 291, 20],⟨areaIndex (0,1,7),true,(76123/500000)⟩⟩, .regular ⟨.polynomial 39,[292, 20, 289, 42, 21],⟨areaIndex (1,2,7),true,(114107/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[306, 289, 303, 12, 24],⟨areaIndex (0,1,8),true,(18727/100000)⟩⟩, .regular ⟨.polynomial 42,[307, 275, 304, 29, 25],⟨areaIndex (0,7,8),true,(101633/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(101633/1000000)⟩, ⟨areaIndex (0,1,8),true,(18727/100000)⟩, ⟨areaIndex (1,2,7),true,(114107/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(76123/500000)⟩, ⟨areaIndex (1,5,8),true,(231059/1000000)⟩, ⟨areaIndex (0,5,8),true,(4009/40000)⟩,
   ⟨areaIndex (0,2,5),true,(110767/1000000)⟩, ⟨areaIndex (3,5,9),true,(62349/250000)⟩, ⟨areaIndex (2,3,8),true,(244107/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(117977/1000000)⟩, ⟨areaIndex (1,2,3),true,(18051/125000)⟩, ⟨areaIndex (2,5,9),true,(179287/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 43,[288, 302, 279, 313, 286, 42, 241],⟨areaIndex (0,3,7),true,(18951/125000)⟩⟩, .regular ⟨.polynomial 44,[284, 292, 282, 14, 39, 293, 270],⟨areaIndex (5,7,8),true,(95739/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[281, 4, 11, 297, 288, 294, 240],⟨areaIndex (1,7,9),true,(247/2500)⟩⟩, .regular ⟨.polynomial 13,[23, 284, 281, 5, 17, 286, 42],⟨areaIndex (2,3,7),true,(179007/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 306, 21, 1, 321, 26, 247],⟨areaIndex (5,7,9),true,(145163/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 4, 300],⟨areaIndex (0,1,3),true,(198427/500000)⟩⟩,
   .regular ⟨.polynomial 46,[314, 11, 284],⟨areaIndex (0,3,5),true,(11449/40000)⟩⟩, .regular ⟨.polynomial 47,[312, 7, 283],⟨areaIndex (0,4,7),true,(287633/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 300, 31],⟨areaIndex (1,2,4),true,(71463/200000)⟩⟩, .regular ⟨.polynomial 54,[11, 299, 290],⟨areaIndex (1,2,8),true,(300107/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[278, 24, 288],⟨areaIndex (1,5,8),false,(583427/1000000)⟩⟩, .regular ⟨.polynomial 49,[294, 292, 9],⟨areaIndex (2,5,8),true,(281739/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(281739/1000000)⟩, ⟨areaIndex (1,5,8),false,(583427/1000000)⟩, ⟨areaIndex (1,2,8),true,(300107/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(71463/200000)⟩, ⟨areaIndex (0,4,7),true,(287633/1000000)⟩, ⟨areaIndex (0,3,5),true,(11449/40000)⟩,
   ⟨areaIndex (0,1,3),true,(198427/500000)⟩, ⟨areaIndex (5,7,9),true,(145163/1000000)⟩, ⟨areaIndex (2,3,7),true,(179007/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(247/2500)⟩, ⟨areaIndex (5,7,8),true,(95739/1000000)⟩, ⟨areaIndex (0,3,7),true,(18951/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 21,[27],⟨areaIndex (0,1,4),false,(331719/500000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [3, 42] ⟨areaIndex (1,2,5),true,(147319/1000000)⟩,
   .regular ⟨.polynomial 23,[33],⟨areaIndex (3,4,5),false,(136203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[258, 310, 14, 18, 33, 313, 301],⟨areaIndex (2,7,9),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 307, 321, 17, 330, 7],⟨areaIndex (2,4,8),true,(36843/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[289, 14, 319, 20, 327, 32, 296],⟨areaIndex (3,4,7),true,(1883/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[290, 15, 320, 21, 326, 32, 39],⟨areaIndex (3,7,8),true,(31953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[289, 3, 321, 332, 12, 38, 26],⟨areaIndex (3,5,7),true,(159937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[288, 298, 24, 34, 6, 260],⟨areaIndex (2,5,8),false,(104117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[261, 1, 304, 17, 259, 6],⟨areaIndex (3,4,7),false,(133997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[262, 300, 10, 30, 341, 16, 339],⟨areaIndex (0,1,8),true,(37477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[263, 301, 11, 31, 29, 16],⟨areaIndex (0,5,8),true,(50133/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(50133/500000)⟩, ⟨areaIndex (0,1,8),true,(37477/200000)⟩, ⟨areaIndex (3,4,7),false,(133997/500000)⟩,
   ⟨areaIndex (2,5,8),false,(104117/200000)⟩, ⟨areaIndex (3,5,7),true,(159937/500000)⟩, ⟨areaIndex (3,7,8),true,(31953/250000)⟩,
   ⟨areaIndex (3,4,7),true,(1883/12500)⟩, ⟨areaIndex (2,4,8),true,(36843/250000)⟩, ⟨areaIndex (2,7,9),true,(3767/31250)⟩,
   ⟨areaIndex (3,4,5),false,(136203/500000)⟩, ⟨areaIndex (1,2,5),true,(147319/1000000)⟩, ⟨areaIndex (0,1,4),false,(331719/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[264, 302, 12, 32, 10, 44],⟨areaIndex (1,5,8),true,(57789/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[265, 303, 13, 33, 263, 10],⟨areaIndex (3,4,8),false,(201907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[266, 304, 14, 34, 311, 306],⟨areaIndex (4,5,8),true,(6253/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 25, 308, 310, 312, 10],⟨areaIndex (2,4,7),true,(150307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 26, 309, 311, 314, 35, 49],⟨areaIndex (3,7,9),true,(62963/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[41, 27, 305, 2, 308, 36, 0],⟨areaIndex (3,8,9),true,(7559/62500)⟩⟩,
   .regular ⟨.polynomial 51,[320, 28],⟨areaIndex (1,3,5),true,(695589/1000000)⟩⟩, .regular ⟨.polynomial 25,[312, 12],⟨areaIndex (2,3,5),true,(363831/500000)⟩⟩,
   .regular ⟨.polynomial 27,[340, 8, 310],⟨areaIndex (0,3,5),true,(143133/500000)⟩⟩, .regular ⟨.polynomial 28,[35, 325, 5],⟨areaIndex (1,2,4),true,(178707/500000)⟩⟩,
   .regular ⟨.polynomial 29,[329, 326, 16],⟨areaIndex (1,3,4),true,(1052/3125)⟩⟩, .regular ⟨.polynomial 30,[330, 325, 16],⟨areaIndex (1,3,8),true,(78453/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(78453/250000)⟩, ⟨areaIndex (1,3,4),true,(1052/3125)⟩, ⟨areaIndex (1,2,4),true,(178707/500000)⟩,
   ⟨areaIndex (0,3,5),true,(143133/500000)⟩, ⟨areaIndex (2,3,5),true,(363831/500000)⟩, ⟨areaIndex (1,3,5),true,(695589/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(7559/62500)⟩, ⟨areaIndex (3,7,9),true,(62963/500000)⟩, ⟨areaIndex (2,4,7),true,(150307/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6253/62500)⟩, ⟨areaIndex (3,4,8),false,(201907/1000000)⟩, ⟨areaIndex (1,5,8),true,(57789/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[327, 11, 9],⟨areaIndex (1,4,5),true,(106051/250000)⟩⟩, .regular ⟨.polynomial 32,[302, 9, 320],⟨areaIndex (4,5,7),false,(63827/100000)⟩⟩,
   .regular ⟨.polynomial 33,[321, 22, 33],⟨areaIndex (2,5,9),true,(358707/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 325, 337, 327, 280],⟨areaIndex (1,2,3),true,(144617/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[328, 1, 326, 325, 280],⟨areaIndex (2,4,9),true,(58997/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 319, 5, 9, 309],⟨areaIndex (2,3,8),true,(122099/500000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 321, 328, 322, 280],⟨areaIndex (3,5,9),true,(31177/125000)⟩⟩, .regular ⟨.polynomial 8,[360, 11, 10, 29, 311],⟨areaIndex (0,2,5),true,(22187/200000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 322, 11, 32, 284],⟨areaIndex (0,5,8),true,(12537/125000)⟩⟩, .regular ⟨.polynomial 9,[31, 323, 14, 33, 285],⟨areaIndex (1,5,8),true,(115587/500000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 338, 38, 341, 24],⟨areaIndex (0,1,7),true,(76213/500000)⟩⟩, .regular ⟨.polynomial 39,[342, 19, 339, 43, 25],⟨areaIndex (1,2,7),true,(114279/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114279/1000000)⟩, ⟨areaIndex (0,1,7),true,(76213/500000)⟩, ⟨areaIndex (1,5,8),true,(115587/500000)⟩,
   ⟨areaIndex (0,5,8),true,(12537/125000)⟩, ⟨areaIndex (0,2,5),true,(22187/200000)⟩, ⟨areaIndex (3,5,9),true,(31177/125000)⟩,
   ⟨areaIndex (2,3,8),true,(122099/500000)⟩, ⟨areaIndex (2,4,9),true,(58997/500000)⟩, ⟨areaIndex (1,2,3),true,(144617/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(358707/1000000)⟩, ⟨areaIndex (4,5,7),false,(63827/100000)⟩, ⟨areaIndex (1,4,5),true,(106051/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[356, 324, 353, 29, 22],⟨areaIndex (0,7,8),true,(101707/1000000)⟩⟩, .regular ⟨.polynomial 43,[337, 351, 328, 362, 335, 41, 290],⟨areaIndex (0,3,7),true,(151673/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[333, 341, 331, 13, 38, 342, 319],⟨areaIndex (5,7,8),true,(23941/250000)⟩⟩, .regular ⟨.polynomial 45,[330, 3, 10, 346, 337, 343, 289],⟨areaIndex (1,7,9),true,(98857/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 333, 330, 4, 16, 335, 41],⟨areaIndex (2,3,7),true,(179117/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 355, 20, 1, 370, 24, 296],⟨areaIndex (5,7,9),true,(29043/200000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 4, 349],⟨areaIndex (0,1,3),true,(397099/1000000)⟩⟩, .regular ⟨.polynomial 46,[363, 10, 333],⟨areaIndex (0,3,5),true,(35787/125000)⟩⟩,
   .regular ⟨.polynomial 47,[361, 7, 332],⟨areaIndex (0,4,7),true,(287707/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 349, 29],⟨areaIndex (1,2,4),true,(178793/500000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 348, 339],⟨areaIndex (1,2,8),true,(300279/1000000)⟩⟩, .regular ⟨.polynomial 48,[327, 23, 337],⟨areaIndex (1,5,8),false,(583359/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(583359/1000000)⟩, ⟨areaIndex (1,2,8),true,(300279/1000000)⟩, ⟨areaIndex (1,2,4),true,(178793/500000)⟩,
   ⟨areaIndex (0,4,7),true,(287707/1000000)⟩, ⟨areaIndex (0,3,5),true,(35787/125000)⟩, ⟨areaIndex (0,1,3),true,(397099/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29043/200000)⟩, ⟨areaIndex (2,3,7),true,(179117/1000000)⟩, ⟨areaIndex (1,7,9),true,(98857/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(23941/250000)⟩, ⟨areaIndex (0,3,7),true,(151673/1000000)⟩, ⟨areaIndex (0,7,8),true,(101707/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[343, 341, 9],⟨areaIndex (2,5,8),true,(70441/250000)⟩⟩, .regular ⟨.polynomial 57,[344, 45, 7],⟨areaIndex (2,5,9),true,(358759/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (0,1,4),false,(2073/3125)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 42] ⟨areaIndex (1,2,5),true,(9217/62500)⟩,
   .regular ⟨.polynomial 23,[32],⟨areaIndex (3,4,5),false,(136169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 356, 370, 42, 379, 7],⟨areaIndex (2,4,8),true,(147427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[338, 14, 368, 19, 376, 31, 345],⟨areaIndex (3,4,7),true,(30133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[339, 15, 369, 20, 375, 31, 37],⟨areaIndex (3,7,8),true,(63917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[338, 52, 370, 381, 12, 36, 25],⟨areaIndex (3,5,7),true,(319909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[337, 347, 23, 33, 5, 309],⟨areaIndex (2,5,8),false,(130127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[310, 1, 353, 17, 308, 5],⟨areaIndex (3,4,7),false,(267977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[311, 349, 10, 29, 390, 16, 388],⟨areaIndex (0,1,8),true,(187469/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(187469/1000000)⟩, ⟨areaIndex (3,4,7),false,(267977/1000000)⟩, ⟨areaIndex (2,5,8),false,(130127/250000)⟩,
   ⟨areaIndex (3,5,7),true,(319909/1000000)⟩, ⟨areaIndex (3,7,8),true,(63917/500000)⟩, ⟨areaIndex (3,4,7),true,(30133/200000)⟩,
   ⟨areaIndex (2,4,8),true,(147427/1000000)⟩, ⟨areaIndex (3,4,5),false,(136169/500000)⟩, ⟨areaIndex (1,2,5),true,(9217/62500)⟩,
   ⟨areaIndex (0,1,4),false,(2073/3125)⟩, ⟨areaIndex (2,5,9),true,(358759/1000000)⟩, ⟨areaIndex (2,5,8),true,(70441/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[312, 350, 11, 30, 28, 16],⟨areaIndex (0,5,8),true,(50157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[313, 351, 12, 31, 9, 42],⟨areaIndex (1,5,8),true,(231209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[314, 352, 13, 32, 312, 9],⟨areaIndex (3,4,8),false,(201877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[315, 353, 14, 33, 360, 355],⟨areaIndex (4,5,8),true,(2001/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 25, 357, 359, 361, 10],⟨areaIndex (2,4,7),true,(150339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 26, 358, 360, 363, 34, 47],⟨areaIndex (3,7,9),true,(125939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[40, 27, 354, 2, 357, 35, 0],⟨areaIndex (3,8,9),true,(60477/500000)⟩⟩, .regular ⟨.polynomial 51,[369, 28],⟨areaIndex (1,3,5),true,(347807/500000)⟩⟩,
   .regular ⟨.polynomial 25,[361, 12],⟨areaIndex (2,3,5),true,(181921/250000)⟩⟩, .regular ⟨.polynomial 27,[389, 8, 359],⟨areaIndex (0,3,5),true,(143157/500000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 374, 5],⟨areaIndex (1,2,4),true,(178809/500000)⟩⟩, .regular ⟨.polynomial 29,[378, 375, 16],⟨areaIndex (1,3,4),true,(67333/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(67333/200000)⟩, ⟨areaIndex (1,2,4),true,(178809/500000)⟩, ⟨areaIndex (0,3,5),true,(143157/500000)⟩,
   ⟨areaIndex (2,3,5),true,(181921/250000)⟩, ⟨areaIndex (1,3,5),true,(347807/500000)⟩, ⟨areaIndex (3,8,9),true,(60477/500000)⟩,
   ⟨areaIndex (3,7,9),true,(125939/1000000)⟩, ⟨areaIndex (2,4,7),true,(150339/1000000)⟩, ⟨areaIndex (4,5,8),true,(2001/20000)⟩,
   ⟨areaIndex (3,4,8),false,(201877/1000000)⟩, ⟨areaIndex (1,5,8),true,(231209/1000000)⟩, ⟨areaIndex (0,5,8),true,(50157/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[379, 374, 16],⟨areaIndex (1,3,8),true,(156917/500000)⟩⟩, .regular ⟨.polynomial 31,[376, 11, 9],⟨areaIndex (1,4,5),true,(424259/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[351, 9, 369],⟨areaIndex (4,5,7),false,(319119/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 373, 385, 375, 328],⟨areaIndex (1,2,3),true,(144679/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[376, 26, 374, 373, 328],⟨areaIndex (2,4,9),true,(118001/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 367, 4, 8, 357],⟨areaIndex (2,3,8),true,(244227/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 369, 376, 370, 328],⟨areaIndex (3,5,9),true,(249423/1000000)⟩⟩, .regular ⟨.polynomial 8,[408, 10, 9, 27, 359],⟨areaIndex (0,2,5),true,(27747/250000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 370, 10, 31, 332],⟨areaIndex (0,5,8),true,(4013/40000)⟩⟩, .regular ⟨.polynomial 9,[29, 371, 13, 32, 333],⟨areaIndex (1,5,8),true,(231217/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 386, 37, 389, 23],⟨areaIndex (0,1,7),true,(38121/250000)⟩⟩, .regular ⟨.polynomial 39,[390, 18, 387, 42, 24],⟨areaIndex (1,2,7),true,(22867/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(22867/200000)⟩, ⟨areaIndex (0,1,7),true,(38121/250000)⟩, ⟨areaIndex (1,5,8),true,(231217/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4013/40000)⟩, ⟨areaIndex (0,2,5),true,(27747/250000)⟩, ⟨areaIndex (3,5,9),true,(249423/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(244227/1000000)⟩, ⟨areaIndex (2,4,9),true,(118001/1000000)⟩, ⟨areaIndex (1,2,3),true,(144679/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(319119/500000)⟩, ⟨areaIndex (1,4,5),true,(424259/1000000)⟩, ⟨areaIndex (1,3,8),true,(156917/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 42,[404, 372, 401, 28, 21],⟨areaIndex (0,7,8),true,(101733/1000000)⟩⟩, .regular ⟨.polynomial 43,[385, 399, 376, 410, 383, 40, 338],⟨areaIndex (0,3,7),true,(9481/62500)⟩⟩,
   .regular ⟨.polynomial 44,[381, 389, 379, 12, 37, 390, 367],⟨areaIndex (5,7,8),true,(95773/1000000)⟩⟩, .regular ⟨.polynomial 45,[378, 3, 10, 394, 385, 391, 337],⟨areaIndex (1,7,9),true,(24719/250000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 381, 378, 4, 15, 383, 40],⟨areaIndex (2,3,7),true,(35831/200000)⟩⟩, .regular ⟨.polynomial 15,[21, 403, 19, 1, 418, 23, 344],⟨areaIndex (5,7,9),true,(72617/500000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 4, 397],⟨areaIndex (0,1,3),true,(19859/50000)⟩⟩, .regular ⟨.polynomial 46,[411, 10, 381],⟨areaIndex (0,3,5),true,(11453/40000)⟩⟩,
   .regular ⟨.polynomial 47,[409, 7, 380],⟨areaIndex (0,4,7),true,(287733/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 397, 28],⟨areaIndex (1,2,4),true,(178837/500000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 396, 387],⟨areaIndex (1,2,8),true,(60067/200000)⟩⟩, .regular ⟨.polynomial 48,[375, 22, 385],⟨areaIndex (1,5,8),false,(583337/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(583337/1000000)⟩, ⟨areaIndex (1,2,8),true,(60067/200000)⟩, ⟨areaIndex (1,2,4),true,(178837/500000)⟩,
   ⟨areaIndex (0,4,7),true,(287733/1000000)⟩, ⟨areaIndex (0,3,5),true,(11453/40000)⟩, ⟨areaIndex (0,1,3),true,(19859/50000)⟩,
   ⟨areaIndex (5,7,9),true,(72617/500000)⟩, ⟨areaIndex (2,3,7),true,(35831/200000)⟩, ⟨areaIndex (1,7,9),true,(24719/250000)⟩,
   ⟨areaIndex (5,7,8),true,(95773/1000000)⟩, ⟨areaIndex (0,3,7),true,(9481/62500)⟩, ⟨areaIndex (0,7,8),true,(101733/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 49,[391, 389, 9],⟨areaIndex (2,5,8),true,(281773/1000000)⟩⟩, .regular ⟨.polynomial 57,[392, 93, 7],⟨areaIndex (2,5,9),true,(179389/500000)⟩⟩,
   .regular ⟨.polynomial 21,[26],⟨areaIndex (0,1,4),false,(132667/200000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 41] ⟨areaIndex (1,2,5),true,(73761/500000)⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (3,4,5),false,(68079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 404, 418, 41, 427, 7],⟨areaIndex (2,4,8),true,(29489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[386, 14, 416, 19, 424, 30, 393],⟨areaIndex (3,4,7),true,(75337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[387, 15, 417, 20, 423, 30, 36],⟨areaIndex (3,7,8),true,(127841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[386, 100, 418, 429, 12, 35, 25],⟨areaIndex (3,5,7),true,(159961/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[385, 395, 23, 32, 5, 357],⟨areaIndex (2,5,8),false,(520483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[358, 1, 401, 17, 356, 5],⟨areaIndex (3,4,7),false,(267971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[359, 397, 10, 29, 438, 16, 436],⟨areaIndex (0,1,8),true,(93749/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(93749/500000)⟩, ⟨areaIndex (3,4,7),false,(267971/1000000)⟩, ⟨areaIndex (2,5,8),false,(520483/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(159961/500000)⟩, ⟨areaIndex (3,7,8),true,(127841/1000000)⟩, ⟨areaIndex (3,4,7),true,(75337/500000)⟩,
   ⟨areaIndex (2,4,8),true,(29489/200000)⟩, ⟨areaIndex (3,4,5),false,(68079/250000)⟩, ⟨areaIndex (1,2,5),true,(73761/500000)⟩,
   ⟨areaIndex (0,1,4),false,(132667/200000)⟩, ⟨areaIndex (2,5,9),true,(179389/500000)⟩, ⟨areaIndex (2,5,8),true,(281773/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[360, 398, 11, 30, 28, 16],⟨areaIndex (0,5,8),true,(100331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[361, 399, 12, 31, 9, 41],⟨areaIndex (1,5,8),true,(231229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[362, 400, 13, 32, 407, 402],⟨areaIndex (4,5,8),true,(100051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 404, 406, 408, 9],⟨areaIndex (2,4,7),true,(150349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 25, 405, 407, 410, 33, 45],⟨areaIndex (3,7,9),true,(15743/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[38, 26, 401, 2, 404, 34, 0],⟨areaIndex (3,8,9),true,(120957/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[416, 27],⟨areaIndex (1,3,5),true,(695623/1000000)⟩⟩, .regular ⟨.polynomial 25,[408, 11],⟨areaIndex (2,3,5),true,(727691/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[436, 7, 406],⟨areaIndex (0,3,5),true,(286331/1000000)⟩⟩, .regular ⟨.polynomial 28,[33, 421, 5],⟨areaIndex (1,2,4),true,(89421/250000)⟩⟩,
   .regular ⟨.polynomial 29,[425, 422, 15],⟨areaIndex (1,3,4),true,(168337/500000)⟩⟩, .regular ⟨.polynomial 30,[426, 421, 15],⟨areaIndex (1,3,8),true,(313841/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(313841/1000000)⟩, ⟨areaIndex (1,3,4),true,(168337/500000)⟩, ⟨areaIndex (1,2,4),true,(89421/250000)⟩,
   ⟨areaIndex (0,3,5),true,(286331/1000000)⟩, ⟨areaIndex (2,3,5),true,(727691/1000000)⟩, ⟨areaIndex (1,3,5),true,(695623/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(120957/1000000)⟩, ⟨areaIndex (3,7,9),true,(15743/125000)⟩, ⟨areaIndex (2,4,7),true,(150349/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(100051/1000000)⟩, ⟨areaIndex (1,5,8),true,(231229/1000000)⟩, ⟨areaIndex (0,5,8),true,(100331/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[423, 10, 9],⟨areaIndex (1,4,5),true,(10607/25000)⟩⟩, .regular ⟨.polynomial 34,[3, 419, 431, 421, 374],⟨areaIndex (1,2,3),true,(144699/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[422, 24, 420, 419, 374],⟨areaIndex (2,4,9),true,(118003/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 413, 3, 7, 403],⟨areaIndex (2,3,8),true,(244237/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 415, 422, 416, 374],⟨areaIndex (3,5,9),true,(9977/40000)⟩⟩, .regular ⟨.polynomial 8,[454, 9, 8, 25, 405],⟨areaIndex (0,2,5),true,(55503/500000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 416, 9, 29, 378],⟨areaIndex (0,5,8),true,(20067/200000)⟩⟩, .regular ⟨.polynomial 9,[27, 417, 12, 30, 379],⟨areaIndex (1,5,8),true,(231231/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 432, 35, 435, 21],⟨areaIndex (0,1,7),true,(19063/125000)⟩⟩, .regular ⟨.polynomial 39,[436, 17, 433, 40, 22],⟨areaIndex (1,2,7),true,(22871/200000)⟩⟩,
   .regular ⟨.polynomial 43,[430, 444, 421, 455, 428, 37, 383],⟨areaIndex (0,3,7),true,(18963/125000)⟩⟩, .regular ⟨.polynomial 44,[426, 434, 424, 10, 34, 435, 412],⟨areaIndex (5,7,8),true,(95777/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95777/1000000)⟩, ⟨areaIndex (0,3,7),true,(18963/125000)⟩, ⟨areaIndex (1,2,7),true,(22871/200000)⟩,
   ⟨areaIndex (0,1,7),true,(19063/125000)⟩, ⟨areaIndex (1,5,8),true,(231231/1000000)⟩, ⟨areaIndex (0,5,8),true,(20067/200000)⟩,
   ⟨areaIndex (0,2,5),true,(55503/500000)⟩, ⟨areaIndex (3,5,9),true,(9977/40000)⟩, ⟨areaIndex (2,3,8),true,(244237/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(118003/1000000)⟩, ⟨areaIndex (1,2,3),true,(144699/1000000)⟩, ⟨areaIndex (1,4,5),true,(10607/25000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[423, 2, 9, 439, 430, 436, 382],⟨areaIndex (1,7,9),true,(98883/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 426, 423, 3, 13, 428, 37],⟨areaIndex (2,3,7),true,(179167/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 3, 441],⟨areaIndex (0,1,3),true,(49651/125000)⟩⟩, .regular ⟨.polynomial 46,[455, 8, 425],⟨areaIndex (0,3,5),true,(57267/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 440, 24],⟨areaIndex (1,2,4),true,(44713/125000)⟩⟩, .regular ⟨.polynomial 54,[7, 439, 430],⟨areaIndex (1,2,8),true,(60071/200000)⟩⟩,
   .regular ⟨.polynomial 49,[433, 431, 6],⟨areaIndex (2,5,8),true,(281777/1000000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (0,1,4),false,(331663/500000)⟩⟩,
   .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 34] ⟨areaIndex (1,2,5),true,(7377/50000)⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(272309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 445, 459, 34, 468, 5],⟨areaIndex (2,4,8),true,(147451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[427, 10, 457, 14, 465, 24, 434],⟨areaIndex (3,4,7),true,(150677/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(150677/1000000)⟩, ⟨areaIndex (2,4,8),true,(147451/1000000)⟩, ⟨areaIndex (3,4,5),false,(272309/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(7377/50000)⟩, ⟨areaIndex (0,1,4),false,(331663/500000)⟩, ⟨areaIndex (2,5,8),true,(281777/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(60071/200000)⟩, ⟨areaIndex (1,2,4),true,(44713/125000)⟩, ⟨areaIndex (0,3,5),true,(57267/200000)⟩,
   ⟨areaIndex (0,1,3),true,(49651/125000)⟩, ⟨areaIndex (2,3,7),true,(179167/1000000)⟩, ⟨areaIndex (1,7,9),true,(98883/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[428, 11, 458, 15, 464, 24, 30],⟨areaIndex (3,7,8),true,(31961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[427, 141, 459, 470, 9, 29, 20],⟨areaIndex (3,5,7),true,(159963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[426, 436, 18, 26, 5, 398],⟨areaIndex (2,5,8),false,(20819/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[399, 1, 442, 13, 397, 5],⟨areaIndex (3,4,7),false,(267969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[400, 438, 9, 24, 479, 13, 477],⟨areaIndex (0,1,8),true,(46877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[401, 439, 10, 25, 23, 13],⟨areaIndex (0,5,8),true,(100337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[402, 440, 11, 26, 9, 35],⟨areaIndex (1,5,8),true,(57809/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[403, 441, 12, 27, 448, 443],⟨areaIndex (4,5,8),true,(25013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 20, 445, 447, 449, 9],⟨areaIndex (2,4,7),true,(9397/62500)⟩⟩, .regular ⟨.polynomial 51,[455, 21],⟨areaIndex (1,3,5),true,(695627/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[447, 9],⟨areaIndex (2,3,5),true,(363847/500000)⟩⟩, .regular ⟨.polynomial 27,[475, 5, 445],⟨areaIndex (0,3,5),true,(286337/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(286337/1000000)⟩, ⟨areaIndex (2,3,5),true,(363847/500000)⟩, ⟨areaIndex (1,3,5),true,(695627/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(9397/62500)⟩, ⟨areaIndex (4,5,8),true,(25013/250000)⟩, ⟨areaIndex (1,5,8),true,(57809/250000)⟩,
   ⟨areaIndex (0,5,8),true,(100337/1000000)⟩, ⟨areaIndex (0,1,8),true,(46877/250000)⟩, ⟨areaIndex (3,4,7),false,(267969/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(20819/40000)⟩, ⟨areaIndex (3,5,7),true,(159963/500000)⟩, ⟨areaIndex (3,7,8),true,(31961/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 28,[26, 460, 3],⟨areaIndex (1,2,4),true,(357707/1000000)⟩⟩, .regular ⟨.polynomial 29,[464, 461, 13],⟨areaIndex (1,3,4),true,(336677/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[465, 460, 13],⟨areaIndex (1,3,8),true,(78461/250000)⟩⟩, .regular ⟨.polynomial 31,[462, 8, 7],⟨areaIndex (1,4,5),true,(13259/31250)⟩⟩,
   .regular ⟨.polynomial 34,[3, 458, 470, 460, 413],⟨areaIndex (1,2,3),true,(72353/500000)⟩⟩, .regular ⟨.polynomial 37,[0, 451, 2, 6, 441],⟨areaIndex (2,3,8),true,(3053/12500)⟩⟩,
   .regular ⟨.polynomial 6,[7, 453, 460, 454, 412],⟨areaIndex (3,5,9),true,(124713/500000)⟩⟩, .regular ⟨.polynomial 8,[492, 8, 7, 22, 443],⟨areaIndex (0,2,5),true,(27753/250000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 454, 8, 25, 416],⟨areaIndex (0,5,8),true,(50169/500000)⟩⟩, .regular ⟨.polynomial 9,[24, 455, 11, 26, 417],⟨areaIndex (1,5,8),true,(115619/500000)⟩⟩,
   .regular ⟨.polynomial 39,[473, 13, 470, 32, 18],⟨areaIndex (1,2,7),true,(114361/1000000)⟩⟩, .regular ⟨.polynomial 44,[462, 470, 460, 7, 28, 471, 448],⟨areaIndex (5,7,8),true,(47889/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(47889/500000)⟩, ⟨areaIndex (1,2,7),true,(114361/1000000)⟩, ⟨areaIndex (1,5,8),true,(115619/500000)⟩,
   ⟨areaIndex (0,5,8),true,(50169/500000)⟩, ⟨areaIndex (0,2,5),true,(27753/250000)⟩, ⟨areaIndex (3,5,9),true,(124713/500000)⟩,
   ⟨areaIndex (2,3,8),true,(3053/12500)⟩, ⟨areaIndex (1,2,3),true,(72353/500000)⟩, ⟨areaIndex (1,4,5),true,(13259/31250)⟩,
   ⟨areaIndex (1,3,8),true,(78461/250000)⟩, ⟨areaIndex (1,3,4),true,(336677/1000000)⟩, ⟨areaIndex (1,2,4),true,(357707/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[488, 3, 458],⟨areaIndex (0,3,5),true,(143169/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 473, 16],⟨areaIndex (1,2,4),true,(357713/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 472, 463],⟨areaIndex (1,2,8),true,(300361/1000000)⟩⟩, .regular ⟨.polynomial 49,[466, 464, 3],⟨areaIndex (2,5,8),true,(140889/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14],⟨areaIndex (0,1,4),false,(663323/1000000)⟩⟩, .support 55 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 26] ⟨areaIndex (1,2,5),true,(29509/200000)⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (3,4,5),false,(136153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 478, 492, 26, 501, 5],⟨areaIndex (2,4,8),true,(147453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[456, 466, 10, 17, 2, 428],⟨areaIndex (2,5,8),false,(65059/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[429, 467, 5, 15, 13, 8],⟨areaIndex (0,5,8),true,(100339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 10, 471, 473, 475, 2],⟨areaIndex (2,4,7),true,(75177/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(75177/500000)⟩, ⟨areaIndex (0,5,8),true,(100339/1000000)⟩, ⟨areaIndex (2,5,8),false,(65059/125000)⟩,
   ⟨areaIndex (2,4,8),true,(147453/1000000)⟩, ⟨areaIndex (3,4,5),false,(136153/500000)⟩, ⟨areaIndex (1,2,5),true,(29509/200000)⟩,
   ⟨areaIndex (0,1,4),false,(663323/1000000)⟩, ⟨areaIndex (2,5,8),true,(140889/500000)⟩, ⟨areaIndex (1,2,8),true,(300361/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357713/1000000)⟩, ⟨areaIndex (0,3,5),true,(143169/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(143169/500000)⟩, ⟨areaIndex (0,5,8),true,(100339/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(357713/1000000)⟩, ⟨areaIndex (1,2,7),true,(114361/1000000)⟩, ⟨areaIndex (1,2,8),true,(300361/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695627/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(363847/500000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(75177/500000)⟩, ⟨areaIndex (2,4,8),true,(147453/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(136153/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(124713/500000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpStage0
