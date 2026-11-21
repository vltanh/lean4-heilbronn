module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((226591/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((226591/500000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198337/1000000),(788577/1000000)), ((170891/1000000),(187473/250000)), ((21133/200000),(118871/200000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(257763/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(186487225859/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (186487225859/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 1 2 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 3 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 5 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 7 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 3 0 1 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 8 0 3 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 1 2 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 1 2 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 0 1 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (3,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-1),[(4,7,9),(2,4,9)]), ((-1023/1000),[(4,7,9)]), ((1023/1000),[(2,4,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,1,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,4,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,8,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (3,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 4 2 7 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 2 0 4 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 4 2 7 8 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 7 0 4 8 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 8 0 1 4 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 9 0 2 4 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,4,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,4,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def terms74 : SignedPoly := [((1),[(1,8,9),(2,8,9)]), ((2697/5000),[(1,8,9)]), ((2697/5000),[(1,2,8)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 8) (b := 9) (c := 2) (d := 1) (sg := false) (ps := [7]) (i := 0) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms75 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   clause74_holds S hs,
   clause75_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 40, 25],⟨areaIndex (0,1,8),false,(463583/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 41, 36],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 41, 53, 49, 10],⟨areaIndex (0,1,9),true,(146423/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 42, 0, 45, 13],⟨areaIndex (0,5,9),true,(46769/500000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 39, 1, 44, 8],⟨areaIndex (0,1,8),true,(235467/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 9, 2, 45, 56],⟨areaIndex (0,8,9),false,(568299/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 41, 53, 46, 10],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩, .regular ⟨.polynomial 6,[59, 26, 56, 38, 10],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 27, 57, 39, 15],⟨areaIndex (1,2,4),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[58, 35, 50, 0, 19],⟨areaIndex (2,4,7),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 29, 49, 1, 18],⟨areaIndex (1,4,9),true,(78117/500000)⟩⟩, .regular ⟨.polynomial 9,[53, 36, 51, 38, 21],⟨areaIndex (4,5,8),true,(54147/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(54147/500000)⟩, ⟨areaIndex (1,4,9),true,(78117/500000)⟩, ⟨areaIndex (2,4,7),true,(22491/200000)⟩,
   ⟨areaIndex (1,2,4),true,(52731/500000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,8),true,(114911/500000)⟩,
   ⟨areaIndex (0,8,9),false,(568299/1000000)⟩, ⟨areaIndex (0,1,8),true,(235467/1000000)⟩, ⟨areaIndex (0,5,9),true,(46769/500000)⟩,
   ⟨areaIndex (0,1,9),true,(146423/1000000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,1,8),false,(463583/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[52, 1, 51, 37, 22],⟨areaIndex (4,8,9),true,(124557/500000)⟩⟩, .regular ⟨.polynomial 11,[21, 11, 53, 32, 52],⟨areaIndex (2,4,8),false,(79127/125000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 2, 41, 27, 14],⟨areaIndex (1,5,8),true,(4691/25000)⟩⟩, .regular ⟨.polynomial 13,[37, 3, 35, 28, 15],⟨areaIndex (2,5,8),true,(4691/25000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 41, 56, 44, 15],⟨areaIndex (3,4,8),true,(111941/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 31, 56, 38, 22],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 29, 54, 5, 12],⟨areaIndex (4,7,9),true,(154337/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 14, 31, 71, 37, 70, 5],⟨areaIndex (0,1,7),true,(157453/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 45, 33, 71, 58, 50, 22],⟨areaIndex (0,3,8),true,(117999/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 6, 33, 54, 39, 48, 7],⟨areaIndex (1,5,7),true,(37239/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 2, 61, 54, 14, 48, 30],⟨areaIndex (1,7,9),true,(49899/500000)⟩⟩, .regular ⟨.polynomial 21,[63, 0, 58, 49, 62, 47, 21],⟨areaIndex (0,1,7),true,(39269/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(39269/200000)⟩, ⟨areaIndex (1,7,9),true,(49899/500000)⟩, ⟨areaIndex (1,5,7),true,(37239/250000)⟩,
   ⟨areaIndex (0,3,8),true,(117999/1000000)⟩, ⟨areaIndex (0,1,7),true,(157453/1000000)⟩, ⟨areaIndex (4,7,9),true,(154337/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(111941/1000000)⟩, ⟨areaIndex (2,5,8),true,(4691/25000)⟩,
   ⟨areaIndex (1,5,8),true,(4691/25000)⟩, ⟨areaIndex (2,4,8),false,(79127/125000)⟩, ⟨areaIndex (4,8,9),true,(124557/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[47, 2, 39, 56, 46, 50, 25],⟨areaIndex (1,3,7),true,(93323/1000000)⟩⟩, .regular ⟨.polynomial 23,[76, 46, 64, 59, 22, 48, 34],⟨areaIndex (1,4,9),true,(40703/250000)⟩⟩,
   .regular ⟨.polynomial 24,[40, 64, 65, 39, 69, 14, 32],⟨areaIndex (5,8,9),true,(69311/500000)⟩⟩, .regular ⟨.polynomial 25,[79, 39, 18, 64, 78, 45, 35],⟨areaIndex (1,7,8),true,(23537/250000)⟩⟩,
   .regular ⟨.polynomial 26,[80, 9, 19, 64, 79, 45, 36],⟨areaIndex (1,7,9),true,(50309/500000)⟩⟩, .regular ⟨.polynomial 27,[80, 40, 54, 65, 69, 0, 28],⟨areaIndex (4,7,9),true,(215379/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 23, 70],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩, .regular ⟨.polynomial 29,[10, 71, 14],⟨areaIndex (0,3,4),true,(16147/50000)⟩⟩,
   .regular ⟨.polynomial 30,[72, 36, 19],⟨areaIndex (0,8,9),false,(538023/1000000)⟩⟩, .regular ⟨.polynomial 31,[59, 5, 45],⟨areaIndex (1,4,8),true,(70037/250000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 52, 46],⟨areaIndex (2,4,8),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 33,[18, 48, 23],⟨areaIndex (3,4,5),true,(62647/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(62647/200000)⟩, ⟨areaIndex (2,4,8),true,(59691/200000)⟩, ⟨areaIndex (1,4,8),true,(70037/250000)⟩,
   ⟨areaIndex (0,8,9),false,(538023/1000000)⟩, ⟨areaIndex (0,3,4),true,(16147/50000)⟩, ⟨areaIndex (2,4,8),false,(111751/200000)⟩,
   ⟨areaIndex (4,7,9),true,(215379/1000000)⟩, ⟨areaIndex (1,7,9),true,(50309/500000)⟩, ⟨areaIndex (1,7,8),true,(23537/250000)⟩,
   ⟨areaIndex (5,8,9),true,(69311/500000)⟩, ⟨areaIndex (1,4,9),true,(40703/250000)⟩, ⟨areaIndex (1,3,7),true,(93323/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[24, 23, 9],⟨areaIndex (4,5,9),true,(49603/100000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (0,1,3),false,(33853/50000)⟩⟩,
   .regular ⟨.polynomial 36,[58],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (2,5,9),false,(50397/100000)⟩⟩,
   .regular ⟨.polynomial 38,[54],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [57, 8] ⟨areaIndex (0,2,9),true,(66133/500000)⟩,
   .support 40 ⟨areaIndex (4,7,9), areaIndex (2,4,9), areaIndex (2,4,7), (1023/1000)⟩ [12, 3] ⟨areaIndex (2,4,7),true,(75477/500000)⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [59, 12] ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   .regular ⟨.polynomial 42,[8],⟨areaIndex (2,3,5),false,(137353/200000)⟩⟩, .regular ⟨.polynomial 43,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 21, 91, 22, 84, 31, 59],⟨areaIndex (5,7,8),true,(105999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[57, 13, 87, 42, 99, 55],⟨areaIndex (0,2,8),false,(477539/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(477539/1000000)⟩, ⟨areaIndex (5,7,8),true,(105999/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(137353/200000)⟩, ⟨areaIndex (2,4,9),true,(31653/250000)⟩, ⟨areaIndex (2,4,7),true,(75477/500000)⟩,
   ⟨areaIndex (0,2,9),true,(66133/500000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(50397/100000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,3),false,(33853/50000)⟩, ⟨areaIndex (4,5,9),true,(49603/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[58, 14, 88, 43, 16, 78],⟨areaIndex (3,4,8),true,(15559/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[59, 15, 89, 44, 91, 76],⟨areaIndex (4,5,8),true,(54211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[60, 16, 90, 45, 89, 24],⟨areaIndex (4,8,9),true,(627/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[55, 21, 87, 92, 103, 42, 82],⟨areaIndex (1,2,7),true,(23579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, true⟩,[56, 1, 87, 92, 62, 26],⟨areaIndex (1,4,8),false,(465211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[57, 2, 88, 93, 61, 9],⟨areaIndex (2,4,8),false,(49559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[1, 66, 26, 80, 85, 10, 70],⟨areaIndex (2,7,9),true,(27397/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[56, 5, 39, 20, 16, 15],⟨areaIndex (2,8,9),false,(99963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[2, 68, 74, 13, 8, 96],⟨areaIndex (0,7,8),false,(225019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[1, 68, 2, 75, 106, 97, 96],⟨areaIndex (0,4,7),true,(46571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 69, 3, 76, 106, 96, 54],⟨areaIndex (0,5,7),true,(149/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[3, 70, 4, 77, 24, 8],⟨areaIndex (4,7,8),true,(127749/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(127749/1000000)⟩, ⟨areaIndex (0,5,7),true,(149/1600)⟩, ⟨areaIndex (0,4,7),true,(46571/125000)⟩,
   ⟨areaIndex (0,7,8),false,(225019/1000000)⟩, ⟨areaIndex (2,8,9),false,(99963/250000)⟩, ⟨areaIndex (2,7,9),true,(27397/200000)⟩,
   ⟨areaIndex (2,4,8),false,(49559/100000)⟩, ⟨areaIndex (1,4,8),false,(465211/1000000)⟩, ⟨areaIndex (1,2,7),true,(23579/250000)⟩,
   ⟨areaIndex (4,8,9),true,(627/2500)⟩, ⟨areaIndex (4,5,8),true,(54211/500000)⟩, ⟨areaIndex (3,4,8),true,(15559/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[4, 71, 5, 78, 21, 58],⟨areaIndex (4,7,9),false,(171469/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[61, 11, 74, 12, 106, 3, 2],⟨areaIndex (0,7,8),true,(17193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[62, 12, 75, 13, 16, 17],⟨areaIndex (2,3,8),false,(498641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[63, 13, 76, 14, 77, 22],⟨areaIndex (4,8,9),false,(99681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[23, 37, 13, 14, 25, 24],⟨areaIndex (2,8,9),false,(49961/125000)⟩⟩, .regular ⟨.polynomial 44,[3, 37],⟨areaIndex (0,1,4),true,(369271/500000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 84],⟨areaIndex (0,2,4),true,(368697/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 78],⟨areaIndex (0,4,9),true,(727599/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 21],⟨areaIndex (1,4,5),true,(706997/1000000)⟩⟩, .regular ⟨.polynomial 48,[87, 22],⟨areaIndex (2,4,5),true,(705849/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[80, 12, 96],⟨areaIndex (0,1,7),false,(74003/200000)⟩⟩, .regular ⟨.polynomial 50,[79, 13, 28],⟨areaIndex (0,2,7),false,(71611/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(71611/200000)⟩, ⟨areaIndex (0,1,7),false,(74003/200000)⟩, ⟨areaIndex (2,4,5),true,(705849/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(706997/1000000)⟩, ⟨areaIndex (0,4,9),true,(727599/1000000)⟩, ⟨areaIndex (0,2,4),true,(368697/500000)⟩,
   ⟨areaIndex (0,1,4),true,(369271/500000)⟩, ⟨areaIndex (2,8,9),false,(49961/125000)⟩, ⟨areaIndex (4,8,9),false,(99681/200000)⟩,
   ⟨areaIndex (2,3,8),false,(498641/1000000)⟩, ⟨areaIndex (0,7,8),true,(17193/125000)⟩, ⟨areaIndex (4,7,9),false,(171469/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[10, 108, 83],⟨areaIndex (0,8,9),true,(40443/125000)⟩⟩, .regular ⟨.polynomial 52,[30, 91, 13],⟨areaIndex (2,4,8),true,(371703/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[92, 19, 85],⟨areaIndex (2,8,9),true,(64597/200000)⟩⟩, .regular ⟨.polynomial 54,[26, 88, 25],⟨areaIndex (3,4,5),true,(162947/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 3, 34, 116, 80],⟨areaIndex (0,2,8),true,(142523/500000)⟩⟩, .regular ⟨.polynomial 55,[10, 95, 0, 34, 23],⟨areaIndex (0,2,7),true,(225199/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[111, 34, 109, 8, 38],⟨areaIndex (1,2,4),true,(76809/500000)⟩⟩, .regular ⟨.polynomial 57,[102, 4, 100, 5, 16],⟨areaIndex (2,4,9),true,(146031/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 0, 12, 1, 88],⟨areaIndex (1,4,9),true,(62281/250000)⟩⟩, .regular ⟨.polynomial 11,[121, 1, 13, 7, 89],⟨areaIndex (4,8,9),true,(64437/200000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 96, 1, 6, 41],⟨areaIndex (1,3,4),true,(93337/500000)⟩⟩, .regular ⟨.polynomial 59,[5, 109, 25, 31, 12],⟨areaIndex (2,4,7),true,(9473/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(9473/62500)⟩, ⟨areaIndex (1,3,4),true,(93337/500000)⟩, ⟨areaIndex (4,8,9),true,(64437/200000)⟩,
   ⟨areaIndex (1,4,9),true,(62281/250000)⟩, ⟨areaIndex (2,4,9),true,(146031/1000000)⟩, ⟨areaIndex (1,2,4),true,(76809/500000)⟩,
   ⟨areaIndex (0,2,7),true,(225199/1000000)⟩, ⟨areaIndex (0,2,8),true,(142523/500000)⟩, ⟨areaIndex (3,4,5),true,(162947/500000)⟩,
   ⟨areaIndex (2,8,9),true,(64597/200000)⟩, ⟨areaIndex (2,4,8),true,(371703/1000000)⟩, ⟨areaIndex (0,8,9),true,(40443/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[26, 102, 22, 0, 12],⟨areaIndex (4,7,8),true,(154993/1000000)⟩⟩, .regular ⟨.polynomial 61,[27, 96, 121, 0, 28],⟨areaIndex (4,7,9),true,(5451/25000)⟩⟩,
   .regular ⟨.polynomial 62,[126, 11, 13, 12, 22],⟨areaIndex (0,2,8),true,(301561/1000000)⟩⟩, .regular ⟨.polynomial 63,[0, 98, 14, 105, 22],⟨areaIndex (0,7,8),true,(2909/20000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 99, 106, 6, 23],⟨areaIndex (4,7,8),true,(80727/500000)⟩⟩, .regular ⟨.polynomial 65,[107, 21, 100, 22, 34, 129, 24],⟨areaIndex (0,4,7),true,(1491/4000)⟩⟩,
   .regular ⟨.polynomial 66,[130, 121, 8, 142, 17, 11, 94],⟨areaIndex (1,2,8),true,(100341/1000000)⟩⟩, .regular ⟨.polynomial 67,[109, 10, 102, 12, 16, 117, 38],⟨areaIndex (2,7,9),true,(145079/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[132, 0, 19, 8, 24, 110, 20],⟨areaIndex (4,8,9),true,(2909/8000)⟩⟩, .regular ⟨.polynomial 69,[27, 111, 119, 6, 3, 2, 39],⟨areaIndex (0,1,7),true,(5413/20000)⟩⟩,
   .regular ⟨.polynomial 25,[146, 5, 15, 6, 28, 112, 102],⟨areaIndex (1,7,8),true,(3759/31250)⟩⟩, .regular ⟨.polynomial 26,[147, 9, 16, 131, 29, 3, 103],⟨areaIndex (1,7,9),true,(160747/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(160747/1000000)⟩, ⟨areaIndex (1,7,8),true,(3759/31250)⟩, ⟨areaIndex (0,1,7),true,(5413/20000)⟩,
   ⟨areaIndex (4,8,9),true,(2909/8000)⟩, ⟨areaIndex (2,7,9),true,(145079/1000000)⟩, ⟨areaIndex (1,2,8),true,(100341/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(1491/4000)⟩, ⟨areaIndex (4,7,8),true,(80727/500000)⟩, ⟨areaIndex (0,7,8),true,(2909/20000)⟩,
   ⟨areaIndex (0,2,8),true,(301561/1000000)⟩, ⟨areaIndex (4,7,9),true,(5451/25000)⟩, ⟨areaIndex (4,7,8),true,(154993/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 70,[29, 107, 22, 132, 136, 4, 35],⟨areaIndex (0,2,8),true,(68023/200000)⟩⟩, .regular ⟨.polynomial 28,[105, 0, 137],⟨areaIndex (2,4,8),false,(224231/500000)⟩⟩,
   .regular ⟨.polynomial 71,[138, 10, 9],⟨areaIndex (0,4,7),true,(12497/31250)⟩⟩, .regular ⟨.polynomial 72,[4, 3, 110],⟨areaIndex (1,8,9),true,(74807/200000)⟩⟩,
   .regular ⟨.polynomial 73,[2, 61, 7],⟨areaIndex (2,8,9),false,(390837/1000000)⟩⟩, .support 74 ⟨areaIndex (1,8,9), areaIndex (2,8,9), areaIndex (1,2,8), (2697/5000)⟩ [1, 0] ⟨areaIndex (1,2,8),true,(103017/1000000)⟩,
   .regular ⟨.polynomial 75,[19],⟨areaIndex (0,1,4),false,(406663/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[0, 129, 4, 9, 6, 1, 5],⟨areaIndex (2,7,8),false,(2723/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(2723/31250)⟩, ⟨areaIndex (0,1,4),false,(406663/500000)⟩, ⟨areaIndex (1,2,8),true,(103017/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(390837/1000000)⟩, ⟨areaIndex (1,8,9),true,(74807/200000)⟩, ⟨areaIndex (0,4,7),true,(12497/31250)⟩,
   ⟨areaIndex (2,4,8),false,(224231/500000)⟩, ⟨areaIndex (0,2,8),true,(68023/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 122) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (2723/31250)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmmpStage0
