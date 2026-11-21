module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(290301/500000)), ((463943/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((463943/1000000),(881577/1000000)), ((449143/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((66553/250000),(788577/1000000)), ((188467/1000000),(667593/1000000)), ((21133/200000),(580613/1000000)), ((426077/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(956853301/1000000000)⟩, ⟨areaIndex (1,8,9),false,(40118268801/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(106420539997/125000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(18632159267/25000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(463943/1000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956853301/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (40118268801/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (106420539997/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (18632159267/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (463943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 8 1 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,2,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,8,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (3,5,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (4,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 3 2 5 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 8 1 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 0 2 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,3,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (0,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 25],⟨areaIndex (3,5,7),false,(385427/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 17],⟨areaIndex (2,3,8),false,(385427/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 29, 27],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 27, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 39, 41, 40, 10],⟨areaIndex (1,5,7),true,(24283/200000)⟩⟩, .regular ⟨.polynomial 5,[33, 28, 32, 29, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 18, 1, 22, 5],⟨areaIndex (1,5,8),true,(12297/125000)⟩⟩, .regular ⟨.polynomial 7,[35, 19, 1, 21, 4],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 53, 29, 60, 46, 54, 12],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 9,[47, 32, 26, 50, 46, 1, 7],⟨areaIndex (1,5,7),true,(130279/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 25, 59, 45, 64, 30, 15],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 56, 27],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (1,5,7),true,(130279/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(12297/125000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,5,7),true,(24283/200000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(385427/500000)⟩, ⟨areaIndex (3,5,7),false,(385427/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 5, 28],⟨areaIndex (1,3,8),false,(159759/200000)⟩⟩, .regular ⟨.polynomial 13,[41],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 14,[61],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[48],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[28, 49, 66, 68, 64, 44, 37],⟨areaIndex (4,7,8),true,(28161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[27, 33, 64, 65, 72, 54, 9],⟨areaIndex (1,7,8),true,(24367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[28, 34, 65, 66, 68, 40, 37],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[28, 34, 65, 10, 77, 63, 61],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 1, 2, 59, 62, 51, 44],⟨areaIndex (2,7,9),true,(22931/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[25, 34, 57, 3, 62, 42, 41],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(57279/500000)⟩, ⟨areaIndex (2,7,9),true,(22931/200000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (1,7,8),true,(24367/250000)⟩, ⟨areaIndex (4,7,8),true,(28161/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,8),false,(159759/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 40, 16, 54, 80, 79, 78],⟨areaIndex (0,1,8),true,(114913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[9, 41, 17, 55, 68, 30],⟨areaIndex (1,3,8),false,(762451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 42, 18, 56, 10],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 43, 19, 57, 60, 27],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 51, 59, 84, 83, 3],⟨areaIndex (0,1,7),true,(120343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 52, 60, 61, 21],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[30, 45, 0, 57, 14, 51],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[31, 46, 1, 58, 31],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[32, 46, 24, 58, 14, 15],⟨areaIndex (3,4,8),false,(26891/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 14, 56, 60, 61, 25],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 15, 57, 61, 16, 1],⟨areaIndex (3,4,7),false,(32327/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 47, 14, 51, 90, 89, 6],⟨areaIndex (0,1,8),true,(60839/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(60839/500000)⟩, ⟨areaIndex (3,4,7),false,(32327/125000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(26891/100000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,5,7),false,(345923/500000)⟩,
   ⟨areaIndex (2,5,7),true,(26331/250000)⟩, ⟨areaIndex (0,1,7),true,(120343/1000000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (1,3,8),false,(762451/1000000)⟩, ⟨areaIndex (0,1,8),true,(114913/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 48, 17, 50, 64, 2],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 49, 18, 51, 20, 2],⟨areaIndex (3,4,8),false,(2579/10000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 50],⟨areaIndex (1,3,5),true,(348659/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 87, 76],⟨areaIndex (0,1,3),true,(306343/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 75, 67],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 20,[78, 76, 17],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 69, 8],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 21,[70, 66, 24],⟨areaIndex (2,4,8),true,(74661/250000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 21, 55],⟨areaIndex (2,8,9),true,(60131/200000)⟩⟩, .regular ⟨.polynomial 23,[61, 24, 57],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[60, 27, 58],⟨areaIndex (4,5,7),true,(74661/250000)⟩⟩, .regular ⟨.polynomial 25,[103, 75, 32, 6, 56],⟨areaIndex (1,2,5),true,(167729/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(167729/1000000)⟩, ⟨areaIndex (4,5,7),true,(74661/250000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(60131/200000)⟩, ⟨areaIndex (2,4,8),true,(74661/250000)⟩, ⟨areaIndex (4,5,7),false,(67797/100000)⟩,
   ⟨areaIndex (1,3,4),true,(150279/500000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,1,3),true,(306343/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(348659/500000)⟩, ⟨areaIndex (3,4,8),false,(2579/10000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[7, 77, 88, 81, 34],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩, .regular ⟨.polynomial 5,[77, 72, 76, 12, 21],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 4, 87, 82, 55],⟨areaIndex (2,3,7),true,(103753/1000000)⟩⟩, .regular ⟨.polynomial 7,[79, 63, 1, 65, 8],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 5, 87, 6, 17],⟨areaIndex (1,5,7),true,(215741/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 98, 74, 17, 14, 99, 57],⟨areaIndex (0,3,8),true,(14763/125000)⟩⟩,
   .regular ⟨.polynomial 29,[66, 5, 77, 15, 2, 91, 28],⟨areaIndex (2,5,7),true,(22797/200000)⟩⟩, .regular ⟨.polynomial 10,[15, 8, 43, 90, 109, 31, 60],⟨areaIndex (0,4,7),true,(131187/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 68, 91, 72, 93, 70, 21],⟨areaIndex (1,5,8),true,(174969/1000000)⟩⟩, .regular ⟨.polynomial 31,[108, 69, 104, 80, 42, 38, 57],⟨areaIndex (0,7,8),true,(14253/125000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 103, 74],⟨areaIndex (0,3,5),true,(38013/125000)⟩⟩, .regular ⟨.polynomial 32,[1, 103, 70],⟨areaIndex (0,8,9),true,(37503/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(37503/125000)⟩, ⟨areaIndex (0,3,5),true,(38013/125000)⟩, ⟨areaIndex (0,7,8),true,(14253/125000)⟩,
   ⟨areaIndex (1,5,8),true,(174969/1000000)⟩, ⟨areaIndex (0,4,7),true,(131187/1000000)⟩, ⟨areaIndex (2,5,7),true,(22797/200000)⟩,
   ⟨areaIndex (0,3,8),true,(14763/125000)⟩, ⟨areaIndex (1,5,7),true,(215741/1000000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(103753/1000000)⟩, ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (1,2,3),true,(63379/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[65, 97, 7],⟨areaIndex (3,5,7),false,(68143/100000)⟩⟩, .regular ⟨.polynomial 12,[66, 4, 77],⟨areaIndex (1,3,8),false,(361101/500000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 10, 78],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 86, 42],⟨areaIndex (2,3,8),true,(156023/500000)⟩⟩,
   .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 36] ⟨areaIndex (2,4,9),true,(51377/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[75, 14, 113, 115, 111, 21, 84],⟨areaIndex (4,7,8),true,(114719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[74, 80, 111, 112, 37, 101, 13],⟨areaIndex (1,7,8),true,(27747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[75, 81, 112, 113, 115, 43, 21],⟨areaIndex (3,7,8),true,(120549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[75, 81, 112, 12, 124, 27, 108],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[74, 23, 16, 106, 73, 52],⟨areaIndex (4,5,7),false,(673369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 2, 3, 107, 110, 99, 25],⟨areaIndex (2,7,9),true,(5987/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[74, 84, 105, 106, 35, 117, 11],⟨areaIndex (0,7,8),true,(118747/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(118747/1000000)⟩, ⟨areaIndex (2,7,9),true,(5987/50000)⟩, ⟨areaIndex (4,5,7),false,(673369/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(120549/1000000)⟩, ⟨areaIndex (1,7,8),true,(27747/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114719/1000000)⟩, ⟨areaIndex (2,4,9),true,(51377/500000)⟩, ⟨areaIndex (2,3,8),true,(156023/500000)⟩,
   ⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,3,8),false,(361101/500000)⟩, ⟨areaIndex (3,5,7),false,(68143/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[74, 83, 106, 5, 30, 91, 90],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[57, 89, 21, 9, 106, 73],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 6, 97, 23, 130, 34, 38],⟨areaIndex (0,1,7),true,(31357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 7, 98, 24, 27, 36, 18],⟨areaIndex (1,5,7),true,(119399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 10, 99, 103, 58, 38],⟨areaIndex (3,4,7),false,(32101/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[16, 89, 9, 93, 37, 131, 2],⟨areaIndex (0,1,8),true,(63271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 90, 12, 92, 61, 1],⟨areaIndex (3,4,8),false,(16059/62500)⟩⟩, .regular ⟨.polynomial 17,[12, 91],⟨areaIndex (1,3,5),true,(355419/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 128, 117],⟨areaIndex (0,1,3),true,(77857/250000)⟩⟩, .regular ⟨.polynomial 37,[9, 125, 92],⟨areaIndex (0,8,9),true,(304747/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 117, 109],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 20,[120, 118, 10],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(303057/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(304747/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(77857/250000)⟩, ⟨areaIndex (1,3,5),true,(355419/500000)⟩, ⟨areaIndex (3,4,8),false,(16059/62500)⟩,
   ⟨areaIndex (0,1,8),true,(63271/500000)⟩, ⟨areaIndex (3,4,7),false,(32101/125000)⟩, ⟨areaIndex (1,5,7),true,(119399/500000)⟩,
   ⟨areaIndex (0,1,7),true,(31357/250000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (3,4,7),true,(117057/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 38,[89, 121, 8],⟨areaIndex (3,5,7),false,(658373/1000000)⟩⟩, .regular ⟨.polynomial 21,[112, 108, 19],⟨areaIndex (2,4,8),true,(300719/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[109, 15, 97],⟨areaIndex (2,8,9),true,(15287/50000)⟩⟩, .regular ⟨.polynomial 23,[103, 19, 99],⟨areaIndex (3,5,7),true,(306549/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[102, 22, 100],⟨areaIndex (4,5,7),true,(300719/1000000)⟩⟩, .regular ⟨.polynomial 25,[145, 117, 74, 6, 98],⟨areaIndex (1,2,5),true,(84193/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 119, 130, 123, 76],⟨areaIndex (1,2,3),true,(127389/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 3, 128, 123, 96],⟨areaIndex (2,3,7),true,(104621/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[124, 104, 37, 108, 7],⟨areaIndex (2,5,8),true,(114133/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 138, 114, 15, 13, 139, 97],⟨areaIndex (0,3,8),true,(120307/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 3, 117, 14, 1, 131, 32],⟨areaIndex (2,5,7),true,(61319/500000)⟩⟩, .regular ⟨.polynomial 40,[113, 26, 30, 132, 124, 130, 77],⟨areaIndex (1,7,9),true,(47181/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(47181/500000)⟩, ⟨areaIndex (2,5,7),true,(61319/500000)⟩, ⟨areaIndex (0,3,8),true,(120307/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(114133/1000000)⟩, ⟨areaIndex (2,3,7),true,(104621/1000000)⟩, ⟨areaIndex (1,2,3),true,(127389/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84193/500000)⟩, ⟨areaIndex (4,5,7),true,(300719/1000000)⟩, ⟨areaIndex (3,5,7),true,(306549/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(15287/50000)⟩, ⟨areaIndex (2,4,8),true,(300719/1000000)⟩, ⟨areaIndex (3,5,7),false,(658373/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[15, 7, 37, 131, 150, 23, 101],⟨areaIndex (0,4,7),true,(67069/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 109, 132, 113, 134, 111, 20],⟨areaIndex (1,5,8),true,(88553/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 143, 114],⟨areaIndex (0,3,5),true,(306307/1000000)⟩⟩, .regular ⟨.polynomial 12,[104, 1, 115],⟨areaIndex (1,3,8),false,(144013/200000)⟩⟩,
   .regular ⟨.polynomial 34,[84, 7, 116],⟨areaIndex (2,3,8),false,(699867/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 124, 33],⟨areaIndex (2,3,8),true,(31817/100000)⟩⟩,
   .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 28] ⟨areaIndex (2,4,9),true,(52833/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[113, 11, 151, 153, 149, 17, 122],⟨areaIndex (4,7,8),true,(57469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[112, 118, 149, 150, 29, 139, 28],⟨areaIndex (1,7,8),true,(57181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[113, 119, 150, 151, 153, 32, 17],⟨areaIndex (3,7,8),true,(121479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[113, 119, 150, 9, 162, 23, 146],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 144, 147, 136, 20],⟨areaIndex (2,7,9),true,(30119/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30119/250000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(121479/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(57181/500000)⟩, ⟨areaIndex (4,7,8),true,(57469/500000)⟩, ⟨areaIndex (2,4,9),true,(52833/500000)⟩,
   ⟨areaIndex (2,3,8),true,(31817/100000)⟩, ⟨areaIndex (2,3,8),false,(699867/1000000)⟩, ⟨areaIndex (1,3,8),false,(144013/200000)⟩,
   ⟨areaIndex (0,3,5),true,(306307/1000000)⟩, ⟨areaIndex (1,5,8),true,(88553/500000)⟩, ⟨areaIndex (0,4,7),true,(67069/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[111, 121, 12, 143, 30, 154, 26],⟨areaIndex (0,7,8),true,(59897/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[111, 120, 13, 4, 25, 128, 127],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[94, 126, 17, 8, 143, 110],⟨areaIndex (2,4,8),false,(665349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 134, 19, 167, 30, 33],⟨areaIndex (0,1,7),true,(127039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 135, 20, 22, 32, 14],⟨areaIndex (1,5,7),true,(241771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[113, 24, 18, 140, 164, 98],⟨areaIndex (0,2,7),true,(23493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 10, 137, 141, 96, 35],⟨areaIndex (3,4,7),false,(64093/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[30, 127, 9, 131, 34, 169, 3],⟨areaIndex (0,1,8),true,(64331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[31, 128, 10, 132, 99, 1],⟨areaIndex (3,4,8),false,(51153/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 129],⟨areaIndex (1,3,5),true,(178553/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 166, 155],⟨areaIndex (0,1,3),true,(313039/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 163, 130],⟨areaIndex (0,8,9),true,(152897/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(152897/500000)⟩, ⟨areaIndex (0,1,3),true,(313039/1000000)⟩, ⟨areaIndex (1,3,5),true,(178553/250000)⟩,
   ⟨areaIndex (3,4,8),false,(51153/200000)⟩, ⟨areaIndex (0,1,8),true,(64331/500000)⟩, ⟨areaIndex (3,4,7),false,(64093/250000)⟩,
   ⟨areaIndex (0,2,7),true,(23493/250000)⟩, ⟨areaIndex (1,5,7),true,(241771/1000000)⟩, ⟨areaIndex (0,1,7),true,(127039/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(665349/1000000)⟩, ⟨areaIndex (3,4,7),true,(117347/1000000)⟩, ⟨areaIndex (0,7,8),true,(59897/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[13, 155, 147],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 20,[158, 156, 11],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[127, 159, 9],⟨areaIndex (3,5,7),false,(3277/5000)⟩⟩, .regular ⟨.polynomial 21,[150, 146, 19],⟨areaIndex (2,4,8),true,(150469/500000)⟩⟩,
   .regular ⟨.polynomial 22,[147, 16, 135],⟨areaIndex (2,8,9),true,(76619/250000)⟩⟩, .regular ⟨.polynomial 23,[141, 19, 137],⟨areaIndex (3,5,7),true,(307479/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[140, 22, 138],⟨areaIndex (4,5,7),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 25,[183, 155, 112, 6, 136],⟨areaIndex (1,2,5),true,(33691/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 157, 168, 161, 114],⟨areaIndex (1,2,3),true,(3983/31250)⟩⟩, .regular ⟨.polynomial 27,[0, 3, 166, 161, 134],⟨areaIndex (2,3,7),true,(104761/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[162, 142, 35, 146, 7],⟨areaIndex (2,5,8),true,(115879/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 176, 152, 15, 13, 177, 135],⟨areaIndex (0,3,8),true,(60459/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(60459/500000)⟩, ⟨areaIndex (2,5,8),true,(115879/1000000)⟩, ⟨areaIndex (2,3,7),true,(104761/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3983/31250)⟩, ⟨areaIndex (1,2,5),true,(33691/200000)⟩, ⟨areaIndex (4,5,7),true,(150469/500000)⟩,
   ⟨areaIndex (3,5,7),true,(307479/1000000)⟩, ⟨areaIndex (2,8,9),true,(76619/250000)⟩, ⟨areaIndex (2,4,8),true,(150469/500000)⟩,
   ⟨areaIndex (3,5,7),false,(3277/5000)⟩, ⟨areaIndex (1,3,4),true,(303347/1000000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[144, 3, 155, 14, 1, 169, 32],⟨areaIndex (2,5,7),true,(123671/1000000)⟩⟩, .regular ⟨.polynomial 40,[151, 26, 30, 170, 162, 168, 115],⟨areaIndex (1,7,9),true,(47657/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 7, 35, 169, 188, 24, 139],⟨areaIndex (0,4,7),true,(134931/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 147, 170, 151, 172, 149, 20],⟨areaIndex (1,5,8),true,(22189/125000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 181, 152],⟨areaIndex (0,3,5),true,(153459/500000)⟩⟩, .regular ⟨.polynomial 12,[142, 1, 153],⟨areaIndex (1,3,8),false,(719659/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[122, 7, 154],⟨areaIndex (2,3,8),false,(698121/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 162, 33],⟨areaIndex (2,3,8),true,(7981/25000)⟩⟩,
   .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 29] ⟨areaIndex (2,4,9),true,(107147/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[151, 11, 189, 27, 187, 17, 160],⟨areaIndex (4,7,8),true,(114961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[150, 156, 187, 188, 30, 177, 29],⟨areaIndex (1,7,8),true,(114911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[151, 157, 188, 189, 191, 33, 17],⟨areaIndex (3,7,8),true,(973/8000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(973/8000)⟩, ⟨areaIndex (1,7,8),true,(114911/1000000)⟩, ⟨areaIndex (4,7,8),true,(114961/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(107147/1000000)⟩, ⟨areaIndex (2,3,8),true,(7981/25000)⟩, ⟨areaIndex (2,3,8),false,(698121/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(719659/1000000)⟩, ⟨areaIndex (0,3,5),true,(153459/500000)⟩, ⟨areaIndex (1,5,8),true,(22189/125000)⟩,
   ⟨areaIndex (0,4,7),true,(134931/1000000)⟩, ⟨areaIndex (1,7,9),true,(47657/500000)⟩, ⟨areaIndex (2,5,7),true,(123671/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[151, 157, 188, 9, 200, 23, 184],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 182, 185, 174, 20],⟨areaIndex (2,7,9),true,(120587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[149, 159, 12, 181, 30, 192, 26],⟨areaIndex (0,7,8),true,(6007/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[149, 158, 13, 4, 25, 166, 165],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[132, 164, 17, 8, 181, 148],⟨areaIndex (2,4,8),false,(10366/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 172, 19, 205, 30, 33],⟨areaIndex (0,1,7),true,(127663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 173, 20, 22, 32, 14],⟨areaIndex (1,5,7),true,(60629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[151, 24, 18, 178, 202, 136],⟨areaIndex (0,2,7),true,(23629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 10, 175, 179, 134, 35],⟨areaIndex (3,4,7),false,(256063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[30, 165, 9, 169, 34, 207, 3],⟨areaIndex (0,1,8),true,(129141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[31, 166, 10, 170, 137, 1],⟨areaIndex (3,4,8),false,(127747/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 167],⟨areaIndex (1,3,5),true,(714761/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(714761/1000000)⟩, ⟨areaIndex (3,4,8),false,(127747/500000)⟩, ⟨areaIndex (0,1,8),true,(129141/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(256063/1000000)⟩, ⟨areaIndex (0,2,7),true,(23629/250000)⟩, ⟨areaIndex (1,5,7),true,(60629/250000)⟩,
   ⟨areaIndex (0,1,7),true,(127663/1000000)⟩, ⟨areaIndex (2,4,8),false,(10366/15625)⟩, ⟨areaIndex (3,4,7),true,(5869/50000)⟩,
   ⟨areaIndex (0,7,8),true,(6007/50000)⟩, ⟨areaIndex (2,7,9),true,(120587/1000000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[6, 204, 193],⟨areaIndex (0,1,3),true,(313663/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 201, 168],⟨areaIndex (0,8,9),true,(15307/50000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 193, 185],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 20,[196, 194, 11],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩,
   .regular ⟨.polynomial 38,[165, 197, 9],⟨areaIndex (3,5,7),false,(130931/200000)⟩⟩, .regular ⟨.polynomial 21,[188, 184, 19],⟨areaIndex (2,4,8),true,(300961/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[185, 16, 173],⟨areaIndex (2,8,9),true,(306587/1000000)⟩⟩, .regular ⟨.polynomial 23,[179, 19, 175],⟨areaIndex (3,5,7),true,(2461/8000)⟩⟩,
   .regular ⟨.polynomial 24,[178, 22, 176],⟨areaIndex (4,5,7),true,(300961/1000000)⟩⟩, .regular ⟨.polynomial 25,[221, 193, 150, 6, 174],⟨areaIndex (1,2,5),true,(168463/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 195, 206, 199, 152],⟨areaIndex (1,2,3),true,(127463/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 3, 204, 199, 172],⟨areaIndex (2,3,7),true,(52391/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(52391/500000)⟩, ⟨areaIndex (1,2,3),true,(127463/1000000)⟩, ⟨areaIndex (1,2,5),true,(168463/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(300961/1000000)⟩, ⟨areaIndex (3,5,7),true,(2461/8000)⟩, ⟨areaIndex (2,8,9),true,(306587/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(300961/1000000)⟩, ⟨areaIndex (3,5,7),false,(130931/200000)⟩, ⟨areaIndex (1,3,4),true,(15169/50000)⟩,
   ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,8,9),true,(15307/50000)⟩, ⟨areaIndex (0,1,3),true,(313663/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[200, 180, 35, 184, 7],⟨areaIndex (2,5,8),true,(116157/1000000)⟩⟩, .regular ⟨.polynomial 29,[181, 2, 192, 13, 0, 206, 31],⟨areaIndex (2,5,7),true,(123849/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[188, 25, 29, 207, 199, 205, 152],⟨areaIndex (1,7,9),true,(95771/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 6, 34, 206, 225, 23, 176],⟨areaIndex (0,4,7),true,(33797/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 184, 207, 188, 209, 186, 19],⟨areaIndex (1,5,8),true,(88869/500000)⟩⟩, .regular ⟨.polynomial 12,[178, 0, 189],⟨areaIndex (1,3,8),false,(719433/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[158, 5, 190],⟨areaIndex (2,3,8),false,(697843/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 198, 31],⟨areaIndex (2,3,8),true,(319407/1000000)⟩⟩,
   .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 27] ⟨areaIndex (2,4,9),true,(53881/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[187, 9, 225, 25, 223, 15, 196],⟨areaIndex (4,7,8),true,(28741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[186, 192, 223, 224, 28, 213, 27],⟨areaIndex (1,7,8),true,(4603/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[187, 193, 224, 225, 227, 31, 15],⟨areaIndex (3,7,8),true,(121647/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(121647/1000000)⟩, ⟨areaIndex (1,7,8),true,(4603/40000)⟩, ⟨areaIndex (4,7,8),true,(28741/250000)⟩,
   ⟨areaIndex (2,4,9),true,(53881/500000)⟩, ⟨areaIndex (2,3,8),true,(319407/1000000)⟩, ⟨areaIndex (2,3,8),false,(697843/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(719433/1000000)⟩, ⟨areaIndex (1,5,8),true,(88869/500000)⟩, ⟨areaIndex (0,4,7),true,(33797/250000)⟩,
   ⟨areaIndex (1,7,9),true,(95771/1000000)⟩, ⟨areaIndex (2,5,7),true,(123849/1000000)⟩, ⟨areaIndex (2,5,8),true,(116157/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[187, 193, 224, 8, 236, 21, 220],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 2, 218, 221, 210, 18],⟨areaIndex (2,7,9),true,(12061/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[185, 195, 11, 217, 28, 228, 24],⟨areaIndex (0,7,8),true,(12023/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[185, 194, 12, 4, 23, 202, 201],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[168, 200, 15, 8, 217, 184],⟨areaIndex (2,4,8),false,(663117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 5, 208, 17, 241, 28, 31],⟨areaIndex (0,1,7),true,(127833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 6, 209, 18, 20, 30, 13],⟨areaIndex (1,5,7),true,(242659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 9, 210, 214, 169, 32],⟨areaIndex (3,4,7),false,(128001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[27, 200, 8, 204, 31, 242, 2],⟨areaIndex (0,1,8),true,(25859/200000)⟩⟩, .regular ⟨.polynomial 17,[10, 201],⟨areaIndex (1,3,5),true,(28597/40000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 238, 227],⟨areaIndex (0,1,3),true,(313833/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 235, 202],⟨areaIndex (0,8,9),true,(30623/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(30623/100000)⟩, ⟨areaIndex (0,1,3),true,(313833/1000000)⟩, ⟨areaIndex (1,3,5),true,(28597/40000)⟩,
   ⟨areaIndex (0,1,8),true,(25859/200000)⟩, ⟨areaIndex (3,4,7),false,(128001/500000)⟩, ⟨areaIndex (1,5,7),true,(242659/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127833/1000000)⟩, ⟨areaIndex (2,4,8),false,(663117/1000000)⟩, ⟨areaIndex (3,4,7),true,(14673/125000)⟩,
   ⟨areaIndex (0,7,8),true,(12023/100000)⟩, ⟨areaIndex (2,7,9),true,(12061/100000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 19,[11, 227, 219],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 20,[230, 228, 9],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩,
   .regular ⟨.polynomial 38,[199, 231, 7],⟨areaIndex (3,5,7),false,(40907/62500)⟩⟩, .regular ⟨.polynomial 22,[218, 13, 206],⟨areaIndex (2,8,9),true,(30661/100000)⟩⟩,
   .regular ⟨.polynomial 23,[212, 16, 208],⟨areaIndex (3,5,7),true,(307647/1000000)⟩⟩, .regular ⟨.polynomial 25,[253, 225, 182, 4, 206],⟨areaIndex (1,2,5),true,(10529/62500)⟩⟩,
   .regular ⟨.polynomial 26,[5, 227, 238, 231, 184],⟨areaIndex (1,2,3),true,(15933/125000)⟩⟩, .regular ⟨.polynomial 27,[0, 2, 236, 231, 204],⟨areaIndex (2,3,7),true,(20957/200000)⟩⟩,
   .regular ⟨.polynomial 39,[232, 212, 30, 216, 5],⟨areaIndex (2,5,8),true,(7263/62500)⟩⟩, .regular ⟨.polynomial 29,[213, 2, 224, 11, 0, 238, 27],⟨areaIndex (2,5,7),true,(30979/250000)⟩⟩,
   .regular ⟨.polynomial 40,[220, 21, 25, 239, 231, 237, 184],⟨areaIndex (1,7,9),true,(95959/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 215, 238, 219, 240, 217, 15],⟨areaIndex (1,5,8),true,(88891/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(88891/500000)⟩, ⟨areaIndex (1,7,9),true,(95959/1000000)⟩, ⟨areaIndex (2,5,7),true,(30979/250000)⟩,
   ⟨areaIndex (2,5,8),true,(7263/62500)⟩, ⟨areaIndex (2,3,7),true,(20957/200000)⟩, ⟨areaIndex (1,2,3),true,(15933/125000)⟩,
   ⟨areaIndex (1,2,5),true,(10529/62500)⟩, ⟨areaIndex (3,5,7),true,(307647/1000000)⟩, ⟨areaIndex (2,8,9),true,(30661/100000)⟩,
   ⟨areaIndex (3,5,7),false,(40907/62500)⟩, ⟨areaIndex (1,3,4),true,(37923/125000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[209, 0, 220],⟨areaIndex (1,3,8),false,(719389/1000000)⟩⟩, .regular ⟨.polynomial 34,[189, 4, 221],⟨areaIndex (2,3,8),false,(10903/15625)⟩⟩,
   .regular ⟨.polynomial 35,[6, 229, 26],⟨areaIndex (2,3,8),true,(39929/125000)⟩⟩, .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [11, 22] ⟨areaIndex (2,4,9),true,(53931/500000)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[216, 222, 253, 254, 22, 243, 21],⟨areaIndex (1,7,8),true,(115113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 223, 254, 255, 257, 25, 12],⟨areaIndex (3,7,8),true,(2433/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 0, 1, 247, 250, 239, 14],⟨areaIndex (2,7,9),true,(60307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[214, 224, 8, 246, 22, 257, 19],⟨areaIndex (0,7,8),true,(120257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[196, 228, 11, 5, 245, 212],⟨areaIndex (2,4,8),false,(663061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 3, 236, 13, 269, 22, 24],⟨areaIndex (0,1,7),true,(63941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 4, 237, 14, 16, 24, 10],⟨areaIndex (1,5,7),true,(121347/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 227, 5, 231, 24, 269, 1],⟨areaIndex (0,1,8),true,(64667/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64667/500000)⟩, ⟨areaIndex (1,5,7),true,(121347/500000)⟩, ⟨areaIndex (0,1,7),true,(63941/500000)⟩,
   ⟨areaIndex (2,4,8),false,(663061/1000000)⟩, ⟨areaIndex (0,7,8),true,(120257/1000000)⟩, ⟨areaIndex (2,7,9),true,(60307/500000)⟩,
   ⟨areaIndex (3,7,8),true,(2433/20000)⟩, ⟨areaIndex (1,7,8),true,(115113/1000000)⟩, ⟨areaIndex (2,4,9),true,(53931/500000)⟩,
   ⟨areaIndex (2,3,8),true,(39929/125000)⟩, ⟨areaIndex (2,3,8),false,(10903/15625)⟩, ⟨areaIndex (1,3,8),false,(719389/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[2, 264, 253],⟨areaIndex (0,1,3),true,(156941/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 261, 228],⟨areaIndex (0,8,9),true,(306257/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[223, 255, 3],⟨areaIndex (3,5,7),false,(654477/1000000)⟩⟩, .regular ⟨.polynomial 22,[242, 8, 230],⟨areaIndex (2,8,9),true,(153307/500000)⟩⟩,
   .regular ⟨.polynomial 23,[236, 10, 232],⟨areaIndex (3,5,7),true,(6153/20000)⟩⟩, .regular ⟨.polynomial 27,[22, 0, 258, 253, 226],⟨areaIndex (2,3,7),true,(52393/500000)⟩⟩,
   .regular ⟨.polynomial 39,[254, 234, 20, 238, 3],⟨areaIndex (2,5,8),true,(1816/15625)⟩⟩, .regular ⟨.polynomial 40,[241, 42, 15, 260, 252, 258, 205],⟨areaIndex (1,7,9),true,(95989/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[208, 1, 240],⟨areaIndex (2,3,8),false,(43611/62500)⟩⟩, .support 36 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [5, 12] ⟨areaIndex (2,4,9),true,(107881/1000000)⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[229, 239, 2, 261, 10, 272, 8],⟨areaIndex (0,7,8),true,(15033/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 17, 250, 5, 283, 10, 11],⟨areaIndex (0,1,7),true,(25579/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25579/200000)⟩, ⟨areaIndex (0,7,8),true,(15033/125000)⟩, ⟨areaIndex (2,4,9),true,(107881/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(43611/62500)⟩, ⟨areaIndex (1,7,9),true,(95989/1000000)⟩, ⟨areaIndex (2,5,8),true,(1816/15625)⟩,
   ⟨areaIndex (2,3,7),true,(52393/500000)⟩, ⟨areaIndex (3,5,7),true,(6153/20000)⟩, ⟨areaIndex (2,8,9),true,(153307/500000)⟩,
   ⟨areaIndex (3,5,7),false,(654477/1000000)⟩, ⟨areaIndex (0,8,9),true,(306257/1000000)⟩, ⟨areaIndex (0,1,3),true,(156941/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[9, 240, 18, 244, 11, 282, 0],⟨areaIndex (0,1,8),true,(25869/200000)⟩⟩, .regular ⟨.polynomial 37,[2, 273, 240],⟨areaIndex (0,8,9),true,(38283/125000)⟩⟩,
   .regular ⟨.polynomial 40,[248, 49, 4, 267, 259, 265, 212],⟨areaIndex (1,7,9),true,(19199/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[234, 244, 0, 266, 2, 277, 1],⟨areaIndex (0,7,8),true,(60133/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 276, 243],⟨areaIndex (0,8,9),true,(153133/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(153133/500000)⟩, ⟨areaIndex (0,7,8),true,(60133/500000)⟩, ⟨areaIndex (1,7,9),true,(19199/200000)⟩,
   ⟨areaIndex (0,8,9),true,(38283/125000)⟩, ⟨areaIndex (0,1,8),true,(25869/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(153133/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmStage1
