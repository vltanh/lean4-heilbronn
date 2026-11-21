module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmmL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(30579/50000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(881577/1000000)), ((38039/50000),(907/1000)), ((132679/1000000),(25139/62500)), ((38039/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((618787/1000000),(86617/100000)), ((83277/200000),(667279/1000000)), ((109447/500000),(76051/125000)), ((9479/25000),(808223/1000000)), ((389051/500000),(1)), ((119863/1000000),(233637/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(125864347437/250000000000)⟩, ⟨areaIndex (4,5,9),false,(31063262463/62500000000)⟩, ⟨areaIndex (3,5,9),false,(403886757/500000000)⟩,
   ⟨areaIndex (2,5,7),false,(657832420477/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(25844741233/50000000000)⟩, ⟨areaIndex (2,3,5),false,(941766841/1000000000)⟩,
   ⟨areaIndex (1,5,7),false,(166200610781/200000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(5461100703/6250000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(824120311361/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(38039/50000)⟩, ⟨areaIndex (2,3,4),true,(24155258767/50000000000)⟩,
   ⟨areaIndex (1,5,9),true,(360523542607/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(38039/50000)⟩, ⟨areaIndex (1,3,4),true,(120319939/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(1256223433/12500000000)⟩, ⟨areaIndex (1,2,5),true,(5041194553/25000000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(46632820013/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(105510558971/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(37520944463/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (125864347437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (31063262463/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (403886757/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (657832420477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (25844741233/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941766841/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (166200610781/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (5461100703/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (824120311361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (24155258767/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (360523542607/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (120319939/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (1256223433/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (5041194553/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (46632820013/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (105510558971/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37520944463/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 1 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 9 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,5,7)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (3,7,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (5,7,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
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

def relation31 : Relation := .fan (0,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,8,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (5,7,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 2 3 5 7 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 4 0 1 3 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 34, 28],⟨areaIndex (1,2,4),true,(286497/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 22, 17],⟨areaIndex (3,5,7),false,(217887/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 31, 40, 34, 14],⟨areaIndex (2,4,9),true,(103131/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 32, 41, 34, 15],⟨areaIndex (2,5,9),true,(12897/100000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 34, 39, 36, 16],⟨areaIndex (3,4,7),true,(36339/250000)⟩⟩, .regular ⟨.polynomial 5,[41, 35, 40, 36, 3],⟨areaIndex (1,2,3),true,(324721/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[42, 36, 41, 37, 18],⟨areaIndex (3,5,7),true,(203897/1000000)⟩⟩, .regular ⟨.polynomial 6,[44, 35, 41, 39, 18],⟨areaIndex (3,4,8),true,(4063/31250)⟩⟩,
   .regular ⟨.polynomial 7,[48, 32, 44, 35, 13],⟨areaIndex (1,5,8),true,(297/3125)⟩⟩, .regular ⟨.polynomial 8,[45, 26, 0, 2, 15],⟨areaIndex (3,5,8),true,(5423/50000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 25, 43, 0, 12],⟨areaIndex (1,5,8),true,(135997/1000000)⟩⟩, .regular ⟨.polynomial 10,[42, 28, 38, 4, 14],⟨areaIndex (3,5,8),true,(136379/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(136379/1000000)⟩, ⟨areaIndex (1,5,8),true,(135997/1000000)⟩, ⟨areaIndex (3,5,8),true,(5423/50000)⟩,
   ⟨areaIndex (1,5,8),true,(297/3125)⟩, ⟨areaIndex (3,4,8),true,(4063/31250)⟩, ⟨areaIndex (3,5,7),true,(203897/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(324721/1000000)⟩, ⟨areaIndex (3,4,7),true,(36339/250000)⟩, ⟨areaIndex (2,5,9),true,(12897/100000)⟩,
   ⟨areaIndex (2,4,9),true,(103131/1000000)⟩, ⟨areaIndex (3,5,7),false,(217887/500000)⟩, ⟨areaIndex (1,2,4),true,(286497/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[43, 27, 8, 0, 14],⟨areaIndex (2,5,8),true,(109363/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 28, 36, 30, 13],⟨areaIndex (3,5,8),true,(165861/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 37, 47, 43, 21],⟨areaIndex (2,5,9),true,(34829/250000)⟩⟩, .regular ⟨.polynomial 14,[33, 9, 41, 52, 12, 50, 22],⟨areaIndex (2,4,7),true,(34001/250000)⟩⟩,
   .regular ⟨.polynomial 15,[33, 13, 31, 0, 32, 44, 20],⟨areaIndex (7,8,9),true,(93223/1000000)⟩⟩, .regular ⟨.polynomial 16,[40, 45, 2, 9, 46, 37, 22],⟨areaIndex (4,8,9),true,(1939/20000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 34, 48, 51, 53, 3, 20],⟨areaIndex (1,2,7),true,(169703/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 34, 38, 4, 47, 35, 20],⟨areaIndex (2,7,8),true,(103723/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[63, 61, 6],⟨areaIndex (0,3,5),true,(351861/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 56, 51],⟨areaIndex (1,2,3),true,(355703/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 57, 20],⟨areaIndex (1,5,7),true,(209003/500000)⟩⟩, .regular ⟨.polynomial 22,[53, 3, 45],⟨areaIndex (2,3,8),true,(289723/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(289723/1000000)⟩, ⟨areaIndex (1,5,7),true,(209003/500000)⟩, ⟨areaIndex (1,2,3),true,(355703/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(351861/1000000)⟩, ⟨areaIndex (2,7,8),true,(103723/1000000)⟩, ⟨areaIndex (1,2,7),true,(169703/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(1939/20000)⟩, ⟨areaIndex (7,8,9),true,(93223/1000000)⟩, ⟨areaIndex (2,4,7),true,(34001/250000)⟩,
   ⟨areaIndex (2,5,9),true,(34829/250000)⟩, ⟨areaIndex (3,5,8),true,(165861/1000000)⟩, ⟨areaIndex (2,5,8),true,(109363/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[11, 4, 41],⟨areaIndex (2,5,7),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 24,[47, 46, 8],⟨areaIndex (3,8,9),true,(279223/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[46, 8, 41],⟨areaIndex (4,5,9),true,(5659/20000)⟩⟩, .regular ⟨.polynomial 26,[44, 42, 10],⟨areaIndex (5,7,9),true,(279223/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (3,4,9),false,(597187/1000000)⟩⟩, .regular ⟨.polynomial 28,[54],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(355703/1000000)⟩⟩, .regular ⟨.polynomial 30,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[45, 18, 73, 75, 79, 68],⟨areaIndex (1,3,8),true,(57871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[46, 19, 74, 76, 78, 68, 10],⟨areaIndex (1,7,8),true,(129699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[46, 64, 69, 15, 44, 42],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[44, 27, 69, 2, 81, 14, 77],⟨areaIndex (0,5,8),true,(120551/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(120551/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,7,8),true,(129699/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(57871/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(355703/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(597187/1000000)⟩, ⟨areaIndex (5,7,9),true,(279223/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(5659/20000)⟩, ⟨areaIndex (3,8,9),true,(279223/1000000)⟩, ⟨areaIndex (2,5,7),true,(153043/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[1, 53, 2, 25, 74, 21, 62],⟨areaIndex (2,8,9),true,(12531/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 30, 12, 67, 5],⟨areaIndex (2,5,7),false,(610103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 24, 25, 14, 86, 85, 84],⟨areaIndex (0,1,8),true,(104407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[43, 59, 26, 67, 65, 57, 11],⟨areaIndex (7,8,9),true,(25301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 57, 20, 27, 72, 65, 35],⟨areaIndex (3,4,8),true,(161849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 59, 62, 36, 17, 69, 4],⟨areaIndex (2,7,8),true,(125399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[12, 14, 63, 35, 89, 88, 86],⟨areaIndex (0,1,7),true,(31657/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[13, 15, 64, 36, 21, 12, 81],⟨areaIndex (1,2,7),true,(217227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[14, 16, 65, 37, 14],⟨areaIndex (3,5,7),false,(207457/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[15, 17, 66, 38, 15],⟨areaIndex (5,7,9),false,(1532/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[16, 61, 20, 32, 24, 15, 84],⟨areaIndex (1,2,8),true,(217227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 7, 62, 64, 40, 70],⟨areaIndex (3,5,8),true,(170333/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(170333/1000000)⟩, ⟨areaIndex (1,2,8),true,(217227/1000000)⟩, ⟨areaIndex (5,7,9),false,(1532/3125)⟩,
   ⟨areaIndex (3,5,7),false,(207457/500000)⟩, ⟨areaIndex (1,2,7),true,(217227/1000000)⟩, ⟨areaIndex (0,1,7),true,(31657/250000)⟩,
   ⟨areaIndex (2,7,8),true,(125399/1000000)⟩, ⟨areaIndex (3,4,8),true,(161849/1000000)⟩, ⟨areaIndex (7,8,9),true,(25301/200000)⟩,
   ⟨areaIndex (0,1,8),true,(104407/1000000)⟩, ⟨areaIndex (2,5,7),false,(610103/1000000)⟩, ⟨areaIndex (2,8,9),true,(12531/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[91, 12, 0],⟨areaIndex (0,3,5),true,(95971/250000)⟩⟩, .regular ⟨.polynomial 32,[5, 84, 79],⟨areaIndex (1,2,3),true,(403227/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 84, 78],⟨areaIndex (1,2,4),true,(403227/1000000)⟩⟩, .regular ⟨.polynomial 33,[81, 9, 73],⟨areaIndex (2,3,8),true,(311399/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[74, 73, 12],⟨areaIndex (3,8,9),true,(62501/200000)⟩⟩, .regular ⟨.polynomial 35,[70, 68, 13],⟨areaIndex (5,7,9),true,(62501/200000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 83, 92, 85, 66],⟨areaIndex (2,5,9),true,(29923/200000)⟩⟩, .regular ⟨.polynomial 36,[24, 78, 91, 0, 23],⟨areaIndex (1,5,9),true,(12427/31250)⟩⟩,
   .regular ⟨.polynomial 9,[92, 71, 0, 8, 26],⟨areaIndex (1,5,8),true,(87969/500000)⟩⟩, .regular ⟨.polynomial 11,[88, 72, 2, 9, 27],⟨areaIndex (2,5,8),true,(122261/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[51, 96, 4, 8, 79, 27, 28],⟨areaIndex (1,2,7),true,(226203/1000000)⟩⟩, .regular ⟨.polynomial 38,[106, 87, 102, 8, 20, 91, 73],⟨areaIndex (1,3,8),true,(63939/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(63939/500000)⟩, ⟨areaIndex (1,2,7),true,(226203/1000000)⟩, ⟨areaIndex (2,5,8),true,(122261/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(87969/500000)⟩, ⟨areaIndex (1,5,9),true,(12427/31250)⟩, ⟨areaIndex (2,5,9),true,(29923/200000)⟩,
   ⟨areaIndex (5,7,9),true,(62501/200000)⟩, ⟨areaIndex (3,8,9),true,(62501/200000)⟩, ⟨areaIndex (2,3,8),true,(311399/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(403227/1000000)⟩, ⟨areaIndex (1,2,3),true,(403227/1000000)⟩, ⟨areaIndex (0,3,5),true,(95971/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[83, 88, 5, 19, 89, 80, 28],⟨areaIndex (4,8,9),true,(107393/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 96, 91],⟨areaIndex (1,2,3),true,(412203/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[98, 97, 17],⟨areaIndex (1,5,7),true,(219433/500000)⟩⟩, .regular ⟨.polynomial 39,[33, 84, 9],⟨areaIndex (3,5,7),false,(5963/15625)⟩⟩,
   .regular ⟨.polynomial 25,[84, 3, 79],⟨areaIndex (4,5,9),true,(293393/1000000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(73343/125000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(412203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[80, 19, 31, 110, 24, 102, 4],⟨areaIndex (1,7,8),true,(68027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[80, 98, 103, 9, 1, 36],⟨areaIndex (2,5,7),false,(152169/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[78, 28, 103, 9, 115, 20, 111],⟨areaIndex (0,5,8),true,(3099/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[35, 87, 2, 13, 108, 15, 96],⟨areaIndex (2,8,9),true,(51147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[39, 23, 13, 19, 119, 118, 117],⟨areaIndex (0,1,8),true,(13219/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(13219/125000)⟩, ⟨areaIndex (2,8,9),true,(51147/500000)⟩, ⟨areaIndex (0,5,8),true,(3099/25000)⟩,
   ⟨areaIndex (2,5,7),false,(152169/250000)⟩, ⟨areaIndex (1,7,8),true,(68027/500000)⟩, ⟨areaIndex (1,2,5),true,(412203/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(73343/125000)⟩, ⟨areaIndex (4,5,9),true,(293393/1000000)⟩, ⟨areaIndex (3,5,7),false,(5963/15625)⟩,
   ⟨areaIndex (1,5,7),true,(219433/500000)⟩, ⟨areaIndex (1,2,3),true,(412203/1000000)⟩, ⟨areaIndex (4,8,9),true,(107393/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[76, 92, 14, 100, 98, 90, 18],⟨areaIndex (7,8,9),true,(132493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 90, 31, 15, 105, 98, 68],⟨areaIndex (3,4,8),true,(2039/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[8, 92, 95, 69, 22, 102, 3],⟨areaIndex (2,7,8),true,(129919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[45, 21, 96, 68, 122, 121, 119],⟨areaIndex (0,1,7),true,(32657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[46, 22, 97, 69, 14, 9, 114],⟨areaIndex (1,2,7),true,(128721/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[47, 92, 24, 29, 15, 10, 115],⟨areaIndex (1,2,8),true,(128721/500000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 8, 30],⟨areaIndex (0,3,5),true,(387293/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 114, 109],⟨areaIndex (1,2,3),true,(221721/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 114, 108],⟨areaIndex (1,2,4),true,(221721/500000)⟩⟩, .regular ⟨.polynomial 33,[111, 6, 103],⟨areaIndex (2,3,8),true,(315919/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[104, 103, 9],⟨areaIndex (3,8,9),true,(318493/1000000)⟩⟩, .regular ⟨.polynomial 35,[100, 98, 10],⟨areaIndex (5,7,9),true,(318493/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(318493/1000000)⟩, ⟨areaIndex (3,8,9),true,(318493/1000000)⟩, ⟨areaIndex (2,3,8),true,(315919/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(221721/500000)⟩, ⟨areaIndex (1,2,3),true,(221721/500000)⟩, ⟨areaIndex (0,3,5),true,(387293/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(128721/500000)⟩, ⟨areaIndex (1,2,7),true,(128721/500000)⟩, ⟨areaIndex (0,1,7),true,(32657/250000)⟩,
   ⟨areaIndex (2,7,8),true,(129919/1000000)⟩, ⟨areaIndex (3,4,8),true,(2039/12500)⟩, ⟨areaIndex (7,8,9),true,(132493/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[17, 113, 122, 115, 96],⟨areaIndex (2,5,9),true,(78593/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 108, 121, 0, 53],⟨areaIndex (1,5,9),true,(223623/500000)⟩⟩,
   .regular ⟨.polynomial 9,[122, 101, 0, 38, 56],⟨areaIndex (1,5,8),true,(46667/250000)⟩⟩, .regular ⟨.polynomial 11,[118, 102, 2, 39, 57],⟨areaIndex (2,5,8),true,(1239/10000)⟩⟩,
   .regular ⟨.polynomial 38,[135, 116, 131, 7, 16, 120, 102],⟨areaIndex (1,3,8),true,(33301/250000)⟩⟩, .regular ⟨.polynomial 16,[112, 117, 4, 15, 118, 109, 57],⟨areaIndex (4,8,9),true,(27241/250000)⟩⟩,
   .regular ⟨.polynomial 21,[126, 125, 26],⟨areaIndex (1,5,7),true,(118037/250000)⟩⟩, .regular ⟨.polynomial 39,[61, 112, 7],⟨areaIndex (3,5,7),false,(93911/250000)⟩⟩,
   .regular ⟨.polynomial 25,[112, 2, 107],⟨areaIndex (4,5,9),true,(73741/250000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(585173/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(221721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[108, 47, 25, 138, 19, 130, 4],⟨areaIndex (1,7,8),true,(17543/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(17543/125000)⟩, ⟨areaIndex (1,2,5),true,(221721/500000)⟩, ⟨areaIndex (3,4,9),false,(585173/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(73741/250000)⟩, ⟨areaIndex (3,5,7),false,(93911/250000)⟩, ⟨areaIndex (1,5,7),true,(118037/250000)⟩,
   ⟨areaIndex (4,8,9),true,(27241/250000)⟩, ⟨areaIndex (1,3,8),true,(33301/250000)⟩, ⟨areaIndex (2,5,8),true,(1239/10000)⟩,
   ⟨areaIndex (1,5,8),true,(46667/250000)⟩, ⟨areaIndex (1,5,9),true,(223623/500000)⟩, ⟨areaIndex (2,5,9),true,(78593/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[108, 126, 131, 19, 1, 64],⟨areaIndex (2,5,7),false,(60449/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[106, 23, 131, 8, 143, 18, 139],⟨areaIndex (0,5,8),true,(62161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[63, 115, 2, 11, 136, 13, 124],⟨areaIndex (2,8,9),true,(103869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[67, 51, 11, 17, 147, 146, 145],⟨areaIndex (0,1,8),true,(105923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[104, 120, 12, 128, 126, 118, 16],⟨areaIndex (7,8,9),true,(13357/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 118, 26, 13, 133, 126, 96],⟨areaIndex (3,4,8),true,(40937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[8, 120, 123, 97, 20, 130, 3],⟨areaIndex (2,7,8),true,(131127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[73, 19, 124, 96, 150, 149, 147],⟨areaIndex (0,1,7),true,(131347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[74, 20, 125, 97, 24, 9, 142],⟨areaIndex (1,2,7),true,(276201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[75, 120, 22, 57, 25, 10, 143],⟨areaIndex (1,2,8),true,(276201/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[149, 8, 58],⟨areaIndex (0,3,5),true,(77531/200000)⟩⟩, .regular ⟨.polynomial 32,[2, 142, 137],⟨areaIndex (1,2,3),true,(462201/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(462201/1000000)⟩, ⟨areaIndex (0,3,5),true,(77531/200000)⟩, ⟨areaIndex (1,2,8),true,(276201/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(276201/1000000)⟩, ⟨areaIndex (0,1,7),true,(131347/1000000)⟩, ⟨areaIndex (2,7,8),true,(131127/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(40937/250000)⟩, ⟨areaIndex (7,8,9),true,(13357/100000)⟩, ⟨areaIndex (0,1,8),true,(105923/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(103869/1000000)⟩, ⟨areaIndex (0,5,8),true,(62161/500000)⟩, ⟨areaIndex (2,5,7),false,(60449/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[2, 142, 136],⟨areaIndex (1,2,4),true,(462201/1000000)⟩⟩, .regular ⟨.polynomial 33,[139, 6, 131],⟨areaIndex (2,3,8),true,(317127/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[132, 131, 9],⟨areaIndex (3,8,9),true,(31957/100000)⟩⟩, .regular ⟨.polynomial 35,[128, 126, 10],⟨areaIndex (5,7,9),true,(31957/100000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 141, 150, 143, 124],⟨areaIndex (2,5,9),true,(40343/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 136, 149, 0, 81],⟨areaIndex (1,5,9),true,(23733/50000)⟩⟩,
   .regular ⟨.polynomial 9,[150, 129, 0, 66, 84],⟨areaIndex (1,5,8),true,(963/5000)⟩⟩, .regular ⟨.polynomial 11,[146, 130, 2, 67, 85],⟨areaIndex (2,5,8),true,(62403/500000)⟩⟩,
   .regular ⟨.polynomial 38,[163, 144, 159, 7, 16, 148, 130],⟨areaIndex (1,3,8),true,(135421/1000000)⟩⟩, .regular ⟨.polynomial 16,[140, 145, 4, 15, 146, 137, 85],⟨areaIndex (4,8,9),true,(109829/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[154, 153, 26],⟨areaIndex (1,5,7),true,(59767/125000)⟩⟩, .regular ⟨.polynomial 39,[89, 140, 7],⟨areaIndex (3,5,7),false,(374567/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(374567/1000000)⟩, ⟨areaIndex (1,5,7),true,(59767/125000)⟩, ⟨areaIndex (4,8,9),true,(109829/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(135421/1000000)⟩, ⟨areaIndex (2,5,8),true,(62403/500000)⟩, ⟨areaIndex (1,5,8),true,(963/5000)⟩,
   ⟨areaIndex (1,5,9),true,(23733/50000)⟩, ⟨areaIndex (2,5,9),true,(40343/250000)⟩, ⟨areaIndex (5,7,9),true,(31957/100000)⟩,
   ⟨areaIndex (3,8,9),true,(31957/100000)⟩, ⟨areaIndex (2,3,8),true,(317127/1000000)⟩, ⟨areaIndex (1,2,4),true,(462201/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[140, 2, 135],⟨areaIndex (4,5,9),true,(295829/1000000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(146077/250000)⟩⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(462201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[136, 75, 25, 166, 19, 158, 4],⟨areaIndex (1,7,8),true,(35279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[136, 154, 159, 19, 1, 92],⟨areaIndex (2,5,7),false,(75247/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[134, 23, 159, 8, 171, 18, 167],⟨areaIndex (0,5,8),true,(124361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[91, 143, 2, 11, 164, 13, 152],⟨areaIndex (2,8,9),true,(104641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[95, 79, 11, 17, 175, 174, 173],⟨areaIndex (0,1,8),true,(106017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[132, 148, 12, 156, 154, 146, 16],⟨areaIndex (7,8,9),true,(33441/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 146, 26, 13, 161, 154, 124],⟨areaIndex (3,4,8),true,(82061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[8, 148, 151, 125, 20, 158, 3],⟨areaIndex (2,7,8),true,(8223/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[101, 19, 152, 124, 178, 177, 175],⟨areaIndex (0,1,7),true,(131477/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(131477/1000000)⟩, ⟨areaIndex (2,7,8),true,(8223/62500)⟩, ⟨areaIndex (3,4,8),true,(82061/500000)⟩,
   ⟨areaIndex (7,8,9),true,(33441/250000)⟩, ⟨areaIndex (0,1,8),true,(106017/1000000)⟩, ⟨areaIndex (2,8,9),true,(104641/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(124361/1000000)⟩, ⟨areaIndex (2,5,7),false,(75247/125000)⟩, ⟨areaIndex (1,7,8),true,(35279/250000)⟩,
   ⟨areaIndex (1,2,5),true,(462201/1000000)⟩, ⟨areaIndex (3,4,9),false,(146077/250000)⟩, ⟨areaIndex (4,5,9),true,(295829/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[102, 20, 153, 125, 24, 9, 170],⟨areaIndex (1,2,7),true,(286513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[103, 148, 22, 85, 25, 10, 171],⟨areaIndex (1,2,8),true,(286513/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[177, 8, 86],⟨areaIndex (0,3,5),true,(193847/500000)⟩⟩, .regular ⟨.polynomial 32,[2, 170, 165],⟨areaIndex (1,2,3),true,(472513/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 170, 164],⟨areaIndex (1,2,4),true,(472513/1000000)⟩⟩, .regular ⟨.polynomial 33,[167, 6, 159],⟨areaIndex (2,3,8),true,(4962/15625)⟩⟩,
   .regular ⟨.polynomial 34,[160, 159, 9],⟨areaIndex (3,8,9),true,(79941/250000)⟩⟩, .regular ⟨.polynomial 35,[156, 154, 10],⟨areaIndex (5,7,9),true,(79941/250000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 169, 178, 171, 152],⟨areaIndex (2,5,9),true,(81943/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 164, 177, 0, 109],⟨areaIndex (1,5,9),true,(491123/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[178, 157, 0, 94, 112],⟨areaIndex (1,5,8),true,(98081/500000)⟩⟩, .regular ⟨.polynomial 11,[174, 158, 2, 95, 113],⟨areaIndex (2,5,8),true,(2507/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(2507/20000)⟩, ⟨areaIndex (1,5,8),true,(98081/500000)⟩, ⟨areaIndex (1,5,9),true,(491123/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(81943/500000)⟩, ⟨areaIndex (5,7,9),true,(79941/250000)⟩, ⟨areaIndex (3,8,9),true,(79941/250000)⟩,
   ⟨areaIndex (2,3,8),true,(4962/15625)⟩, ⟨areaIndex (1,2,4),true,(472513/1000000)⟩, ⟨areaIndex (1,2,3),true,(472513/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(193847/500000)⟩, ⟨areaIndex (1,2,8),true,(286513/1000000)⟩, ⟨areaIndex (1,2,7),true,(286513/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[191, 172, 187, 7, 16, 176, 158],⟨areaIndex (1,3,8),true,(427/3125)⟩⟩, .regular ⟨.polynomial 16,[168, 173, 4, 15, 174, 165, 113],⟨areaIndex (4,8,9),true,(2207/20000)⟩⟩,
   .regular ⟨.polynomial 21,[182, 181, 26],⟨areaIndex (1,5,7),true,(479213/1000000)⟩⟩, .regular ⟨.polynomial 39,[117, 168, 7],⟨areaIndex (3,5,7),false,(374373/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[168, 2, 163],⟨areaIndex (4,5,9),true,(5927/20000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(583787/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(472513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[164, 103, 25, 194, 19, 186, 4],⟨areaIndex (1,7,8),true,(28251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[164, 182, 187, 19, 1, 120],⟨areaIndex (2,5,7),false,(120119/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[165, 183, 188, 20, 11, 12, 123],⟨areaIndex (5,7,9),false,(488401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[163, 24, 188, 9, 200, 19, 196],⟨areaIndex (0,5,8),true,(24873/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[120, 172, 3, 12, 193, 14, 181],⟨areaIndex (2,8,9),true,(105081/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(105081/1000000)⟩, ⟨areaIndex (0,5,8),true,(24873/200000)⟩, ⟨areaIndex (5,7,9),false,(488401/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(120119/200000)⟩, ⟨areaIndex (1,7,8),true,(28251/200000)⟩, ⟨areaIndex (1,2,5),true,(472513/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(583787/1000000)⟩, ⟨areaIndex (4,5,9),true,(5927/20000)⟩, ⟨areaIndex (3,5,7),false,(374373/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(479213/1000000)⟩, ⟨areaIndex (4,8,9),true,(2207/20000)⟩, ⟨areaIndex (1,3,8),true,(427/3125)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 108, 12, 18, 204, 203, 202],⟨areaIndex (0,1,8),true,(53037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[161, 177, 13, 185, 183, 175, 17],⟨areaIndex (7,8,9),true,(133799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 175, 27, 14, 190, 183, 153],⟨areaIndex (3,4,8),true,(164333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[9, 177, 180, 154, 21, 187, 3],⟨areaIndex (2,7,8),true,(65891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[130, 20, 181, 153, 207, 206, 204],⟨areaIndex (0,1,7),true,(263/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[131, 21, 182, 154, 25, 10, 199],⟨areaIndex (1,2,7),true,(292011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[132, 177, 23, 114, 26, 11, 200],⟨areaIndex (1,2,8),true,(292011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 178, 180, 156, 186],⟨areaIndex (3,5,8),true,(6839/40000)⟩⟩,
   .regular ⟨.polynomial 31,[207, 9, 0],⟨areaIndex (0,3,5),true,(19417/50000)⟩⟩, .regular ⟨.polynomial 32,[3, 200, 195],⟨areaIndex (1,2,3),true,(478011/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 200, 194],⟨areaIndex (1,2,4),true,(478011/1000000)⟩⟩, .regular ⟨.polynomial 33,[197, 7, 189],⟨areaIndex (2,3,8),true,(158891/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(158891/500000)⟩, ⟨areaIndex (1,2,4),true,(478011/1000000)⟩, ⟨areaIndex (1,2,3),true,(478011/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(19417/50000)⟩, ⟨areaIndex (3,5,8),true,(6839/40000)⟩, ⟨areaIndex (1,2,8),true,(292011/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(292011/1000000)⟩, ⟨areaIndex (0,1,7),true,(263/2000)⟩, ⟨areaIndex (2,7,8),true,(65891/500000)⟩,
   ⟨areaIndex (3,4,8),true,(164333/1000000)⟩, ⟨areaIndex (7,8,9),true,(133799/1000000)⟩, ⟨areaIndex (0,1,8),true,(53037/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[190, 189, 10],⟨areaIndex (3,8,9),true,(319799/1000000)⟩⟩, .regular ⟨.polynomial 35,[186, 184, 11],⟨areaIndex (5,7,9),true,(319799/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 199, 208, 201, 182],⟨areaIndex (2,5,9),true,(41317/250000)⟩⟩, .regular ⟨.polynomial 36,[20, 194, 207, 0, 139],⟨areaIndex (1,5,9),true,(125043/250000)⟩⟩,
   .regular ⟨.polynomial 9,[208, 187, 0, 8, 142],⟨areaIndex (1,5,8),true,(3102/15625)⟩⟩, .regular ⟨.polynomial 11,[204, 188, 2, 9, 143],⟨areaIndex (2,5,8),true,(125783/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[221, 202, 217, 7, 17, 206, 188],⟨areaIndex (1,3,8),true,(68647/500000)⟩⟩, .regular ⟨.polynomial 16,[198, 203, 4, 16, 204, 195, 143],⟨areaIndex (4,8,9),true,(110639/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[212, 211, 28],⟨areaIndex (1,5,7),true,(479407/1000000)⟩⟩, .regular ⟨.polynomial 39,[147, 198, 7],⟨areaIndex (3,5,7),false,(187169/500000)⟩⟩,
   .regular ⟨.polynomial 25,[198, 2, 193],⟨areaIndex (4,5,9),true,(296639/1000000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(291749/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(291749/500000)⟩, ⟨areaIndex (4,5,9),true,(296639/1000000)⟩, ⟨areaIndex (3,5,7),false,(187169/500000)⟩,
   ⟨areaIndex (1,5,7),true,(479407/1000000)⟩, ⟨areaIndex (4,8,9),true,(110639/1000000)⟩, ⟨areaIndex (1,3,8),true,(68647/500000)⟩,
   ⟨areaIndex (2,5,8),true,(125783/1000000)⟩, ⟨areaIndex (1,5,8),true,(3102/15625)⟩, ⟨areaIndex (1,5,9),true,(125043/250000)⟩,
   ⟨areaIndex (2,5,9),true,(41317/250000)⟩, ⟨areaIndex (5,7,9),true,(319799/1000000)⟩, ⟨areaIndex (3,8,9),true,(319799/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(478011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[194, 17, 26, 224, 20, 216, 4],⟨areaIndex (1,7,8),true,(35327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[194, 212, 217, 20, 1, 150],⟨areaIndex (2,5,7),false,(299929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[195, 213, 218, 21, 11, 12, 153],⟨areaIndex (5,7,9),false,(487003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[193, 25, 218, 9, 230, 19, 226],⟨areaIndex (0,5,8),true,(62217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[150, 202, 3, 12, 223, 14, 211],⟨areaIndex (2,8,9),true,(105321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[154, 22, 12, 18, 234, 233, 232],⟨areaIndex (0,1,8),true,(106119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[191, 207, 13, 215, 213, 205, 17],⟨areaIndex (7,8,9),true,(26761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 205, 28, 14, 220, 213, 183],⟨areaIndex (3,4,8),true,(164459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[9, 207, 210, 184, 21, 217, 3],⟨areaIndex (2,7,8),true,(26379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[160, 20, 211, 183, 237, 236, 234],⟨areaIndex (0,1,7),true,(8219/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[161, 21, 212, 184, 25, 10, 229],⟨areaIndex (1,2,7),true,(294911/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(294911/1000000)⟩, ⟨areaIndex (0,1,7),true,(8219/62500)⟩, ⟨areaIndex (2,7,8),true,(26379/200000)⟩,
   ⟨areaIndex (3,4,8),true,(164459/1000000)⟩, ⟨areaIndex (7,8,9),true,(26761/200000)⟩, ⟨areaIndex (0,1,8),true,(106119/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(105321/1000000)⟩, ⟨areaIndex (0,5,8),true,(62217/500000)⟩, ⟨areaIndex (5,7,9),false,(487003/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(299929/500000)⟩, ⟨areaIndex (1,7,8),true,(35327/250000)⟩, ⟨areaIndex (1,2,5),true,(478011/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[162, 207, 23, 28, 26, 11, 230],⟨areaIndex (1,2,8),true,(294911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 208, 210, 186, 216],⟨areaIndex (3,5,8),true,(34293/200000)⟩⟩,
   .regular ⟨.polynomial 31,[237, 9, 0],⟨areaIndex (0,3,5),true,(388899/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 230, 225],⟨areaIndex (1,2,3),true,(480911/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 230, 224],⟨areaIndex (1,2,4),true,(480911/1000000)⟩⟩, .regular ⟨.polynomial 33,[227, 7, 219],⟨areaIndex (2,3,8),true,(63579/200000)⟩⟩,
   .regular ⟨.polynomial 34,[220, 219, 10],⟨areaIndex (3,8,9),true,(63961/200000)⟩⟩, .regular ⟨.polynomial 35,[216, 214, 11],⟨areaIndex (5,7,9),true,(63961/200000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 229, 238, 231, 212],⟨areaIndex (2,5,9),true,(33201/200000)⟩⟩, .regular ⟨.polynomial 36,[20, 224, 237, 0, 169],⟨areaIndex (1,5,9),true,(504997/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[238, 217, 0, 8, 172],⟨areaIndex (1,5,8),true,(199891/1000000)⟩⟩, .regular ⟨.polynomial 11,[234, 218, 2, 9, 173],⟨areaIndex (2,5,8),true,(126047/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(126047/1000000)⟩, ⟨areaIndex (1,5,8),true,(199891/1000000)⟩, ⟨areaIndex (1,5,9),true,(504997/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(33201/200000)⟩, ⟨areaIndex (5,7,9),true,(63961/200000)⟩, ⟨areaIndex (3,8,9),true,(63961/200000)⟩,
   ⟨areaIndex (2,3,8),true,(63579/200000)⟩, ⟨areaIndex (1,2,4),true,(480911/1000000)⟩, ⟨areaIndex (1,2,3),true,(480911/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(388899/1000000)⟩, ⟨areaIndex (3,5,8),true,(34293/200000)⟩, ⟨areaIndex (1,2,8),true,(294911/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[251, 232, 247, 7, 17, 236, 218],⟨areaIndex (1,3,8),true,(8603/62500)⟩⟩, .regular ⟨.polynomial 16,[228, 233, 4, 16, 234, 225, 173],⟨areaIndex (4,8,9),true,(27699/250000)⟩⟩,
   .regular ⟨.polynomial 21,[242, 241, 28],⟨areaIndex (1,5,7),true,(239721/500000)⟩⟩, .regular ⟨.polynomial 39,[177, 228, 7],⟨areaIndex (3,5,7),false,(93583/250000)⟩⟩,
   .regular ⟨.polynomial 25,[228, 2, 223],⟨areaIndex (4,5,9),true,(74199/250000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(583341/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(480911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[224, 17, 26, 254, 20, 246, 4],⟨areaIndex (1,7,8),true,(70667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[224, 242, 247, 20, 1, 180],⟨areaIndex (2,5,7),false,(599469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[225, 243, 248, 21, 11, 12, 183],⟨areaIndex (5,7,9),false,(243129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[223, 25, 248, 9, 260, 19, 256],⟨areaIndex (0,5,8),true,(124493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[180, 232, 3, 12, 253, 14, 241],⟨areaIndex (2,8,9),true,(105449/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(105449/1000000)⟩, ⟨areaIndex (0,5,8),true,(124493/1000000)⟩, ⟨areaIndex (5,7,9),false,(243129/500000)⟩,
   ⟨areaIndex (2,5,7),false,(599469/1000000)⟩, ⟨areaIndex (1,7,8),true,(70667/500000)⟩, ⟨areaIndex (1,2,5),true,(480911/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(583341/1000000)⟩, ⟨areaIndex (4,5,9),true,(74199/250000)⟩, ⟨areaIndex (3,5,7),false,(93583/250000)⟩,
   ⟨areaIndex (1,5,7),true,(239721/500000)⟩, ⟨areaIndex (4,8,9),true,(27699/250000)⟩, ⟨areaIndex (1,3,8),true,(8603/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[184, 22, 12, 18, 264, 263, 262],⟨areaIndex (0,1,8),true,(106147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[221, 237, 13, 245, 243, 235, 17],⟨areaIndex (7,8,9),true,(66903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 235, 28, 14, 250, 243, 213],⟨areaIndex (3,4,8),true,(10283/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[9, 237, 240, 214, 21, 247, 3],⟨areaIndex (2,7,8),true,(32989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[190, 20, 241, 213, 267, 266, 264],⟨areaIndex (0,1,7),true,(26301/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[191, 21, 242, 214, 25, 10, 259],⟨areaIndex (1,2,7),true,(59287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[192, 237, 23, 28, 26, 11, 260],⟨areaIndex (1,2,8),true,(59287/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 238, 240, 216, 246],⟨areaIndex (3,5,8),true,(10733/62500)⟩⟩,
   .regular ⟨.polynomial 31,[267, 9, 0],⟨areaIndex (0,3,5),true,(389221/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 260, 255],⟨areaIndex (1,2,3),true,(96487/200000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 260, 254],⟨areaIndex (1,2,4),true,(96487/200000)⟩⟩, .regular ⟨.polynomial 33,[257, 7, 249],⟨areaIndex (2,3,8),true,(79489/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(79489/250000)⟩, ⟨areaIndex (1,2,4),true,(96487/200000)⟩, ⟨areaIndex (1,2,3),true,(96487/200000)⟩,
   ⟨areaIndex (0,3,5),true,(389221/1000000)⟩, ⟨areaIndex (3,5,8),true,(10733/62500)⟩, ⟨areaIndex (1,2,8),true,(59287/200000)⟩,
   ⟨areaIndex (1,2,7),true,(59287/200000)⟩, ⟨areaIndex (0,1,7),true,(26301/200000)⟩, ⟨areaIndex (2,7,8),true,(32989/250000)⟩,
   ⟨areaIndex (3,4,8),true,(10283/62500)⟩, ⟨areaIndex (7,8,9),true,(66903/500000)⟩, ⟨areaIndex (0,1,8),true,(106147/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[250, 249, 10],⟨areaIndex (3,8,9),true,(159903/500000)⟩⟩, .regular ⟨.polynomial 35,[246, 244, 11],⟨areaIndex (5,7,9),true,(159903/500000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 259, 268, 261, 242],⟨areaIndex (2,5,9),true,(166393/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 254, 267, 0, 199],⟨areaIndex (1,5,9),true,(253771/500000)⟩⟩,
   .regular ⟨.polynomial 9,[268, 247, 0, 8, 202],⟨areaIndex (1,5,8),true,(40123/200000)⟩⟩, .regular ⟨.polynomial 11,[264, 248, 2, 9, 203],⟨areaIndex (2,5,8),true,(126187/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[281, 262, 277, 7, 17, 266, 248],⟨areaIndex (1,3,8),true,(34459/250000)⟩⟩, .regular ⟨.polynomial 16,[258, 263, 4, 16, 264, 255, 203],⟨areaIndex (4,8,9),true,(110879/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[272, 271, 28],⟨areaIndex (1,5,7),true,(59931/125000)⟩⟩, .regular ⟨.polynomial 39,[207, 258, 7],⟨areaIndex (3,5,7),false,(374331/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[258, 2, 253],⟨areaIndex (4,5,9),true,(296879/1000000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(291629/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(291629/500000)⟩, ⟨areaIndex (4,5,9),true,(296879/1000000)⟩, ⟨areaIndex (3,5,7),false,(374331/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(59931/125000)⟩, ⟨areaIndex (4,8,9),true,(110879/1000000)⟩, ⟨areaIndex (1,3,8),true,(34459/250000)⟩,
   ⟨areaIndex (2,5,8),true,(126187/1000000)⟩, ⟨areaIndex (1,5,8),true,(40123/200000)⟩, ⟨areaIndex (1,5,9),true,(253771/500000)⟩,
   ⟨areaIndex (2,5,9),true,(166393/1000000)⟩, ⟨areaIndex (5,7,9),true,(159903/500000)⟩, ⟨areaIndex (3,8,9),true,(159903/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(96487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[254, 17, 26, 284, 20, 276, 4],⟨areaIndex (1,7,8),true,(141347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[254, 272, 277, 20, 1, 210],⟨areaIndex (2,5,7),false,(119853/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[255, 273, 278, 21, 11, 12, 213],⟨areaIndex (5,7,9),false,(97173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[253, 25, 278, 9, 290, 19, 286],⟨areaIndex (0,5,8),true,(7783/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[210, 262, 3, 12, 283, 14, 271],⟨areaIndex (2,8,9),true,(105517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[214, 22, 12, 18, 294, 293, 292],⟨areaIndex (0,1,8),true,(106161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[251, 267, 13, 275, 273, 265, 17],⟨areaIndex (7,8,9),true,(133807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 265, 28, 14, 280, 273, 243],⟨areaIndex (3,4,8),true,(32913/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[9, 267, 270, 244, 21, 277, 3],⟨areaIndex (2,7,8),true,(32997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[220, 20, 271, 243, 24, 9, 288],⟨areaIndex (1,2,7),true,(59447/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[221, 266, 22, 27, 25, 10, 289],⟨areaIndex (1,2,8),true,(59447/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(59447/200000)⟩, ⟨areaIndex (1,2,7),true,(59447/200000)⟩, ⟨areaIndex (2,7,8),true,(32997/250000)⟩,
   ⟨areaIndex (3,4,8),true,(32913/200000)⟩, ⟨areaIndex (7,8,9),true,(133807/1000000)⟩, ⟨areaIndex (0,1,8),true,(106161/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(105517/1000000)⟩, ⟨areaIndex (0,5,8),true,(7783/62500)⟩, ⟨areaIndex (5,7,9),false,(97173/200000)⟩,
   ⟨areaIndex (2,5,7),false,(119853/200000)⟩, ⟨areaIndex (1,7,8),true,(141347/1000000)⟩, ⟨areaIndex (1,2,5),true,(96487/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 4, 267, 269, 245, 275],⟨areaIndex (3,5,8),true,(171867/1000000)⟩⟩, .regular ⟨.polynomial 31,[296, 8, 0],⟨areaIndex (0,3,5),true,(77879/200000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 289, 284],⟨areaIndex (1,2,3),true,(96647/200000)⟩⟩, .regular ⟨.polynomial 0,[3, 289, 283],⟨areaIndex (1,2,4),true,(96647/200000)⟩⟩,
   .regular ⟨.polynomial 33,[286, 6, 278],⟨areaIndex (2,3,8),true,(79497/250000)⟩⟩, .regular ⟨.polynomial 34,[279, 278, 9],⟨areaIndex (3,8,9),true,(319807/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[275, 273, 10],⟨areaIndex (5,7,9),true,(319807/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 288, 297, 290, 271],⟨areaIndex (2,5,9),true,(166597/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 283, 296, 0, 228],⟨areaIndex (1,5,9),true,(508879/1000000)⟩⟩, .regular ⟨.polynomial 9,[297, 276, 0, 8, 231],⟨areaIndex (1,5,8),true,(50249/250000)⟩⟩,
   .regular ⟨.polynomial 38,[309, 290, 305, 6, 15, 294, 276],⟨areaIndex (1,3,8),true,(68967/500000)⟩⟩, .regular ⟨.polynomial 16,[286, 291, 3, 14, 292, 283, 231],⟨areaIndex (4,8,9),true,(55461/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(55461/500000)⟩, ⟨areaIndex (1,3,8),true,(68967/500000)⟩, ⟨areaIndex (1,5,8),true,(50249/250000)⟩,
   ⟨areaIndex (1,5,9),true,(508879/1000000)⟩, ⟨areaIndex (2,5,9),true,(166597/1000000)⟩, ⟨areaIndex (5,7,9),true,(319807/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(319807/1000000)⟩, ⟨areaIndex (2,3,8),true,(79497/250000)⟩, ⟨areaIndex (1,2,4),true,(96647/200000)⟩,
   ⟨areaIndex (1,2,3),true,(96647/200000)⟩, ⟨areaIndex (0,3,5),true,(77879/200000)⟩, ⟨areaIndex (3,5,8),true,(171867/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[300, 299, 26],⟨areaIndex (1,5,7),true,(479449/1000000)⟩⟩, .regular ⟨.polynomial 40,[235, 7, 280],⟨areaIndex (3,5,8),false,(37433/100000)⟩⟩,
   .regular ⟨.polynomial 25,[286, 2, 281],⟨areaIndex (4,5,9),true,(148461/500000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (3,4,9),false,(116643/200000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(96647/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[282, 16, 24, 312, 48, 304, 4],⟨areaIndex (1,7,8),true,(141353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[282, 300, 305, 19, 9, 10, 240],⟨areaIndex (5,7,9),false,(242829/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[280, 22, 305, 8, 317, 17, 313],⟨areaIndex (0,5,8),true,(62273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[237, 289, 2, 10, 310, 12, 298],⟨areaIndex (2,8,9),true,(6597/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[5, 291, 294, 268, 16, 301, 0],⟨areaIndex (2,7,8),true,(26401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[244, 15, 295, 267, 19, 5, 312],⟨areaIndex (1,2,7),true,(59531/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 27, 290, 292, 268, 298],⟨areaIndex (3,5,8),true,(8597/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(8597/50000)⟩, ⟨areaIndex (1,2,7),true,(59531/200000)⟩, ⟨areaIndex (2,7,8),true,(26401/200000)⟩,
   ⟨areaIndex (2,8,9),true,(6597/62500)⟩, ⟨areaIndex (0,5,8),true,(62273/500000)⟩, ⟨areaIndex (5,7,9),false,(242829/500000)⟩,
   ⟨areaIndex (1,7,8),true,(141353/1000000)⟩, ⟨areaIndex (1,2,5),true,(96647/200000)⟩, ⟨areaIndex (3,4,9),false,(116643/200000)⟩,
   ⟨areaIndex (4,5,9),true,(148461/500000)⟩, ⟨areaIndex (3,5,8),false,(37433/100000)⟩, ⟨areaIndex (1,5,7),true,(479449/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[319, 4, 0],⟨areaIndex (0,3,5),true,(194743/500000)⟩⟩, .regular ⟨.polynomial 32,[2, 312, 307],⟨areaIndex (1,2,3),true,(96731/200000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 307, 316, 309, 290],⟨areaIndex (2,5,9),true,(33341/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 302, 315, 0, 247],⟨areaIndex (1,5,9),true,(254791/500000)⟩⟩,
   .regular ⟨.polynomial 9,[316, 295, 0, 4, 250],⟨areaIndex (1,5,8),true,(201197/1000000)⟩⟩, .regular ⟨.polynomial 11,[312, 296, 2, 5, 251],⟨areaIndex (2,5,8),true,(1263/10000)⟩⟩,
   .regular ⟨.polynomial 41,[310, 0, 302],⟨areaIndex (2,4,5),true,(3123/10000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(96731/200000)⟩⟩,
   .regular ⟨.polynomial 42,[1],⟨areaIndex (2,3,4),false,(6877/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[297, 315, 320, 10, 1, 253],⟨areaIndex (2,5,7),false,(599101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 303, 12, 4, 318, 311, 281],⟨areaIndex (3,4,8),true,(82297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[257, 302, 29, 11, 9, 3, 325],⟨areaIndex (1,2,8),true,(2383/8000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(2383/8000)⟩, ⟨areaIndex (3,4,8),true,(82297/500000)⟩, ⟨areaIndex (2,5,7),false,(599101/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(6877/10000)⟩, ⟨areaIndex (1,2,5),true,(96731/200000)⟩, ⟨areaIndex (2,4,5),true,(3123/10000)⟩,
   ⟨areaIndex (2,5,8),true,(1263/10000)⟩, ⟨areaIndex (1,5,8),true,(201197/1000000)⟩, ⟨areaIndex (1,5,9),true,(254791/500000)⟩,
   ⟨areaIndex (2,5,9),true,(33341/200000)⟩, ⟨areaIndex (1,2,3),true,(96731/200000)⟩, ⟨areaIndex (0,3,5),true,(194743/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(194743/500000)⟩, ⟨areaIndex (1,2,3),true,(96731/200000)⟩, ⟨areaIndex (1,2,8),true,(2383/8000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(201197/1000000)⟩, ⟨areaIndex (2,3,4),false,(6877/10000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(82297/500000)⟩, ⟨areaIndex (3,5,8),false,(37433/100000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(319807/1000000)⟩, ⟨areaIndex (5,7,9),true,(319807/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlStage0
