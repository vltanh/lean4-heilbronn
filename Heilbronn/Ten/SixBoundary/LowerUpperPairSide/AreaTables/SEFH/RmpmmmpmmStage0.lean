module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((7613/62500),(90343/125000)), ((105899/1000000),(16641/50000)), ((69637/125000),(432971/500000)), ((606199/1000000),(40619/50000)), ((147911/1000000),(815097/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((273663/500000),(211663/250000)), ((148533/500000),(569033/1000000)), ((50781/250000),(598659/1000000)), ((699061/1000000),(907/1000)), ((737293/1000000),(1)), ((1523/12500),(184861/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(28756604469/50000000000)⟩, ⟨areaIndex (3,5,9),false,(36991454367/50000000000)⟩, ⟨areaIndex (3,4,9),false,(3188453127/5000000000)⟩,
   ⟨areaIndex (3,4,5),false,(393801/1000000)⟩, ⟨areaIndex (2,3,8),false,(8615921267/12500000000)⟩, ⟨areaIndex (1,5,8),false,(588810393/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(694517389/781250000)⟩, ⟨areaIndex (1,4,7),false,(91034082901/125000000000)⟩, ⟨areaIndex (1,3,9),false,(30870625227/50000000000)⟩,
   ⟨areaIndex (1,3,5),false,(49006561481/50000000000)⟩, ⟨areaIndex (1,3,4),false,(217158341903/250000000000)⟩, ⟨areaIndex (1,2,4),false,(760043/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(30872186617/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(37883617453/62500000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(36892954619/200000000000)⟩,
   ⟨areaIndex (1,5,9),true,(285686099653/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(32840208683/250000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(224722770361/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303037807031/500000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(39195651209/250000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (28756604469/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (36991454367/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (3188453127/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (393801/1000000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (8615921267/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (588810393/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (694517389/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (91034082901/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (30870625227/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (49006561481/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (217158341903/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (760043/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (30872186617/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (37883617453/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (36892954619/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (285686099653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (32840208683/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (224722770361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303037807031/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (39195651209/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,7) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,4,5) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 1 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 2 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 1 2 3 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 1 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 1 2 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(1,2,8),(1,7,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (2,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,9) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 3 5 7 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 1 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 9 2 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[(1,7,8),(1,2,8)]), ((-1023/1000),[(1,7,8)]), ((1023/1000),[(2,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (2,3,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 8 2 3 5 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,3,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨2,1,7,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 3 2 7 8 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (3,7,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 39, 29],⟨areaIndex (1,2,7),false,(107861/250000)⟩⟩, .regular ⟨.polynomial 1,[43, 35, 26],⟨areaIndex (1,2,4),true,(171391/500000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 36, 27],⟨areaIndex (1,2,8),false,(574043/1000000)⟩⟩, .regular ⟨.polynomial 2,[41, 37, 24],⟨areaIndex (1,3,4),true,(205361/500000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 38, 25],⟨areaIndex (1,3,8),false,(341317/500000)⟩⟩, .regular ⟨.polynomial 3,[12, 39, 20],⟨areaIndex (1,7,8),false,(542273/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 38, 20],⟨areaIndex (1,4,9),true,(11577/31250)⟩⟩, .regular ⟨.polynomial 5,[10, 27, 23],⟨areaIndex (3,4,8),false,(207801/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 29, 28],⟨areaIndex (4,5,8),false,(207801/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 38, 48, 40, 21],⟨areaIndex (3,4,7),true,(51943/500000)⟩⟩,
   .regular ⟨.polynomial 7,[50, 39, 49, 40, 22],⟨areaIndex (3,5,7),true,(22823/125000)⟩⟩, .regular ⟨.polynomial 8,[51, 28, 48, 31, 12],⟨areaIndex (1,3,8),true,(263631/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(263631/1000000)⟩, ⟨areaIndex (3,5,7),true,(22823/125000)⟩, ⟨areaIndex (3,4,7),true,(51943/500000)⟩,
   ⟨areaIndex (4,5,8),false,(207801/1000000)⟩, ⟨areaIndex (3,4,8),false,(207801/1000000)⟩, ⟨areaIndex (1,4,9),true,(11577/31250)⟩,
   ⟨areaIndex (1,7,8),false,(542273/1000000)⟩, ⟨areaIndex (1,3,8),false,(341317/500000)⟩, ⟨areaIndex (1,3,4),true,(205361/500000)⟩,
   ⟨areaIndex (1,2,8),false,(574043/1000000)⟩, ⟨areaIndex (1,2,4),true,(171391/500000)⟩, ⟨areaIndex (1,2,7),false,(107861/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 8,[52, 29, 49, 32, 7],⟨areaIndex (3,5,9),true,(285719/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 33, 57, 53, 18],⟨areaIndex (0,3,5),true,(22083/200000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 30, 50, 34, 17],⟨areaIndex (1,5,8),true,(21769/125000)⟩⟩, .regular ⟨.polynomial 11,[45, 31, 42, 35, 18],⟨areaIndex (2,5,8),true,(104517/500000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 30, 33, 32, 8],⟨areaIndex (5,8,9),true,(83243/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 37, 42, 57, 51, 47, 20],⟨areaIndex (1,2,8),true,(367227/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 38, 33, 58, 52, 7, 21],⟨areaIndex (1,7,8),true,(126069/500000)⟩⟩, .regular ⟨.polynomial 15,[53, 6, 33, 59, 12, 39, 22],⟨areaIndex (1,8,9),true,(149047/500000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 50, 43, 9, 44, 40, 21],⟨areaIndex (2,7,8),true,(27709/250000)⟩⟩, .regular ⟨.polynomial 17,[64, 34, 9, 45, 3, 39, 25],⟨areaIndex (1,7,9),true,(61381/500000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 35, 42, 0, 7, 40, 17],⟨areaIndex (5,7,9),true,(6151/50000)⟩⟩, .regular ⟨.polynomial 19,[66, 36, 52, 3, 62, 46, 23],⟨areaIndex (1,2,7),true,(21671/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(21671/200000)⟩, ⟨areaIndex (5,7,9),true,(6151/50000)⟩, ⟨areaIndex (1,7,9),true,(61381/500000)⟩,
   ⟨areaIndex (2,7,8),true,(27709/250000)⟩, ⟨areaIndex (1,8,9),true,(149047/500000)⟩, ⟨areaIndex (1,7,8),true,(126069/500000)⟩,
   ⟨areaIndex (1,2,8),true,(367227/1000000)⟩, ⟨areaIndex (5,8,9),true,(83243/500000)⟩, ⟨areaIndex (2,5,8),true,(104517/500000)⟩,
   ⟨areaIndex (1,5,8),true,(21769/125000)⟩, ⟨areaIndex (0,3,5),true,(22083/200000)⟩, ⟨areaIndex (3,5,9),true,(285719/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[0, 63, 53],⟨areaIndex (1,2,3),true,(58871/200000)⟩⟩, .regular ⟨.polynomial 21,[7, 59, 50],⟨areaIndex (1,2,4),true,(553227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 60, 47],⟨areaIndex (1,3,4),true,(449631/1000000)⟩⟩, .regular ⟨.polynomial 23,[66, 5, 45],⟨areaIndex (1,3,9),true,(154381/500000)⟩⟩,
   .regular ⟨.polynomial 24,[62, 33, 19],⟨areaIndex (1,4,5),false,(175903/250000)⟩⟩, .regular ⟨.polynomial 25,[63, 10, 44],⟨areaIndex (1,4,7),true,(219069/500000)⟩⟩,
   .regular ⟨.polynomial 26,[64, 10, 44],⟨areaIndex (1,4,9),true,(242047/500000)⟩⟩, .regular ⟨.polynomial 27,[60, 57, 21],⟨areaIndex (2,3,4),true,(144943/500000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 11, 51],⟨areaIndex (2,3,8),true,(74209/250000)⟩⟩, .regular ⟨.polynomial 29,[58, 17, 49],⟨areaIndex (2,4,5),true,(197517/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 52, 11],⟨areaIndex (3,5,9),true,(99651/250000)⟩⟩, .regular ⟨.polynomial 31,[51, 49, 18],⟨areaIndex (4,5,9),true,(176243/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(176243/500000)⟩, ⟨areaIndex (3,5,9),true,(99651/250000)⟩, ⟨areaIndex (2,4,5),true,(197517/500000)⟩,
   ⟨areaIndex (2,3,8),true,(74209/250000)⟩, ⟨areaIndex (2,3,4),true,(144943/500000)⟩, ⟨areaIndex (1,4,9),true,(242047/500000)⟩,
   ⟨areaIndex (1,4,7),true,(219069/500000)⟩, ⟨areaIndex (1,4,5),false,(175903/250000)⟩, ⟨areaIndex (1,3,9),true,(154381/500000)⟩,
   ⟨areaIndex (1,3,4),true,(449631/1000000)⟩, ⟨areaIndex (1,2,4),true,(553227/1000000)⟩, ⟨areaIndex (1,2,3),true,(58871/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [18, 30] ⟨areaIndex (1,2,7),true,(86283/500000)⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(58871/200000)⟩⟩,
   .regular ⟨.polynomial 34,[60],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(355057/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,3,4),false,(302483/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[53, 70, 80, 4, 14, 9],⟨areaIndex (3,4,7),true,(55693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[54, 71, 81, 5, 27, 26, 62],⟨areaIndex (5,7,8),true,(1227/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[54, 68, 77, 25, 18, 53],⟨areaIndex (1,3,8),false,(310021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[55, 69, 78, 26, 85, 50],⟨areaIndex (1,8,9),false,(660049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[56, 70, 79, 27, 7, 5],⟨areaIndex (2,5,8),false,(125079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[56, 67, 80, 34, 93, 32, 92],⟨areaIndex (0,5,8),true,(5929/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[6, 5, 73, 76, 44, 3, 81],⟨areaIndex (1,7,8),false,(501959/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(501959/1000000)⟩, ⟨areaIndex (0,5,8),true,(5929/62500)⟩, ⟨areaIndex (2,5,8),false,(125079/250000)⟩,
   ⟨areaIndex (1,8,9),false,(660049/1000000)⟩, ⟨areaIndex (1,3,8),false,(310021/500000)⟩, ⟨areaIndex (5,7,8),true,(1227/10000)⟩,
   ⟨areaIndex (3,4,7),true,(55693/500000)⟩, ⟨areaIndex (2,3,4),false,(302483/500000)⟩, ⟨areaIndex (2,4,5),false,(355057/500000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(58871/200000)⟩, ⟨areaIndex (1,2,7),true,(86283/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[51, 64, 68, 69, 20, 17, 81],⟨areaIndex (1,8,9),true,(337991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[52, 65, 69, 70, 8, 10],⟨areaIndex (2,3,8),false,(523327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[53, 66, 70, 71, 80, 16],⟨areaIndex (2,5,8),true,(59109/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[54, 67, 71, 72, 53, 52],⟨areaIndex (3,8,9),false,(540991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[55, 68, 72, 73, 17, 16],⟨areaIndex (5,8,9),true,(177377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 66, 71, 72, 28, 35, 94],⟨areaIndex (1,2,7),true,(34951/200000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 93, 83],⟨areaIndex (1,2,3),true,(72151/200000)⟩⟩, .regular ⟨.polynomial 4,[89, 6, 69],⟨areaIndex (1,4,9),true,(523991/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[81, 5, 72],⟨areaIndex (2,4,5),true,(105609/250000)⟩⟩, .regular ⟨.polynomial 37,[73, 71, 4],⟨areaIndex (4,5,9),true,(363377/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 78, 98, 25, 19],⟨areaIndex (1,3,8),true,(148027/500000)⟩⟩, .regular ⟨.polynomial 39,[106, 2, 105, 21, 30],⟨areaIndex (0,2,5),true,(94741/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(94741/1000000)⟩, ⟨areaIndex (1,3,8),true,(148027/500000)⟩, ⟨areaIndex (4,5,9),true,(363377/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(105609/250000)⟩, ⟨areaIndex (1,4,9),true,(523991/1000000)⟩, ⟨areaIndex (1,2,3),true,(72151/200000)⟩,
   ⟨areaIndex (1,2,7),true,(34951/200000)⟩, ⟨areaIndex (5,8,9),true,(177377/1000000)⟩, ⟨areaIndex (3,8,9),false,(540991/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(59109/250000)⟩, ⟨areaIndex (2,3,8),false,(523327/1000000)⟩, ⟨areaIndex (1,8,9),true,(337991/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[0, 80, 13, 90, 14],⟨areaIndex (0,3,5),true,(132539/1000000)⟩⟩, .regular ⟨.polynomial 11,[91, 77, 4, 81, 64],⟨areaIndex (2,5,8),true,(242907/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[82, 4, 27, 78, 65],⟨areaIndex (5,8,9),true,(179949/1000000)⟩⟩, .regular ⟨.polynomial 42,[102, 89, 33, 92, 62],⟨areaIndex (3,4,7),true,(114489/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 89, 98, 31, 61],⟨areaIndex (3,4,8),true,(96053/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 93, 78, 95, 2, 94, 15],⟨areaIndex (5,7,9),true,(161499/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 86, 91, 106, 100, 96, 69],⟨areaIndex (1,2,8),true,(208463/500000)⟩⟩, .regular ⟨.polynomial 13,[41, 87, 92, 107, 101, 97, 64],⟨areaIndex (3,4,5),true,(4469/15625)⟩⟩,
   .regular ⟨.polynomial 14,[38, 88, 83, 108, 102, 57, 71],⟨areaIndex (1,7,8),true,(7243/25000)⟩⟩, .regular ⟨.polynomial 15,[103, 34, 83, 109, 13, 89, 72],⟨areaIndex (1,8,9),true,(36101/100000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 4, 110, 94, 32, 88, 31],⟨areaIndex (1,7,9),true,(3939/20000)⟩⟩, .regular ⟨.polynomial 46,[101, 84, 91, 95, 9, 89, 21],⟨areaIndex (5,7,9),true,(16741/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(16741/100000)⟩, ⟨areaIndex (1,7,9),true,(3939/20000)⟩, ⟨areaIndex (1,8,9),true,(36101/100000)⟩,
   ⟨areaIndex (1,7,8),true,(7243/25000)⟩, ⟨areaIndex (3,4,5),true,(4469/15625)⟩, ⟨areaIndex (1,2,8),true,(208463/500000)⟩,
   ⟨areaIndex (5,7,9),true,(161499/1000000)⟩, ⟨areaIndex (3,4,8),true,(96053/1000000)⟩, ⟨areaIndex (3,4,7),true,(114489/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(179949/1000000)⟩, ⟨areaIndex (2,5,8),true,(242907/1000000)⟩, ⟨areaIndex (0,3,5),true,(132539/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[5, 106, 97],⟨areaIndex (1,2,4),true,(301463/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 107, 8],⟨areaIndex (1,3,4),true,(485107/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[113, 3, 92],⟨areaIndex (1,3,9),true,(7659/20000)⟩⟩, .regular ⟨.polynomial 25,[109, 6, 90],⟨areaIndex (1,4,7),true,(11893/25000)⟩⟩,
   .regular ⟨.polynomial 26,[110, 6, 90],⟨areaIndex (1,4,9),true,(54701/100000)⟩⟩, .regular ⟨.polynomial 27,[106, 103, 13],⟨areaIndex (2,3,4),true,(300489/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 16, 94],⟨areaIndex (2,4,5),true,(428907/1000000)⟩⟩, .regular ⟨.polynomial 30,[68, 97, 7],⟨areaIndex (3,5,9),true,(221497/500000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 94, 17],⟨areaIndex (4,5,9),true,(365949/1000000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [14, 33] ⟨areaIndex (1,2,7),true,(212351/1000000)⟩,
   .support 47 ⟨areaIndex (1,7,8), areaIndex (1,2,8), areaIndex (2,7,8), (1023/1000)⟩ [13, 79] ⟨areaIndex (2,7,8),true,(127147/1000000)⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (1,2,5),true,(72151/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(72151/200000)⟩, ⟨areaIndex (2,7,8),true,(127147/1000000)⟩, ⟨areaIndex (1,2,7),true,(212351/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(365949/1000000)⟩, ⟨areaIndex (3,5,9),true,(221497/500000)⟩, ⟨areaIndex (2,4,5),true,(428907/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(300489/1000000)⟩, ⟨areaIndex (1,4,9),true,(54701/100000)⟩, ⟨areaIndex (1,4,7),true,(11893/25000)⟩,
   ⟨areaIndex (1,3,9),true,(7659/20000)⟩, ⟨areaIndex (1,3,4),true,(485107/1000000)⟩, ⟨areaIndex (1,2,4),true,(301463/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[16],⟨areaIndex (2,3,5),false,(11156/15625)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(699511/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,3,4),false,(571093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[99, 116, 126, 5, 13, 9],⟨areaIndex (3,4,7),true,(118327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[100, 117, 127, 6, 73, 26, 108],⟨areaIndex (5,7,8),true,(63901/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[100, 114, 123, 22, 34, 99],⟨areaIndex (1,3,8),false,(611917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[101, 115, 124, 23, 6, 4],⟨areaIndex (2,5,8),false,(484183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[102, 116, 125, 24, 17, 13],⟨areaIndex (3,4,8),true,(48063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[102, 0, 126, 33, 139, 31, 138],⟨areaIndex (0,5,8),true,(97233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[6, 5, 119, 122, 90, 3, 127],⟨areaIndex (1,7,8),false,(244639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[97, 110, 114, 2, 39, 21, 10],⟨areaIndex (1,2,8),true,(208973/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[98, 111, 115, 3, 20, 18, 128],⟨areaIndex (1,8,9),true,(37037/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(37037/100000)⟩, ⟨areaIndex (1,2,8),true,(208973/500000)⟩, ⟨areaIndex (1,7,8),false,(244639/500000)⟩,
   ⟨areaIndex (0,5,8),true,(97233/1000000)⟩, ⟨areaIndex (3,4,8),true,(48063/500000)⟩, ⟨areaIndex (2,5,8),false,(484183/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(611917/1000000)⟩, ⟨areaIndex (5,7,8),true,(63901/500000)⟩, ⟨areaIndex (3,4,7),true,(118327/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(571093/1000000)⟩, ⟨areaIndex (2,4,5),false,(699511/1000000)⟩, ⟨areaIndex (2,3,5),false,(11156/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[99, 112, 116, 4, 9, 11],⟨areaIndex (2,3,8),false,(4093/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[100, 113, 117, 5, 127, 18],⟨areaIndex (2,5,8),true,(61109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[101, 114, 118, 6, 18, 17],⟨areaIndex (5,8,9),true,(191039/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 138, 128],⟨areaIndex (1,2,3),true,(398351/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 134, 125],⟨areaIndex (1,2,4),true,(301973/500000)⟩⟩, .regular ⟨.polynomial 4,[135, 5, 115],⟨areaIndex (1,4,9),true,(55637/100000)⟩⟩,
   .regular ⟨.polynomial 48,[131, 19, 121],⟨areaIndex (2,3,8),true,(313147/1000000)⟩⟩, .regular ⟨.polynomial 36,[128, 5, 119],⟨areaIndex (2,4,5),true,(107609/250000)⟩⟩,
   .regular ⟨.polynomial 37,[120, 118, 5],⟨areaIndex (4,5,9),true,(377039/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 133, 146, 135, 117],⟨areaIndex (2,5,9),true,(72817/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 126, 146, 3, 21],⟨areaIndex (1,3,8),true,(158853/500000)⟩⟩, .regular ⟨.polynomial 50,[146, 4, 0, 136, 119],⟨areaIndex (3,7,8),true,(95019/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(95019/1000000)⟩, ⟨areaIndex (1,3,8),true,(158853/500000)⟩, ⟨areaIndex (2,5,9),true,(72817/500000)⟩,
   ⟨areaIndex (4,5,9),true,(377039/1000000)⟩, ⟨areaIndex (2,4,5),true,(107609/250000)⟩, ⟨areaIndex (2,3,8),true,(313147/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(55637/100000)⟩, ⟨areaIndex (1,2,4),true,(301973/500000)⟩, ⟨areaIndex (1,2,3),true,(398351/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(191039/1000000)⟩, ⟨areaIndex (2,5,8),true,(61109/250000)⟩, ⟨areaIndex (2,3,8),false,(4093/8000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 51,[155, 138, 47, 24, 117],⟨areaIndex (0,2,5),true,(13287/125000)⟩⟩, .regular ⟨.polynomial 40,[0, 129, 16, 139, 18],⟨areaIndex (0,3,5),true,(7107/50000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 30, 150, 4, 25],⟨areaIndex (1,5,9),true,(69491/200000)⟩⟩, .regular ⟨.polynomial 11,[141, 127, 7, 131, 114],⟨areaIndex (2,5,8),true,(244797/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[132, 7, 32, 128, 115],⟨areaIndex (5,8,9),true,(96829/500000)⟩⟩, .regular ⟨.polynomial 42,[152, 139, 37, 142, 112],⟨areaIndex (3,4,7),true,(12259/100000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 139, 148, 11, 111],⟨areaIndex (3,4,8),true,(102203/1000000)⟩⟩, .regular ⟨.polynomial 44,[26, 143, 128, 145, 2, 144, 18],⟨areaIndex (5,7,9),true,(42153/250000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 136, 141, 156, 150, 146, 119],⟨areaIndex (1,2,8),true,(53613/125000)⟩⟩, .regular ⟨.polynomial 13,[16, 137, 142, 157, 151, 147, 114],⟨areaIndex (3,4,5),true,(294233/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 138, 133, 158, 152, 107, 121],⟨areaIndex (1,7,8),true,(59719/200000)⟩⟩, .regular ⟨.polynomial 15,[153, 39, 133, 159, 17, 139, 122],⟨areaIndex (1,8,9),true,(18957/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(18957/50000)⟩, ⟨areaIndex (1,7,8),true,(59719/200000)⟩, ⟨areaIndex (3,4,5),true,(294233/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(53613/125000)⟩, ⟨areaIndex (5,7,9),true,(42153/250000)⟩, ⟨areaIndex (3,4,8),true,(102203/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12259/100000)⟩, ⟨areaIndex (5,8,9),true,(96829/500000)⟩, ⟨areaIndex (2,5,8),true,(244797/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(69491/200000)⟩, ⟨areaIndex (0,3,5),true,(7107/50000)⟩, ⟨areaIndex (0,2,5),true,(13287/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[20, 4, 160, 144, 36, 138, 35],⟨areaIndex (1,7,9),true,(220007/1000000)⟩⟩, .regular ⟨.polynomial 46,[151, 134, 141, 145, 9, 139, 24],⟨areaIndex (5,7,9),true,(85791/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 156, 147],⟨areaIndex (1,2,4),true,(76863/125000)⟩⟩, .regular ⟨.polynomial 22,[16, 157, 8],⟨areaIndex (1,3,4),true,(512909/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[163, 3, 142],⟨areaIndex (1,3,9),true,(406007/1000000)⟩⟩, .regular ⟨.polynomial 25,[159, 6, 140],⟨areaIndex (1,4,7),true,(96919/200000)⟩⟩,
   .regular ⟨.polynomial 26,[160, 6, 140],⟨areaIndex (1,4,9),true,(28257/50000)⟩⟩, .regular ⟨.polynomial 27,[156, 153, 13],⟨areaIndex (2,3,4),true,(30859/100000)⟩⟩,
   .regular ⟨.polynomial 28,[157, 45, 20],⟨areaIndex (2,3,8),true,(157583/500000)⟩⟩, .regular ⟨.polynomial 29,[154, 17, 145],⟨areaIndex (2,4,5),true,(430797/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[119, 148, 8],⟨areaIndex (3,5,9),true,(223583/500000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [14, 37] ⟨areaIndex (1,2,7),true,(27971/125000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(27971/125000)⟩, ⟨areaIndex (3,5,9),true,(223583/500000)⟩, ⟨areaIndex (2,4,5),true,(430797/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(157583/500000)⟩, ⟨areaIndex (2,3,4),true,(30859/100000)⟩, ⟨areaIndex (1,4,9),true,(28257/50000)⟩,
   ⟨areaIndex (1,4,7),true,(96919/200000)⟩, ⟨areaIndex (1,3,9),true,(406007/1000000)⟩, ⟨areaIndex (1,3,4),true,(512909/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(76863/125000)⟩, ⟨areaIndex (5,7,9),true,(85791/500000)⟩, ⟨areaIndex (1,7,9),true,(220007/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 47 ⟨areaIndex (1,7,8), areaIndex (1,2,8), areaIndex (2,7,8), (1023/1000)⟩ [13, 129] ⟨areaIndex (2,7,8),true,(65521/500000)⟩, .regular ⟨.polynomial 33,[33],⟨areaIndex (1,2,5),true,(398351/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16],⟨areaIndex (2,3,5),false,(705767/1000000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(69141/100000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,3,4),false,(569203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[149, 166, 176, 5, 13, 9],⟨areaIndex (3,4,7),true,(24747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[150, 167, 177, 6, 31, 9],⟨areaIndex (3,7,8),true,(95323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[150, 164, 173, 22, 39, 149],⟨areaIndex (1,3,8),false,(151829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[151, 165, 174, 23, 6, 4],⟨areaIndex (2,5,8),false,(59183/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[151, 26, 175, 34, 188, 31, 187],⟨areaIndex (0,5,8),true,(98261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[5, 4, 168, 171, 139, 2, 176],⟨areaIndex (1,7,8),false,(485661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[146, 159, 163, 28, 43, 20, 9],⟨areaIndex (1,2,8),true,(112373/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(112373/250000)⟩, ⟨areaIndex (1,7,8),false,(485661/1000000)⟩, ⟨areaIndex (0,5,8),true,(98261/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(59183/125000)⟩, ⟨areaIndex (1,3,8),false,(151829/250000)⟩, ⟨areaIndex (3,7,8),true,(95323/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(24747/200000)⟩, ⟨areaIndex (2,3,4),false,(569203/1000000)⟩, ⟨areaIndex (2,4,5),false,(69141/100000)⟩,
   ⟨areaIndex (2,3,5),false,(705767/1000000)⟩, ⟨areaIndex (1,2,5),true,(398351/1000000)⟩, ⟨areaIndex (2,7,8),true,(65521/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[147, 160, 164, 29, 19, 17, 33],⟨areaIndex (1,8,9),true,(412691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[148, 161, 165, 30, 8, 10],⟨areaIndex (2,3,8),false,(506843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[149, 162, 166, 31, 176, 16],⟨areaIndex (2,5,8),true,(122441/500000)⟩⟩, .regular ⟨.polynomial 0,[15, 186, 176],⟨areaIndex (1,2,3),true,(51221/125000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 182, 173],⟨areaIndex (1,2,4),true,(158873/250000)⟩⟩, .regular ⟨.polynomial 48,[178, 16, 10],⟨areaIndex (2,3,8),true,(63873/200000)⟩⟩,
   .regular ⟨.polynomial 36,[175, 3, 166],⟨areaIndex (2,4,5),true,(215441/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 179, 192, 181, 163],⟨areaIndex (2,5,9),true,(151297/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 172, 192, 2, 17],⟨areaIndex (1,3,8),true,(328249/1000000)⟩⟩, .regular ⟨.polynomial 50,[192, 3, 0, 182, 165],⟨areaIndex (3,7,8),true,(12193/125000)⟩⟩,
   .regular ⟨.polynomial 51,[201, 184, 44, 20, 163],⟨areaIndex (0,2,5),true,(57641/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 175, 13, 185, 14],⟨areaIndex (0,3,5),true,(148439/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(148439/1000000)⟩, ⟨areaIndex (0,2,5),true,(57641/500000)⟩, ⟨areaIndex (3,7,8),true,(12193/125000)⟩,
   ⟨areaIndex (1,3,8),true,(328249/1000000)⟩, ⟨areaIndex (2,5,9),true,(151297/1000000)⟩, ⟨areaIndex (2,4,5),true,(215441/500000)⟩,
   ⟨areaIndex (2,3,8),true,(63873/200000)⟩, ⟨areaIndex (1,2,4),true,(158873/250000)⟩, ⟨areaIndex (1,2,3),true,(51221/125000)⟩,
   ⟨areaIndex (2,5,8),true,(122441/500000)⟩, ⟨areaIndex (2,3,8),false,(506843/1000000)⟩, ⟨areaIndex (1,8,9),true,(412691/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 52,[22, 25, 196, 4, 21],⟨areaIndex (1,5,9),true,(95579/250000)⟩⟩, .regular ⟨.polynomial 11,[187, 173, 6, 177, 160],⟨areaIndex (2,5,8),true,(122451/500000)⟩⟩,
   .regular ⟨.polynomial 42,[197, 184, 32, 187, 157],⟨areaIndex (3,4,7),true,(124503/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 184, 193, 9, 156],⟨areaIndex (3,4,8),true,(104919/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 180, 185, 200, 194, 190, 157],⟨areaIndex (3,4,5),true,(18709/62500)⟩⟩, .regular ⟨.polynomial 14,[35, 181, 176, 201, 195, 150, 164],⟨areaIndex (1,7,8),true,(300691/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 187, 10, 2, 190, 178, 27],⟨areaIndex (4,8,9),true,(9367/100000)⟩⟩, .regular ⟨.polynomial 45,[15, 41, 203, 187, 29, 181, 28],⟨areaIndex (1,7,9),true,(9279/40000)⟩⟩,
   .regular ⟨.polynomial 46,[194, 177, 184, 188, 6, 182, 18],⟨areaIndex (5,7,9),true,(8661/50000)⟩⟩, .regular ⟨.polynomial 22,[12, 199, 5],⟨areaIndex (1,3,4),true,(65771/125000)⟩⟩,
   .regular ⟨.polynomial 23,[205, 2, 184],⟨areaIndex (1,3,9),true,(16719/40000)⟩⟩, .regular ⟨.polynomial 26,[201, 22, 4],⟨areaIndex (1,4,9),true,(599361/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(599361/1000000)⟩, ⟨areaIndex (1,3,9),true,(16719/40000)⟩, ⟨areaIndex (1,3,4),true,(65771/125000)⟩,
   ⟨areaIndex (5,7,9),true,(8661/50000)⟩, ⟨areaIndex (1,7,9),true,(9279/40000)⟩, ⟨areaIndex (4,8,9),true,(9367/100000)⟩,
   ⟨areaIndex (1,7,8),true,(300691/1000000)⟩, ⟨areaIndex (3,4,5),true,(18709/62500)⟩, ⟨areaIndex (3,4,8),true,(104919/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(124503/1000000)⟩, ⟨areaIndex (2,5,8),true,(122451/500000)⟩, ⟨areaIndex (1,5,9),true,(95579/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[197, 194, 9],⟨areaIndex (2,3,4),true,(310503/1000000)⟩⟩, .regular ⟨.polynomial 28,[198, 36, 15],⟨areaIndex (2,3,8),true,(160793/500000)⟩⟩,
   .regular ⟨.polynomial 29,[195, 12, 186],⟨areaIndex (2,4,5),true,(215451/500000)⟩⟩, .regular ⟨.polynomial 30,[160, 189, 6],⟨areaIndex (3,5,9),true,(112201/250000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [28, 29] ⟨areaIndex (1,2,7),true,(236099/1000000)⟩, .support 47 ⟨areaIndex (1,7,8), areaIndex (1,2,8), areaIndex (2,7,8), (1023/1000)⟩ [11, 170] ⟨areaIndex (2,7,8),true,(65981/500000)⟩,
   .regular ⟨.polynomial 33,[26],⟨areaIndex (1,2,5),true,(51221/125000)⟩⟩, .regular ⟨.polynomial 34,[14],⟨areaIndex (2,3,5),false,(43791/62500)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(689497/1000000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,3,4),false,(284549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[190, 207, 217, 5, 12, 9],⟨areaIndex (3,4,7),true,(6301/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[191, 208, 218, 6, 26, 9],⟨areaIndex (3,7,8),true,(48939/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(48939/500000)⟩, ⟨areaIndex (3,4,7),true,(6301/50000)⟩, ⟨areaIndex (2,3,4),false,(284549/500000)⟩,
   ⟨areaIndex (2,4,5),false,(689497/1000000)⟩, ⟨areaIndex (2,3,5),false,(43791/62500)⟩, ⟨areaIndex (1,2,5),true,(51221/125000)⟩,
   ⟨areaIndex (2,7,8),true,(65981/500000)⟩, ⟨areaIndex (1,2,7),true,(236099/1000000)⟩, ⟨areaIndex (3,5,9),true,(112201/250000)⟩,
   ⟨areaIndex (2,4,5),true,(215451/500000)⟩, ⟨areaIndex (2,3,8),true,(160793/500000)⟩, ⟨areaIndex (2,3,4),true,(310503/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[191, 205, 214, 36, 32, 190],⟨areaIndex (1,3,8),false,(605919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[192, 206, 215, 37, 6, 4],⟨areaIndex (2,5,8),false,(235311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[192, 22, 216, 29, 229, 26, 228],⟨areaIndex (0,5,8),true,(19787/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[5, 4, 209, 212, 180, 2, 217],⟨areaIndex (1,7,8),false,(242323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[187, 200, 204, 24, 36, 35, 9],⟨areaIndex (1,2,8),true,(231537/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[188, 201, 205, 25, 18, 17, 28],⟨areaIndex (1,8,9),true,(220997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[189, 202, 206, 26, 8, 10],⟨areaIndex (2,3,8),false,(504121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[190, 203, 207, 27, 217, 16],⟨areaIndex (2,5,8),true,(244907/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 227, 217],⟨areaIndex (1,2,3),true,(422099/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 223, 214],⟨areaIndex (1,2,4),true,(324537/500000)⟩⟩,
   .regular ⟨.polynomial 4,[224, 4, 27],⟨areaIndex (1,4,9),true,(78583/125000)⟩⟩, .regular ⟨.polynomial 54,[220, 217, 12],⟨areaIndex (2,3,4),true,(15601/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15601/50000)⟩, ⟨areaIndex (1,4,9),true,(78583/125000)⟩, ⟨areaIndex (1,2,4),true,(324537/500000)⟩,
   ⟨areaIndex (1,2,3),true,(422099/1000000)⟩, ⟨areaIndex (2,5,8),true,(244907/1000000)⟩, ⟨areaIndex (2,3,8),false,(504121/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(220997/500000)⟩, ⟨areaIndex (1,2,8),true,(231537/500000)⟩, ⟨areaIndex (1,7,8),false,(242323/500000)⟩,
   ⟨areaIndex (0,5,8),true,(19787/200000)⟩, ⟨areaIndex (2,5,8),false,(235311/500000)⟩, ⟨areaIndex (1,3,8),false,(605919/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[221, 18, 12],⟨areaIndex (2,3,8),true,(8071/25000)⟩⟩, .regular ⟨.polynomial 36,[218, 5, 209],⟨areaIndex (2,4,5),true,(430907/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 222, 235, 224, 206],⟨areaIndex (2,5,9),true,(19127/125000)⟩⟩, .regular ⟨.polynomial 55,[5, 219, 236, 221, 194],⟨areaIndex (2,4,9),true,(159957/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 220, 237, 22, 195],⟨areaIndex (2,8,9),true,(128263/1000000)⟩⟩, .regular ⟨.polynomial 6,[31, 226, 236, 5, 209],⟨areaIndex (3,4,7),true,(15781/125000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 218, 238, 5, 22],⟨areaIndex (1,3,8),true,(167643/500000)⟩⟩, .regular ⟨.polynomial 50,[238, 6, 0, 228, 211],⟨areaIndex (3,7,8),true,(99127/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[234, 4, 9, 225, 211],⟨areaIndex (4,8,9),true,(6031/62500)⟩⟩, .regular ⟨.polynomial 51,[248, 231, 45, 26, 210],⟨areaIndex (0,2,5),true,(29893/250000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 222, 19, 232, 20],⟨areaIndex (0,3,5),true,(37763/250000)⟩⟩, .regular ⟨.polynomial 52,[28, 31, 243, 8, 27],⟨areaIndex (1,5,9),true,(98709/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(98709/250000)⟩, ⟨areaIndex (0,3,5),true,(37763/250000)⟩, ⟨areaIndex (0,2,5),true,(29893/250000)⟩,
   ⟨areaIndex (4,8,9),true,(6031/62500)⟩, ⟨areaIndex (3,7,8),true,(99127/1000000)⟩, ⟨areaIndex (1,3,8),true,(167643/500000)⟩,
   ⟨areaIndex (3,4,7),true,(15781/125000)⟩, ⟨areaIndex (2,8,9),true,(128263/1000000)⟩, ⟨areaIndex (2,4,9),true,(159957/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(19127/125000)⟩, ⟨areaIndex (2,4,5),true,(430907/1000000)⟩, ⟨areaIndex (2,3,8),true,(8071/25000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[234, 220, 10, 224, 207],⟨areaIndex (2,5,8),true,(61227/250000)⟩⟩, .regular ⟨.polynomial 43,[6, 230, 239, 12, 202],⟨areaIndex (3,4,8),true,(53311/500000)⟩⟩,
   .regular ⟨.polynomial 58,[219, 17, 9, 245, 230, 7, 214],⟨areaIndex (2,7,8),true,(133403/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 227, 232, 247, 241, 237, 204],⟨areaIndex (3,4,5),true,(37693/125000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 43, 248, 232, 33, 226, 32],⟨areaIndex (1,7,9),true,(239189/1000000)⟩⟩, .regular ⟨.polynomial 46,[239, 222, 229, 233, 4, 227, 22],⟨areaIndex (5,7,9),true,(174157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 244, 4],⟨areaIndex (1,3,4),true,(133727/250000)⟩⟩, .regular ⟨.polynomial 23,[250, 2, 229],⟨areaIndex (1,3,9),true,(425189/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[246, 26, 11],⟨areaIndex (1,4,9),true,(63149/100000)⟩⟩, .regular ⟨.polynomial 27,[242, 239, 15],⟨areaIndex (2,3,4),true,(39031/125000)⟩⟩,
   .regular ⟨.polynomial 28,[243, 7, 14],⟨areaIndex (2,3,8),true,(32553/100000)⟩⟩, .regular ⟨.polynomial 29,[240, 10, 231],⟨areaIndex (2,4,5),true,(107727/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(107727/250000)⟩, ⟨areaIndex (2,3,8),true,(32553/100000)⟩, ⟨areaIndex (2,3,4),true,(39031/125000)⟩,
   ⟨areaIndex (1,4,9),true,(63149/100000)⟩, ⟨areaIndex (1,3,9),true,(425189/1000000)⟩, ⟨areaIndex (1,3,4),true,(133727/250000)⟩,
   ⟨areaIndex (5,7,9),true,(174157/1000000)⟩, ⟨areaIndex (1,7,9),true,(239189/1000000)⟩, ⟨areaIndex (3,4,5),true,(37693/125000)⟩,
   ⟨areaIndex (2,7,8),true,(133403/1000000)⟩, ⟨areaIndex (3,4,8),true,(53311/500000)⟩, ⟨areaIndex (2,5,8),true,(61227/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[205, 234, 6],⟨areaIndex (3,5,9),true,(449741/1000000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [32, 33] ⟨areaIndex (1,2,7),true,(60923/250000)⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (1,2,5),true,(422099/1000000)⟩⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (2,3,5),false,(87307/125000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(85969/125000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,4),false,(142273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[234, 251, 261, 4, 11, 8],⟨areaIndex (3,4,7),true,(127599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[235, 252, 262, 5, 24, 8],⟨areaIndex (3,7,8),true,(24883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[235, 249, 258, 39, 35, 234],⟨areaIndex (1,3,8),false,(604411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[236, 250, 259, 40, 6, 4],⟨areaIndex (2,5,8),false,(93559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[237, 251, 260, 41, 13, 30],⟨areaIndex (4,8,9),true,(48421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[237, 21, 261, 28, 274, 24, 273],⟨areaIndex (0,5,8),true,(19843/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19843/200000)⟩, ⟨areaIndex (4,8,9),true,(48421/500000)⟩, ⟨areaIndex (2,5,8),false,(93559/200000)⟩,
   ⟨areaIndex (1,3,8),false,(604411/1000000)⟩, ⟨areaIndex (3,7,8),true,(24883/250000)⟩, ⟨areaIndex (3,4,7),true,(127599/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(142273/250000)⟩, ⟨areaIndex (2,4,5),false,(85969/125000)⟩, ⟨areaIndex (2,3,5),false,(87307/125000)⟩,
   ⟨areaIndex (1,2,5),true,(422099/1000000)⟩, ⟨areaIndex (1,2,7),true,(60923/250000)⟩, ⟨areaIndex (3,5,9),true,(449741/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[6, 5, 254, 257, 225, 3, 262],⟨areaIndex (1,7,8),false,(483633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[232, 245, 249, 23, 40, 39, 10],⟨areaIndex (1,2,8),true,(475701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[233, 246, 250, 24, 18, 17, 26],⟨areaIndex (1,8,9),true,(114473/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[234, 247, 251, 25, 9, 11],⟨areaIndex (2,3,8),false,(502959/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 271, 261],⟨areaIndex (1,2,3),true,(107423/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 267, 258],⟨areaIndex (1,2,4),true,(661701/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[268, 3, 7],⟨areaIndex (1,4,9),true,(323867/500000)⟩⟩, .regular ⟨.polynomial 54,[264, 261, 12],⟨areaIndex (2,3,4),true,(313599/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[265, 29, 12],⟨areaIndex (2,3,8),true,(65187/200000)⟩⟩, .regular ⟨.polynomial 49,[18, 265, 278, 267, 249],⟨areaIndex (2,5,9),true,(77437/500000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 262, 279, 264, 237],⟨areaIndex (2,4,9),true,(162679/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 263, 280, 32, 238],⟨areaIndex (2,8,9),true,(26259/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(26259/200000)⟩, ⟨areaIndex (2,4,9),true,(162679/1000000)⟩, ⟨areaIndex (2,5,9),true,(77437/500000)⟩,
   ⟨areaIndex (2,3,8),true,(65187/200000)⟩, ⟨areaIndex (2,3,4),true,(313599/1000000)⟩, ⟨areaIndex (1,4,9),true,(323867/500000)⟩,
   ⟨areaIndex (1,2,4),true,(661701/1000000)⟩, ⟨areaIndex (1,2,3),true,(107423/250000)⟩, ⟨areaIndex (2,3,8),false,(502959/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(114473/250000)⟩, ⟨areaIndex (1,2,8),true,(475701/1000000)⟩, ⟨areaIndex (1,7,8),false,(483633/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 6,[29, 269, 279, 4, 252],⟨areaIndex (3,4,7),true,(63901/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 261, 281, 4, 21],⟨areaIndex (1,3,8),true,(340039/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[281, 5, 0, 271, 254],⟨areaIndex (3,7,8),true,(100309/1000000)⟩⟩, .regular ⟨.polynomial 57,[277, 4, 8, 268, 254],⟨areaIndex (4,8,9),true,(99163/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[291, 274, 41, 25, 253],⟨areaIndex (0,2,5),true,(30641/250000)⟩⟩, .regular ⟨.polynomial 40,[0, 265, 17, 275, 19],⟨areaIndex (0,3,5),true,(76461/500000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 29, 286, 8, 26],⟨areaIndex (1,5,9),true,(203091/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 272, 281, 10, 244],⟨areaIndex (3,4,8),true,(107893/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[261, 15, 8, 287, 272, 6, 256],⟨areaIndex (2,7,8),true,(3393/25000)⟩⟩, .regular ⟨.polynomial 13,[15, 269, 274, 289, 283, 279, 246],⟨areaIndex (3,4,5),true,(30359/100000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 40, 290, 274, 31, 268, 30],⟨areaIndex (1,7,9),true,(61011/250000)⟩⟩, .regular ⟨.polynomial 46,[281, 264, 271, 275, 46, 269, 19],⟨areaIndex (5,7,9),true,(174559/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(174559/1000000)⟩, ⟨areaIndex (1,7,9),true,(61011/250000)⟩, ⟨areaIndex (3,4,5),true,(30359/100000)⟩,
   ⟨areaIndex (2,7,8),true,(3393/25000)⟩, ⟨areaIndex (3,4,8),true,(107893/1000000)⟩, ⟨areaIndex (1,5,9),true,(203091/500000)⟩,
   ⟨areaIndex (0,3,5),true,(76461/500000)⟩, ⟨areaIndex (0,2,5),true,(30641/250000)⟩, ⟨areaIndex (4,8,9),true,(99163/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(100309/1000000)⟩, ⟨areaIndex (1,3,8),true,(340039/1000000)⟩, ⟨areaIndex (3,4,7),true,(63901/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[10, 286, 4],⟨areaIndex (1,3,4),true,(135233/250000)⟩⟩, .regular ⟨.polynomial 23,[292, 2, 271],⟨areaIndex (1,3,9),true,(107511/250000)⟩⟩,
   .regular ⟨.polynomial 26,[288, 23, 10],⟨areaIndex (1,4,9),true,(130011/200000)⟩⟩, .regular ⟨.polynomial 27,[284, 281, 14],⟨areaIndex (2,3,4),true,(156901/500000)⟩⟩,
   .regular ⟨.polynomial 28,[285, 7, 13],⟨areaIndex (2,3,8),true,(329029/1000000)⟩⟩, .regular ⟨.polynomial 30,[246, 275, 5],⟨areaIndex (3,5,9),true,(450143/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [28, 29] ⟨areaIndex (1,2,7),true,(31351/125000)⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (1,2,5),true,(107423/250000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,5),false,(69641/100000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(343099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[274, 291, 301, 3, 9, 6],⟨areaIndex (3,4,7),true,(6437/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[275, 292, 302, 4, 21, 6],⟨areaIndex (3,7,8),true,(4031/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4031/40000)⟩, ⟨areaIndex (3,4,7),true,(6437/50000)⟩, ⟨areaIndex (2,4,5),false,(343099/500000)⟩,
   ⟨areaIndex (2,3,5),false,(69641/100000)⟩, ⟨areaIndex (1,2,5),true,(107423/250000)⟩, ⟨areaIndex (1,2,7),true,(31351/125000)⟩,
   ⟨areaIndex (3,5,9),true,(450143/1000000)⟩, ⟨areaIndex (2,3,8),true,(329029/1000000)⟩, ⟨areaIndex (2,3,4),true,(156901/500000)⟩,
   ⟨areaIndex (1,4,9),true,(130011/200000)⟩, ⟨areaIndex (1,3,9),true,(107511/250000)⟩, ⟨areaIndex (1,3,4),true,(135233/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[275, 289, 298, 34, 31, 274],⟨areaIndex (1,3,8),false,(301741/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[276, 290, 299, 35, 5, 3],⟨areaIndex (2,5,8),false,(116423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[277, 291, 300, 36, 11, 27],⟨areaIndex (4,8,9),true,(99447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[277, 19, 301, 25, 314, 21, 313],⟨areaIndex (0,5,8),true,(19883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[46, 5, 294, 297, 265, 3, 302],⟨areaIndex (1,7,8),false,(96601/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[272, 285, 289, 21, 36, 35, 9],⟨areaIndex (1,2,8),true,(484483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[273, 286, 290, 22, 16, 15, 23],⟨areaIndex (1,8,9),true,(46941/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[274, 287, 291, 23, 49, 10],⟨areaIndex (2,3,8),false,(501879/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 311, 301],⟨areaIndex (1,2,3),true,(54601/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 307, 298],⟨areaIndex (1,2,4),true,(670483/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[308, 3, 7],⟨areaIndex (1,4,9),true,(661857/1000000)⟩⟩, .regular ⟨.polynomial 54,[304, 301, 12],⟨areaIndex (2,3,4),true,(15737/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15737/50000)⟩, ⟨areaIndex (1,4,9),true,(661857/1000000)⟩, ⟨areaIndex (1,2,4),true,(670483/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54601/125000)⟩, ⟨areaIndex (2,3,8),false,(501879/1000000)⟩, ⟨areaIndex (1,8,9),true,(46941/100000)⟩,
   ⟨areaIndex (1,2,8),true,(484483/1000000)⟩, ⟨areaIndex (1,7,8),false,(96601/200000)⟩, ⟨areaIndex (0,5,8),true,(19883/200000)⟩,
   ⟨areaIndex (4,8,9),true,(99447/1000000)⟩, ⟨areaIndex (2,5,8),false,(116423/250000)⟩, ⟨areaIndex (1,3,8),false,(301741/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[305, 27, 12],⟨areaIndex (2,3,8),true,(65899/200000)⟩⟩, .regular ⟨.polynomial 49,[17, 305, 318, 307, 289],⟨areaIndex (2,5,9),true,(156017/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 302, 319, 304, 277],⟨areaIndex (2,4,9),true,(41143/250000)⟩⟩, .regular ⟨.polynomial 56,[9, 303, 320, 30, 278],⟨areaIndex (2,8,9),true,(133687/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 309, 319, 4, 292],⟨areaIndex (3,4,7),true,(64441/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 301, 321, 4, 20],⟨areaIndex (1,3,8),true,(172543/500000)⟩⟩,
   .regular ⟨.polynomial 50,[321, 5, 0, 311, 294],⟨areaIndex (3,7,8),true,(50803/500000)⟩⟩, .regular ⟨.polynomial 57,[317, 4, 8, 308, 294],⟨areaIndex (4,8,9),true,(101123/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[331, 314, 38, 24, 293],⟨areaIndex (0,2,5),true,(62277/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 305, 17, 315, 19],⟨areaIndex (0,3,5),true,(15427/100000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 28, 326, 8, 25],⟨areaIndex (1,5,9),true,(206761/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 312, 321, 10, 284],⟨areaIndex (3,4,8),true,(13661/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(13661/125000)⟩, ⟨areaIndex (1,5,9),true,(206761/500000)⟩, ⟨areaIndex (0,3,5),true,(15427/100000)⟩,
   ⟨areaIndex (0,2,5),true,(62277/500000)⟩, ⟨areaIndex (4,8,9),true,(101123/1000000)⟩, ⟨areaIndex (3,7,8),true,(50803/500000)⟩,
   ⟨areaIndex (1,3,8),true,(172543/500000)⟩, ⟨areaIndex (3,4,7),true,(64441/500000)⟩, ⟨areaIndex (2,8,9),true,(133687/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(41143/250000)⟩, ⟨areaIndex (2,5,9),true,(156017/1000000)⟩, ⟨areaIndex (2,3,8),true,(65899/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 58,[301, 15, 8, 327, 312, 6, 296],⟨areaIndex (2,7,8),true,(17239/125000)⟩⟩, .regular ⟨.polynomial 13,[15, 309, 314, 329, 323, 319, 286],⟨areaIndex (3,4,5),true,(305013/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 38, 330, 314, 30, 308, 29],⟨areaIndex (1,7,9),true,(123903/500000)⟩⟩, .regular ⟨.polynomial 46,[321, 304, 311, 315, 86, 309, 19],⟨areaIndex (5,7,9),true,(34987/200000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 326, 4],⟨areaIndex (1,3,4),true,(273687/500000)⟩⟩, .regular ⟨.polynomial 23,[332, 2, 311],⟨areaIndex (1,3,9),true,(216903/500000)⟩⟩,
   .regular ⟨.polynomial 26,[328, 23, 10],⟨areaIndex (1,4,9),true,(663533/1000000)⟩⟩, .regular ⟨.polynomial 27,[324, 321, 14],⟨areaIndex (2,3,4),true,(157441/500000)⟩⟩,
   .regular ⟨.polynomial 28,[325, 7, 13],⟨areaIndex (2,3,8),true,(166259/500000)⟩⟩, .regular ⟨.polynomial 30,[286, 315, 5],⟨areaIndex (3,5,9),true,(450519/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [28, 29] ⟨areaIndex (1,2,7),true,(31967/125000)⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (1,2,5),true,(54601/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(54601/125000)⟩, ⟨areaIndex (1,2,7),true,(31967/125000)⟩, ⟨areaIndex (3,5,9),true,(450519/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(166259/500000)⟩, ⟨areaIndex (2,3,4),true,(157441/500000)⟩, ⟨areaIndex (1,4,9),true,(663533/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(216903/500000)⟩, ⟨areaIndex (1,3,4),true,(273687/500000)⟩, ⟨areaIndex (5,7,9),true,(34987/200000)⟩,
   ⟨areaIndex (1,7,9),true,(123903/500000)⟩, ⟨areaIndex (3,4,5),true,(305013/1000000)⟩, ⟨areaIndex (2,7,8),true,(17239/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,5),false,(694987/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(342559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[314, 331, 341, 3, 9, 6],⟨areaIndex (3,4,7),true,(129873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[315, 332, 342, 4, 21, 6],⟨areaIndex (3,7,8),true,(102061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[315, 329, 338, 34, 31, 314],⟨areaIndex (1,3,8),false,(602611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[316, 330, 339, 35, 5, 3],⟨areaIndex (2,5,8),false,(232003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[317, 331, 340, 36, 11, 27],⟨areaIndex (4,8,9),true,(6333/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[317, 19, 341, 25, 354, 21, 353],⟨areaIndex (0,5,8),true,(99559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[86, 5, 334, 337, 305, 3, 342],⟨areaIndex (1,7,8),false,(30151/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[312, 325, 329, 21, 36, 35, 9],⟨areaIndex (1,2,8),true,(61499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[313, 326, 330, 22, 16, 15, 23],⟨areaIndex (1,8,9),true,(238677/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[314, 327, 331, 23, 89, 10],⟨areaIndex (2,3,8),false,(62641/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(62641/125000)⟩, ⟨areaIndex (1,8,9),true,(238677/500000)⟩, ⟨areaIndex (1,2,8),true,(61499/125000)⟩,
   ⟨areaIndex (1,7,8),false,(30151/62500)⟩, ⟨areaIndex (0,5,8),true,(99559/1000000)⟩, ⟨areaIndex (4,8,9),true,(6333/62500)⟩,
   ⟨areaIndex (2,5,8),false,(232003/500000)⟩, ⟨areaIndex (1,3,8),false,(602611/1000000)⟩, ⟨areaIndex (3,7,8),true,(102061/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(129873/1000000)⟩, ⟨areaIndex (2,4,5),false,(342559/500000)⟩, ⟨areaIndex (2,3,5),false,(694987/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 0,[13, 351, 341],⟨areaIndex (1,2,3),true,(55217/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 347, 338],⟨areaIndex (1,2,4),true,(84749/125000)⟩⟩,
   .regular ⟨.polynomial 4,[348, 3, 7],⟨areaIndex (1,4,9),true,(335841/500000)⟩⟩, .regular ⟨.polynomial 54,[344, 341, 12],⟨areaIndex (2,3,4),true,(315873/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[345, 27, 12],⟨areaIndex (2,3,8),true,(332973/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 345, 358, 347, 329],⟨areaIndex (2,5,9),true,(157089/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 342, 359, 344, 317],⟨areaIndex (2,4,9),true,(166191/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 343, 360, 30, 318],⟨areaIndex (2,8,9),true,(135779/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 349, 359, 4, 332],⟨areaIndex (3,4,7),true,(130023/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 341, 361, 4, 20],⟨areaIndex (1,3,8),true,(174743/500000)⟩⟩,
   .regular ⟨.polynomial 50,[361, 5, 0, 351, 334],⟨areaIndex (3,7,8),true,(12849/125000)⟩⟩, .regular ⟨.polynomial 57,[357, 4, 8, 348, 334],⟨areaIndex (4,8,9),true,(102523/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(102523/1000000)⟩, ⟨areaIndex (3,7,8),true,(12849/125000)⟩, ⟨areaIndex (1,3,8),true,(174743/500000)⟩,
   ⟨areaIndex (3,4,7),true,(130023/1000000)⟩, ⟨areaIndex (2,8,9),true,(135779/1000000)⟩, ⟨areaIndex (2,4,9),true,(166191/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(157089/1000000)⟩, ⟨areaIndex (2,3,8),true,(332973/1000000)⟩, ⟨areaIndex (2,3,4),true,(315873/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(335841/500000)⟩, ⟨areaIndex (1,2,4),true,(84749/125000)⟩, ⟨areaIndex (1,2,3),true,(55217/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[371, 354, 38, 24, 333],⟨areaIndex (0,2,5),true,(25253/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 345, 17, 355, 19],⟨areaIndex (0,3,5),true,(77681/500000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 28, 366, 8, 25],⟨areaIndex (1,5,9),true,(420149/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 352, 361, 10, 324],⟨areaIndex (3,4,8),true,(27641/250000)⟩⟩,
   .regular ⟨.polynomial 58,[341, 15, 8, 367, 352, 6, 336],⟨areaIndex (2,7,8),true,(8727/62500)⟩⟩, .regular ⟨.polynomial 13,[15, 349, 354, 369, 363, 359, 326],⟨areaIndex (3,4,5),true,(306229/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 38, 370, 354, 30, 348, 29],⟨areaIndex (1,7,9),true,(250743/1000000)⟩⟩, .regular ⟨.polynomial 46,[361, 344, 351, 355, 126, 349, 19],⟨areaIndex (5,7,9),true,(175197/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 366, 4],⟨areaIndex (1,3,4),true,(11061/20000)⟩⟩, .regular ⟨.polynomial 23,[372, 2, 351],⟨areaIndex (1,3,9),true,(436743/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[368, 23, 10],⟨areaIndex (1,4,9),true,(672877/1000000)⟩⟩, .regular ⟨.polynomial 27,[364, 361, 14],⟨areaIndex (2,3,4),true,(316023/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(316023/1000000)⟩, ⟨areaIndex (1,4,9),true,(672877/1000000)⟩, ⟨areaIndex (1,3,9),true,(436743/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(11061/20000)⟩, ⟨areaIndex (5,7,9),true,(175197/1000000)⟩, ⟨areaIndex (1,7,9),true,(250743/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(306229/1000000)⟩, ⟨areaIndex (2,7,8),true,(8727/62500)⟩, ⟨areaIndex (3,4,8),true,(27641/250000)⟩,
   ⟨areaIndex (1,5,9),true,(420149/1000000)⟩, ⟨areaIndex (0,3,5),true,(77681/500000)⟩, ⟨areaIndex (0,2,5),true,(25253/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 28,[365, 7, 13],⟨areaIndex (2,3,8),true,(5241/15625)⟩⟩, .regular ⟨.polynomial 30,[326, 355, 5],⟨areaIndex (3,5,9),true,(450781/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [28, 29] ⟨areaIndex (1,2,7),true,(259983/1000000)⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (1,2,5),true,(55217/125000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (2,3,5),false,(693771/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(683977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[354, 371, 381, 3, 9, 6],⟨areaIndex (3,4,7),true,(1309/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[355, 372, 382, 4, 21, 6],⟨areaIndex (3,7,8),true,(103161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[355, 369, 378, 34, 31, 354],⟨areaIndex (1,3,8),false,(75251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[356, 370, 379, 35, 5, 3],⟨areaIndex (2,5,8),false,(462541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[357, 371, 380, 36, 11, 27],⟨areaIndex (4,8,9),true,(102669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[357, 19, 381, 25, 394, 21, 393],⟨areaIndex (0,5,8),true,(24919/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24919/250000)⟩, ⟨areaIndex (4,8,9),true,(102669/1000000)⟩, ⟨areaIndex (2,5,8),false,(462541/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(75251/125000)⟩, ⟨areaIndex (3,7,8),true,(103161/1000000)⟩, ⟨areaIndex (3,4,7),true,(1309/10000)⟩,
   ⟨areaIndex (2,4,5),false,(683977/1000000)⟩, ⟨areaIndex (2,3,5),false,(693771/1000000)⟩, ⟨areaIndex (1,2,5),true,(55217/125000)⟩,
   ⟨areaIndex (1,2,7),true,(259983/1000000)⟩, ⟨areaIndex (3,5,9),true,(450781/1000000)⟩, ⟨areaIndex (2,3,8),true,(5241/15625)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[126, 5, 374, 377, 345, 3, 382],⟨areaIndex (1,7,8),false,(481999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[352, 365, 369, 21, 36, 35, 9],⟨areaIndex (1,2,8),true,(49753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[353, 366, 370, 22, 16, 15, 23],⟨areaIndex (1,8,9),true,(60469/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[354, 367, 371, 23, 129, 10],⟨areaIndex (2,3,8),false,(250243/500000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 391, 381],⟨areaIndex (1,2,3),true,(445983/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 387, 378],⟨areaIndex (1,2,4),true,(68353/100000)⟩⟩,
   .regular ⟨.polynomial 4,[388, 3, 7],⟨areaIndex (1,4,9),true,(679421/1000000)⟩⟩, .regular ⟨.polynomial 54,[384, 381, 12],⟨areaIndex (2,3,4),true,(3169/10000)⟩⟩,
   .regular ⟨.polynomial 48,[385, 27, 12],⟨areaIndex (2,3,8),true,(335793/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 385, 398, 387, 369],⟨areaIndex (2,5,9),true,(157831/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 382, 399, 384, 357],⟨areaIndex (2,4,9),true,(33477/200000)⟩⟩, .regular ⟨.polynomial 56,[9, 383, 400, 30, 358],⟨areaIndex (2,8,9),true,(137343/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(137343/1000000)⟩, ⟨areaIndex (2,4,9),true,(33477/200000)⟩, ⟨areaIndex (2,5,9),true,(157831/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(335793/1000000)⟩, ⟨areaIndex (2,3,4),true,(3169/10000)⟩, ⟨areaIndex (1,4,9),true,(679421/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(68353/100000)⟩, ⟨areaIndex (1,2,3),true,(445983/1000000)⟩, ⟨areaIndex (2,3,8),false,(250243/500000)⟩,
   ⟨areaIndex (1,8,9),true,(60469/125000)⟩, ⟨areaIndex (1,2,8),true,(49753/100000)⟩, ⟨areaIndex (1,7,8),false,(481999/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 6,[27, 389, 399, 4, 372],⟨areaIndex (3,4,7),true,(16379/125000)⟩⟩, .regular ⟨.polynomial 38,[8, 381, 401, 4, 20],⟨areaIndex (1,3,8),true,(353131/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[401, 5, 0, 391, 374],⟨areaIndex (3,7,8),true,(51883/500000)⟩⟩, .regular ⟨.polynomial 57,[397, 4, 8, 388, 374],⟨areaIndex (4,8,9),true,(1619/15625)⟩⟩,
   .regular ⟨.polynomial 51,[411, 394, 38, 24, 373],⟨areaIndex (0,2,5),true,(127533/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 385, 17, 395, 19],⟨areaIndex (0,3,5),true,(78131/500000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 28, 406, 8, 25],⟨areaIndex (1,5,9),true,(4249/10000)⟩⟩, .regular ⟨.polynomial 43,[5, 392, 401, 10, 364],⟨areaIndex (3,4,8),true,(111611/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[381, 15, 8, 407, 392, 6, 376],⟨areaIndex (2,7,8),true,(141057/1000000)⟩⟩, .regular ⟨.polynomial 13,[15, 389, 394, 409, 403, 399, 366],⟨areaIndex (3,4,5),true,(307127/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 38, 410, 394, 30, 388, 29],⟨areaIndex (1,7,9),true,(126541/500000)⟩⟩, .regular ⟨.polynomial 46,[401, 384, 391, 395, 166, 389, 19],⟨areaIndex (5,7,9),true,(87711/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(87711/500000)⟩, ⟨areaIndex (1,7,9),true,(126541/500000)⟩, ⟨areaIndex (3,4,5),true,(307127/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(141057/1000000)⟩, ⟨areaIndex (3,4,8),true,(111611/1000000)⟩, ⟨areaIndex (1,5,9),true,(4249/10000)⟩,
   ⟨areaIndex (0,3,5),true,(78131/500000)⟩, ⟨areaIndex (0,2,5),true,(127533/1000000)⟩, ⟨areaIndex (4,8,9),true,(1619/15625)⟩,
   ⟨areaIndex (3,7,8),true,(51883/500000)⟩, ⟨areaIndex (1,3,8),true,(353131/1000000)⟩, ⟨areaIndex (3,4,7),true,(16379/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 22,[10, 406, 4],⟨areaIndex (1,3,4),true,(278871/500000)⟩⟩, .regular ⟨.polynomial 23,[412, 2, 391],⟨areaIndex (1,3,9),true,(219541/500000)⟩⟩,
   .regular ⟨.polynomial 26,[408, 23, 10],⟨areaIndex (1,4,9),true,(42523/62500)⟩⟩, .regular ⟨.polynomial 27,[404, 401, 14],⟨areaIndex (2,3,4),true,(39629/125000)⟩⟩,
   .regular ⟨.polynomial 28,[405, 7, 13],⟨areaIndex (2,3,8),true,(337823/1000000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [27, 28] ⟨areaIndex (1,2,7),true,(32889/125000)⟩,
   .regular ⟨.polynomial 33,[25],⟨areaIndex (1,2,5),true,(445983/1000000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (2,3,5),false,(692873/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (2,4,5),false,(85371/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[393, 410, 420, 3, 8, 5],⟨areaIndex (3,4,7),true,(131759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,8, false⟩,[394, 411, 421, 4, 20, 5],⟨areaIndex (3,7,8),true,(13009/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[394, 408, 417, 33, 30, 393],⟨areaIndex (1,3,8),false,(37593/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(37593/62500)⟩, ⟨areaIndex (3,7,8),true,(13009/125000)⟩, ⟨areaIndex (3,4,7),true,(131759/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(85371/125000)⟩, ⟨areaIndex (2,3,5),false,(692873/1000000)⟩, ⟨areaIndex (1,2,5),true,(445983/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(32889/125000)⟩, ⟨areaIndex (2,3,8),true,(337823/1000000)⟩, ⟨areaIndex (2,3,4),true,(39629/125000)⟩,
   ⟨areaIndex (1,4,9),true,(42523/62500)⟩, ⟨areaIndex (1,3,9),true,(219541/500000)⟩, ⟨areaIndex (1,3,4),true,(278871/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[395, 409, 418, 34, 5, 3],⟨areaIndex (2,5,8),false,(461259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[396, 410, 419, 35, 10, 26],⟨areaIndex (4,8,9),true,(25933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[396, 18, 420, 24, 433, 20, 432],⟨areaIndex (0,5,8),true,(99773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, false⟩,[165, 5, 413, 416, 384, 3, 421],⟨areaIndex (1,7,8),false,(240821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[391, 404, 408, 20, 35, 34, 9],⟨areaIndex (1,2,8),true,(251041/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[392, 405, 409, 21, 15, 14, 22],⟨areaIndex (1,8,9),true,(24429/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[393, 406, 410, 22, 168, 10],⟨areaIndex (2,3,8),false,(500013/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 430, 420],⟨areaIndex (1,2,3),true,(56139/125000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 426, 417],⟨areaIndex (1,2,4),true,(344041/500000)⟩⟩, .regular ⟨.polynomial 4,[427, 3, 7],⟨areaIndex (1,4,9),true,(10708/15625)⟩⟩,
   .regular ⟨.polynomial 48,[423, 25, 11],⟨areaIndex (2,3,8),true,(338129/1000000)⟩⟩, .regular ⟨.polynomial 55,[2, 419, 436, 421, 394],⟨areaIndex (2,4,9),true,(84183/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(84183/500000)⟩, ⟨areaIndex (2,3,8),true,(338129/1000000)⟩, ⟨areaIndex (1,4,9),true,(10708/15625)⟩,
   ⟨areaIndex (1,2,4),true,(344041/500000)⟩, ⟨areaIndex (1,2,3),true,(56139/125000)⟩, ⟨areaIndex (2,3,8),false,(500013/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(24429/50000)⟩, ⟨areaIndex (1,2,8),true,(251041/500000)⟩, ⟨areaIndex (1,7,8),false,(240821/500000)⟩,
   ⟨areaIndex (0,5,8),true,(99773/1000000)⟩, ⟨areaIndex (4,8,9),true,(25933/250000)⟩, ⟨areaIndex (2,5,8),false,(461259/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 56,[7, 420, 437, 27, 395],⟨areaIndex (2,8,9),true,(138631/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 417, 437, 2, 17],⟨areaIndex (1,3,8),true,(89013/250000)⟩⟩,
   .regular ⟨.polynomial 50,[437, 3, 0, 427, 410],⟨areaIndex (3,7,8),true,(52279/500000)⟩⟩, .regular ⟨.polynomial 57,[433, 3, 5, 424, 410],⟨areaIndex (4,8,9),true,(104457/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[447, 430, 34, 21, 409],⟨areaIndex (0,2,5),true,(16077/125000)⟩⟩, .regular ⟨.polynomial 40,[0, 421, 14, 431, 16],⟨areaIndex (0,3,5),true,(78521/500000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 427, 436, 7, 399],⟨areaIndex (3,4,8),true,(112463/1000000)⟩⟩, .regular ⟨.polynomial 58,[416, 11, 6, 442, 427, 5, 411],⟨areaIndex (2,7,8),true,(71081/500000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 424, 429, 444, 438, 434, 401],⟨areaIndex (3,4,5),true,(38483/125000)⟩⟩, .regular ⟨.polynomial 45,[13, 33, 445, 429, 26, 423, 25],⟨areaIndex (1,7,9),true,(254917/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[436, 419, 426, 430, 201, 424, 15],⟨areaIndex (5,7,9),true,(175587/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 441, 4],⟨areaIndex (1,3,4),true,(112303/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(112303/200000)⟩, ⟨areaIndex (5,7,9),true,(175587/1000000)⟩, ⟨areaIndex (1,7,9),true,(254917/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(38483/125000)⟩, ⟨areaIndex (2,7,8),true,(71081/500000)⟩, ⟨areaIndex (3,4,8),true,(112463/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(78521/500000)⟩, ⟨areaIndex (0,2,5),true,(16077/125000)⟩, ⟨areaIndex (4,8,9),true,(104457/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(52279/500000)⟩, ⟨areaIndex (1,3,8),true,(89013/250000)⟩, ⟨areaIndex (2,8,9),true,(138631/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[447, 2, 426],⟨areaIndex (1,3,9),true,(440917/1000000)⟩⟩, .regular ⟨.polynomial 26,[443, 19, 9],⟨areaIndex (1,4,9),true,(686037/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[399, 428, 3],⟨areaIndex (3,5,9),true,(451171/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 429, 424],⟨areaIndex (3,8,9),true,(145279/500000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [23, 24] ⟨areaIndex (1,2,7),true,(53139/200000)⟩, .regular ⟨.polynomial 33,[21],⟨areaIndex (1,2,5),true,(56139/125000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (2,3,5),false,(86517/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[427, 444, 454, 2, 462, 14, 13],⟨areaIndex (0,5,7),true,(62961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[426, 13, 450, 18, 463, 14, 462],⟨areaIndex (0,5,8),true,(6241/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[420, 433, 437, 14, 25, 24, 3],⟨areaIndex (1,2,8),true,(505547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[421, 434, 438, 15, 196, 3],⟨areaIndex (2,3,8),false,(62453/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(62453/125000)⟩, ⟨areaIndex (1,2,8),true,(505547/1000000)⟩, ⟨areaIndex (0,5,8),true,(6241/62500)⟩,
   ⟨areaIndex (0,5,7),true,(62961/500000)⟩, ⟨areaIndex (2,3,5),false,(86517/125000)⟩, ⟨areaIndex (1,2,5),true,(56139/125000)⟩,
   ⟨areaIndex (1,2,7),true,(53139/200000)⟩, ⟨areaIndex (3,8,9),true,(145279/500000)⟩, ⟨areaIndex (3,5,9),true,(451171/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(686037/1000000)⟩, ⟨areaIndex (1,3,9),true,(440917/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(62961/500000)⟩, ⟨areaIndex (0,5,8),true,(6241/62500)⟩, ⟨areaIndex (1,2,3),true,(56139/125000)⟩,
   ⟨areaIndex (1,2,4),true,(344041/500000)⟩, ⟨areaIndex (1,2,7),true,(53139/200000)⟩, ⟨areaIndex (1,2,8),true,(505547/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(574043/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(112303/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(440917/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(686037/1000000)⟩, ⟨areaIndex (1,8,9),false,(660049/1000000)⟩, ⟨areaIndex (2,3,4),false,(142273/250000)⟩,
   ⟨areaIndex (2,3,5),false,(86517/125000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),false,(62453/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(107727/250000)⟩, ⟨areaIndex (2,7,8),true,(71081/500000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(38483/125000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(451171/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(145279/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(175587/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpmmStage0
