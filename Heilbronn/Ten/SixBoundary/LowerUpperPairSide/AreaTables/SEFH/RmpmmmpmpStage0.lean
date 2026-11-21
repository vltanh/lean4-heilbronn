module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpmpStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(36991454367/50000000000)⟩, ⟨areaIndex (3,4,5),false,(393801/1000000)⟩, ⟨areaIndex (2,3,8),false,(8615921267/12500000000)⟩,
   ⟨areaIndex (1,5,8),false,(588810393/1000000000)⟩, ⟨areaIndex (1,4,5),false,(815097/1000000)⟩, ⟨areaIndex (1,3,5),false,(49006561481/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(760043/1000000)⟩, ⟨areaIndex (1,2,3),false,(30872186617/50000000000)⟩, ⟨areaIndex (0,3,9),false,(34527/50000)⟩,
   ⟨areaIndex (0,2,4),false,(10746858403/12500000000)⟩, ⟨areaIndex (0,1,4),false,(85172851011/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(37883617453/62500000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(285686099653/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(5148274101/50000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303037807031/500000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(33981234209/250000000000)⟩, ⟨areaIndex (1,2,4),true,(56069/250000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(12629854787/100000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(48957536067/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (36991454367/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (815097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (34527/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (10746858403/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (85172851011/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (285686099653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (5148274101/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303037807031/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (33981234209/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (56069/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (12629854787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (48957536067/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 3 5 7 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 1 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 1 2 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 2 3 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 2 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((10977/12500),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((10977/12500),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,4,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 3 1 4 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 0 3 5 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 7 1 3 4 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 5 0 4 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 3 5 2 7 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 7 1 2 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 1 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 1 3 5 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,3,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,4,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 8 1 2 3 4

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 8 1 2 3 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (3,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 3 7 0 1 2 4

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 4 1 2 5 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 41, 23],⟨areaIndex (0,2,4),true,(156149/500000)⟩⟩, .regular ⟨.polynomial 1,[33, 32, 14],⟨areaIndex (1,4,5),true,(57793/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 19, 15],⟨areaIndex (3,4,8),false,(207801/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 29, 38, 31, 10],⟨areaIndex (2,5,9),true,(11177/100000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 31, 37, 32, 11],⟨areaIndex (3,5,7),true,(22823/125000)⟩⟩, .regular ⟨.polynomial 5,[54, 22, 45, 39, 8],⟨areaIndex (0,3,5),true,(22083/200000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 19, 4, 23, 7],⟨areaIndex (1,5,8),true,(52843/250000)⟩⟩, .regular ⟨.polynomial 7,[35, 20, 32, 24, 8],⟨areaIndex (2,5,8),true,(104517/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 21, 25, 22, 9],⟨areaIndex (5,7,8),true,(109007/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 21, 50, 24, 6],⟨areaIndex (0,8,9),true,(83243/500000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 22, 25, 23, 7],⟨areaIndex (5,8,9),true,(83243/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 37, 22, 39, 0, 38, 13],⟨areaIndex (5,7,9),true,(118953/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(118953/1000000)⟩, ⟨areaIndex (5,8,9),true,(83243/500000)⟩, ⟨areaIndex (0,8,9),true,(83243/500000)⟩,
   ⟨areaIndex (5,7,8),true,(109007/1000000)⟩, ⟨areaIndex (2,5,8),true,(104517/500000)⟩, ⟨areaIndex (1,5,8),true,(52843/250000)⟩,
   ⟨areaIndex (0,3,5),true,(22083/200000)⟩, ⟨areaIndex (3,5,7),true,(22823/125000)⟩, ⟨areaIndex (2,5,9),true,(11177/100000)⟩,
   ⟨areaIndex (3,4,8),false,(207801/1000000)⟩, ⟨areaIndex (1,4,5),true,(57793/200000)⟩, ⟨areaIndex (0,2,4),true,(156149/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 29, 44, 6, 53, 46, 13],⟨areaIndex (0,1,8),true,(117547/500000)⟩⟩, .regular ⟨.polynomial 13,[12, 30, 36, 7, 54, 41, 14],⟨areaIndex (0,2,8),true,(242973/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 27, 42, 46, 50, 32, 19],⟨areaIndex (2,4,8),true,(96883/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 3, 42, 45, 48, 11, 15],⟨areaIndex (1,2,7),true,(4741/50000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 27, 59, 37, 2, 32, 18],⟨areaIndex (0,7,9),true,(3927/40000)⟩⟩, .regular ⟨.polynomial 17,[45, 28, 34, 38, 9, 33, 19],⟨areaIndex (5,7,9),true,(61267/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 59, 50],⟨areaIndex (0,1,4),true,(210547/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 60, 4],⟨areaIndex (0,2,4),true,(54107/125000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 3, 36],⟨areaIndex (0,3,9),true,(11367/40000)⟩⟩, .regular ⟨.polynomial 21,[62, 11, 33],⟨areaIndex (0,4,9),true,(176243/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 55, 49],⟨areaIndex (1,2,3),true,(14041/50000)⟩⟩, .regular ⟨.polynomial 23,[55, 16, 36],⟨areaIndex (1,4,5),true,(99343/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(99343/250000)⟩, ⟨areaIndex (1,2,3),true,(14041/50000)⟩, ⟨areaIndex (0,4,9),true,(176243/500000)⟩,
   ⟨areaIndex (0,3,9),true,(11367/40000)⟩, ⟨areaIndex (0,2,4),true,(54107/125000)⟩, ⟨areaIndex (0,1,4),true,(210547/500000)⟩,
   ⟨areaIndex (5,7,9),true,(61267/500000)⟩, ⟨areaIndex (0,7,9),true,(3927/40000)⟩, ⟨areaIndex (1,2,7),true,(4741/50000)⟩,
   ⟨areaIndex (2,4,8),true,(96883/1000000)⟩, ⟨areaIndex (0,2,8),true,(242973/1000000)⟩, ⟨areaIndex (0,1,8),true,(117547/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9, 16, 37],⟨areaIndex (2,4,5),true,(398917/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 41, 7],⟨areaIndex (3,5,9),true,(199059/500000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 38, 15],⟨areaIndex (4,5,9),true,(176243/500000)⟩⟩, .regular ⟨.polynomial 27,[72],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (1,3,4),false,(289453/500000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (3,4,9),false,(262837/500000)⟩⟩,
   .regular ⟨.polynomial 30,[50],⟨areaIndex (3,5,9),false,(14979/25000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(14041/50000)⟩⟩,
   .regular ⟨.polynomial 32,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 33,[62],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(601083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[45, 67, 76, 22, 82, 3, 1],⟨areaIndex (2,5,8),false,(118291/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(118291/250000)⟩, ⟨areaIndex (2,3,4),false,(601083/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(14041/50000)⟩, ⟨areaIndex (3,5,9),false,(14979/25000)⟩,
   ⟨areaIndex (3,4,9),false,(262837/500000)⟩, ⟨areaIndex (1,3,4),false,(289453/500000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (4,5,9),true,(176243/500000)⟩, ⟨areaIndex (3,5,9),true,(199059/500000)⟩, ⟨areaIndex (2,4,5),true,(398917/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[45, 21, 77, 22, 8, 13, 7],⟨areaIndex (1,3,8),false,(22899/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 53, 20, 81, 88, 14, 72],⟨areaIndex (1,2,7),true,(59851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[45, 65, 71, 0, 31, 30, 55],⟨areaIndex (5,7,8),true,(64153/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[43, 52, 32, 71, 72, 58, 34],⟨areaIndex (3,7,8),true,(103221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 59, 64, 67, 8, 74, 16],⟨areaIndex (1,5,7),true,(43647/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 60, 65, 68, 69, 16],⟨areaIndex (2,5,7),true,(77751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[9, 37, 0, 69, 71, 62],⟨areaIndex (3,4,7),true,(1333/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[44, 56, 60, 61, 91, 23, 90],⟨areaIndex (0,2,8),true,(243791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[45, 57, 61, 62, 23, 22, 83],⟨areaIndex (0,8,9),true,(49857/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[46, 58, 62, 63, 22, 82, 13],⟨areaIndex (1,2,8),true,(125491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[47, 59, 63, 64, 80, 22],⟨areaIndex (1,5,8),true,(118487/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[48, 60, 64, 65, 12, 14],⟨areaIndex (2,3,8),false,(52241/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(52241/100000)⟩, ⟨areaIndex (1,5,8),true,(118487/500000)⟩, ⟨areaIndex (1,2,8),true,(125491/500000)⟩,
   ⟨areaIndex (0,8,9),true,(49857/250000)⟩, ⟨areaIndex (0,2,8),true,(243791/1000000)⟩, ⟨areaIndex (3,4,7),true,(1333/12500)⟩,
   ⟨areaIndex (2,5,7),true,(77751/500000)⟩, ⟨areaIndex (1,5,7),true,(43647/125000)⟩, ⟨areaIndex (3,7,8),true,(103221/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(64153/500000)⟩, ⟨areaIndex (1,2,7),true,(59851/500000)⟩, ⟨areaIndex (1,3,8),false,(22899/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[49, 61, 65, 66, 76, 23],⟨areaIndex (2,5,8),true,(237353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[50, 62, 66, 67, 75, 71, 45],⟨areaIndex (2,8,9),true,(12179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[51, 63, 67, 68, 20, 19],⟨areaIndex (3,8,9),false,(110077/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[52, 64, 68, 69, 25, 24],⟨areaIndex (5,8,9),true,(88631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 63, 68, 12, 29, 6, 87],⟨areaIndex (1,2,7),true,(83019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 64, 69, 13, 81, 4, 49],⟨areaIndex (2,5,7),true,(242713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[3, 65, 70, 14, 71, 23],⟨areaIndex (3,5,7),false,(326413/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 96, 40],⟨areaIndex (0,2,4),true,(216837/500000)⟩⟩,
   .regular ⟨.polynomial 34,[97, 11, 68],⟨areaIndex (0,4,9),true,(96357/250000)⟩⟩, .regular ⟨.polynomial 35,[4, 90, 84],⟨areaIndex (1,2,3),true,(176019/500000)⟩⟩,
   .regular ⟨.polynomial 1,[90, 11, 71],⟨areaIndex (1,4,5),true,(211487/500000)⟩⟩, .regular ⟨.polynomial 36,[86, 83, 16],⟨areaIndex (2,3,4),true,(1829/6250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1829/6250)⟩, ⟨areaIndex (1,4,5),true,(211487/500000)⟩, ⟨areaIndex (1,2,3),true,(176019/500000)⟩,
   ⟨areaIndex (0,4,9),true,(96357/250000)⟩, ⟨areaIndex (0,2,4),true,(216837/500000)⟩, ⟨areaIndex (3,5,7),false,(326413/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(242713/1000000)⟩, ⟨areaIndex (1,2,7),true,(83019/500000)⟩, ⟨areaIndex (5,8,9),true,(88631/500000)⟩,
   ⟨areaIndex (3,8,9),false,(110077/250000)⟩, ⟨areaIndex (2,8,9),true,(12179/125000)⟩, ⟨areaIndex (2,5,8),true,(237353/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[45, 11, 73],⟨areaIndex (2,4,5),true,(106809/250000)⟩⟩, .regular ⟨.polynomial 38,[74, 73, 9],⟨areaIndex (4,5,9),true,(181631/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 1, 30, 2, 29],⟨areaIndex (1,2,4),true,(322583/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 89, 98, 91, 70],⟨areaIndex (2,5,9),true,(66797/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 84, 98, 4, 31],⟨areaIndex (1,3,4),true,(382219/1000000)⟩⟩, .regular ⟨.polynomial 40,[36, 32, 7, 85, 99],⟨areaIndex (2,3,4),false,(263311/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 61, 93, 86, 33],⟨areaIndex (3,4,7),true,(55047/500000)⟩⟩, .regular ⟨.polynomial 42,[11, 99, 108, 4, 77],⟨areaIndex (2,4,8),true,(103219/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[115, 85, 108, 96, 32],⟨areaIndex (0,3,5),true,(68707/500000)⟩⟩, .regular ⟨.polynomial 6,[103, 82, 10, 86, 70],⟨areaIndex (1,5,8),true,(12151/50000)⟩⟩,
   .regular ⟨.polynomial 7,[98, 83, 9, 87, 71],⟨areaIndex (2,5,8),true,(244041/1000000)⟩⟩, .regular ⟨.polynomial 44,[88, 9, 45, 84, 72],⟨areaIndex (5,8,9),true,(179807/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(179807/1000000)⟩, ⟨areaIndex (2,5,8),true,(244041/1000000)⟩, ⟨areaIndex (1,5,8),true,(12151/50000)⟩,
   ⟨areaIndex (0,3,5),true,(68707/500000)⟩, ⟨areaIndex (2,4,8),true,(103219/1000000)⟩, ⟨areaIndex (3,4,7),true,(55047/500000)⟩,
   ⟨areaIndex (2,3,4),false,(263311/500000)⟩, ⟨areaIndex (1,3,4),true,(382219/1000000)⟩, ⟨areaIndex (2,5,9),true,(66797/500000)⟩,
   ⟨areaIndex (1,2,4),true,(322583/1000000)⟩, ⟨areaIndex (4,5,9),true,(181631/500000)⟩, ⟨areaIndex (2,4,5),true,(106809/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[105, 18, 31, 99, 17],⟨areaIndex (1,2,7),true,(84319/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 99, 11, 15, 103, 13, 40],⟨areaIndex (1,4,9),true,(8697/25000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 100, 85, 102, 2, 101, 26],⟨areaIndex (5,7,9),true,(32551/200000)⟩⟩, .regular ⟨.polynomial 47,[6, 7, 92, 19, 115, 15, 41],⟨areaIndex (0,3,8),true,(113357/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[96, 3, 17, 103, 110, 100, 47],⟨areaIndex (2,5,7),true,(61647/250000)⟩⟩, .regular ⟨.polynomial 12,[58, 94, 109, 8, 118, 111, 78],⟨areaIndex (0,1,8),true,(275027/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 95, 10, 9, 119, 106, 79],⟨areaIndex (0,2,8),true,(281579/1000000)⟩⟩, .regular ⟨.polynomial 49,[120, 53, 91, 10, 22, 96, 80],⟨areaIndex (0,8,9),true,(217493/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[91, 108, 30, 75, 101, 97, 49],⟨areaIndex (2,7,8),true,(138209/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 114, 22, 108, 49, 14, 26],⟨areaIndex (1,2,4),true,(336953/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 95, 110, 114, 50, 100, 87],⟨areaIndex (2,4,8),true,(58781/500000)⟩⟩, .regular ⟨.polynomial 52,[57, 0, 19, 101, 109, 96, 50],⟨areaIndex (4,8,9),true,(47071/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(47071/500000)⟩, ⟨areaIndex (2,4,8),true,(58781/500000)⟩, ⟨areaIndex (1,2,4),true,(336953/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(138209/1000000)⟩, ⟨areaIndex (0,8,9),true,(217493/1000000)⟩, ⟨areaIndex (0,2,8),true,(281579/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(275027/1000000)⟩, ⟨areaIndex (2,5,7),true,(61647/250000)⟩, ⟨areaIndex (0,3,8),true,(113357/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(32551/200000)⟩, ⟨areaIndex (1,4,9),true,(8697/25000)⟩, ⟨areaIndex (1,2,7),true,(84319/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[26, 9, 118, 105, 52, 100, 51],⟨areaIndex (1,7,9),true,(38773/200000)⟩⟩, .regular ⟨.polynomial 54,[119, 96, 102, 0, 15, 101, 48],⟨areaIndex (5,7,9),true,(169431/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 127, 118],⟨areaIndex (0,1,4),true,(461027/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 128, 4],⟨areaIndex (0,2,4),true,(492141/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 129, 106],⟨areaIndex (0,3,4),true,(299357/1000000)⟩⟩, .regular ⟨.polynomial 21,[130, 9, 5],⟨areaIndex (0,4,9),true,(80927/200000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 123, 117],⟨areaIndex (1,2,3),true,(177319/500000)⟩⟩, .regular ⟨.polynomial 56,[124, 6, 107],⟨areaIndex (1,3,9),true,(75973/200000)⟩⟩,
   .regular ⟨.polynomial 23,[124, 22, 105],⟨areaIndex (1,4,5),true,(21451/50000)⟩⟩, .regular ⟨.polynomial 57,[120, 117, 26],⟨areaIndex (2,3,4),true,(148047/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 23, 107],⟨areaIndex (2,4,5),true,(454603/1000000)⟩⟩, .regular ⟨.polynomial 25,[90, 111, 9],⟨areaIndex (3,5,9),true,(89003/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(89003/200000)⟩, ⟨areaIndex (2,4,5),true,(454603/1000000)⟩, ⟨areaIndex (2,3,4),true,(148047/500000)⟩,
   ⟨areaIndex (1,4,5),true,(21451/50000)⟩, ⟨areaIndex (1,3,9),true,(75973/200000)⟩, ⟨areaIndex (1,2,3),true,(177319/500000)⟩,
   ⟨areaIndex (0,4,9),true,(80927/200000)⟩, ⟨areaIndex (0,3,4),true,(299357/1000000)⟩, ⟨areaIndex (0,2,4),true,(492141/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(461027/1000000)⟩, ⟨areaIndex (5,7,9),true,(169431/1000000)⟩, ⟨areaIndex (1,7,9),true,(38773/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[109, 12, 24],⟨areaIndex (4,5,9),true,(366949/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (0,1,3),false,(700643/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[33],⟨areaIndex (0,1,4),false,(617781/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (1,3,4),false,(538973/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (1,2,5),true,(177319/500000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,4,5),false,(351953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[3, 134, 143, 24, 4, 2],⟨areaIndex (1,3,8),false,(130799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 135, 144, 25, 15, 21],⟨areaIndex (2,4,8),true,(12481/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[5, 136, 145, 26, 151, 3, 2],⟨areaIndex (2,5,8),false,(424589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[6, 137, 146, 27, 16, 40],⟨areaIndex (3,4,8),true,(102603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 138, 147, 28, 16, 32],⟨areaIndex (4,8,9),true,(56641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[114, 134, 140, 34, 37, 36, 124],⟨areaIndex (5,7,8),true,(69173/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(69173/500000)⟩, ⟨areaIndex (4,8,9),true,(56641/500000)⟩, ⟨areaIndex (3,4,8),true,(102603/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(424589/1000000)⟩, ⟨areaIndex (2,4,8),true,(12481/100000)⟩, ⟨areaIndex (1,3,8),false,(130799/250000)⟩,
   ⟨areaIndex (2,4,5),false,(351953/500000)⟩, ⟨areaIndex (1,2,5),true,(177319/500000)⟩, ⟨areaIndex (1,3,4),false,(538973/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(617781/1000000)⟩, ⟨areaIndex (0,1,3),false,(700643/1000000)⟩, ⟨areaIndex (4,5,9),true,(366949/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[112, 121, 38, 140, 141, 41, 103],⟨areaIndex (3,7,8),true,(108317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[76, 104, 32, 136, 15, 129],⟨areaIndex (3,4,7),true,(110969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[111, 123, 127, 4, 144, 17],⟨areaIndex (1,5,8),true,(7639/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[112, 124, 128, 5, 45, 78],⟨areaIndex (2,3,8),false,(20193/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[113, 125, 129, 6, 140, 17],⟨areaIndex (2,5,8),true,(31313/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[114, 126, 130, 7, 17, 16],⟨areaIndex (5,8,9),true,(191753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[83, 28, 130, 109, 23, 13, 149],⟨areaIndex (1,2,7),true,(51899/250000)⟩⟩, .regular ⟨.polynomial 58,[39, 156, 9],⟨areaIndex (0,3,4),true,(1931/6250)⟩⟩,
   .regular ⟨.polynomial 35,[1, 149, 143],⟨areaIndex (1,2,3),true,(98399/250000)⟩⟩, .regular ⟨.polynomial 1,[149, 6, 130],⟨areaIndex (1,4,5),true,(26903/62500)⟩⟩,
   .regular ⟨.polynomial 36,[145, 142, 8],⟨areaIndex (2,3,4),true,(296969/1000000)⟩⟩, .regular ⟨.polynomial 59,[146, 38, 10],⟨areaIndex (2,3,8),true,(169763/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(169763/500000)⟩, ⟨areaIndex (2,3,4),true,(296969/1000000)⟩, ⟨areaIndex (1,4,5),true,(26903/62500)⟩,
   ⟨areaIndex (1,2,3),true,(98399/250000)⟩, ⟨areaIndex (0,3,4),true,(1931/6250)⟩, ⟨areaIndex (1,2,7),true,(51899/250000)⟩,
   ⟨areaIndex (5,8,9),true,(191753/1000000)⟩, ⟨areaIndex (2,5,8),true,(31313/125000)⟩, ⟨areaIndex (2,3,8),false,(20193/40000)⟩,
   ⟨areaIndex (1,5,8),true,(7639/31250)⟩, ⟨areaIndex (3,4,7),true,(110969/1000000)⟩, ⟨areaIndex (3,7,8),true,(108317/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[16, 7, 133],⟨areaIndex (2,4,5),true,(234157/500000)⟩⟩, .regular ⟨.polynomial 2,[15, 138, 134],⟨areaIndex (3,4,5),true,(288603/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[135, 15, 8],⟨areaIndex (4,5,9),true,(79607/200000)⟩⟩, .regular ⟨.polynomial 39,[6, 2, 22, 4, 90],⟨areaIndex (1,2,4),true,(100431/250000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 2, 158, 5, 91],⟨areaIndex (1,3,4),true,(203591/500000)⟩⟩, .regular ⟨.polynomial 40,[25, 92, 8, 3, 6],⟨areaIndex (1,3,5),false,(185209/200000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 93, 9, 4, 160],⟨areaIndex (2,3,4),false,(363/800)⟩⟩, .regular ⟨.polynomial 60,[27, 96, 35, 5, 161],⟨areaIndex (3,4,9),false,(175969/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 123, 155, 6, 95],⟨areaIndex (3,4,7),true,(112429/1000000)⟩⟩, .regular ⟨.polynomial 61,[13, 161, 170, 4, 30],⟨areaIndex (3,4,8),true,(107807/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[179, 158, 61, 29, 4],⟨areaIndex (0,2,5),true,(14187/125000)⟩⟩, .regular ⟨.polynomial 43,[0, 148, 171, 159, 26],⟨areaIndex (0,3,5),true,(1261/8000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(1261/8000)⟩, ⟨areaIndex (0,2,5),true,(14187/125000)⟩, ⟨areaIndex (3,4,8),true,(107807/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(112429/1000000)⟩, ⟨areaIndex (3,4,9),false,(175969/500000)⟩, ⟨areaIndex (2,3,4),false,(363/800)⟩,
   ⟨areaIndex (1,3,5),false,(185209/200000)⟩, ⟨areaIndex (1,3,4),true,(203591/500000)⟩, ⟨areaIndex (1,2,4),true,(100431/250000)⟩,
   ⟨areaIndex (4,5,9),true,(79607/200000)⟩, ⟨areaIndex (3,4,5),true,(288603/1000000)⟩, ⟨areaIndex (2,4,5),true,(234157/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[166, 145, 14, 149, 133],⟨areaIndex (1,5,8),true,(48957/200000)⟩⟩, .regular ⟨.polynomial 44,[150, 10, 37, 146, 134],⟨areaIndex (5,8,9),true,(99547/500000)⟩⟩,
   .regular ⟨.polynomial 63,[55, 151, 174, 14, 29],⟨areaIndex (0,3,8),true,(136043/1000000)⟩⟩, .regular ⟨.polynomial 64,[18, 176, 16, 57, 11, 0, 35],⟨areaIndex (0,2,8),true,(80213/250000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 162, 147, 164, 2, 163, 24],⟨areaIndex (5,7,9),true,(43457/250000)⟩⟩, .regular ⟨.polynomial 48,[15, 22, 19, 164, 171, 161, 37],⟨areaIndex (2,5,7),true,(290013/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[51, 155, 170, 6, 179, 172, 139],⟨areaIndex (0,1,8),true,(289231/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 152, 167, 171, 38, 9, 13],⟨areaIndex (2,4,8),true,(70843/500000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 153, 21, 7, 16, 157, 40],⟨areaIndex (2,5,8),true,(136053/500000)⟩⟩, .regular ⟨.polynomial 53,[24, 4, 175, 162, 40, 157, 108],⟨areaIndex (1,7,9),true,(218813/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[176, 153, 159, 0, 9, 158, 39],⟨areaIndex (5,7,9),true,(95069/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 184, 175],⟨areaIndex (0,1,4),true,(475231/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(475231/1000000)⟩, ⟨areaIndex (5,7,9),true,(95069/500000)⟩, ⟨areaIndex (1,7,9),true,(218813/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(136053/500000)⟩, ⟨areaIndex (2,4,8),true,(70843/500000)⟩, ⟨areaIndex (0,1,8),true,(289231/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(290013/1000000)⟩, ⟨areaIndex (5,7,9),true,(43457/250000)⟩, ⟨areaIndex (0,2,8),true,(80213/250000)⟩,
   ⟨areaIndex (0,3,8),true,(136043/1000000)⟩, ⟨areaIndex (5,8,9),true,(99547/500000)⟩, ⟨areaIndex (1,5,8),true,(48957/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[8, 185, 4],⟨areaIndex (0,2,4),true,(277769/500000)⟩⟩, .regular ⟨.polynomial 55,[10, 186, 15],⟨areaIndex (0,3,4),true,(6737/20000)⟩⟩,
   .regular ⟨.polynomial 56,[179, 4, 162],⟨areaIndex (1,3,9),true,(404813/1000000)⟩⟩, .regular ⟨.polynomial 23,[179, 14, 160],⟨areaIndex (1,4,5),true,(86157/200000)⟩⟩,
   .regular ⟨.polynomial 57,[175, 172, 19],⟨areaIndex (2,3,4),true,(298429/1000000)⟩⟩, .regular ⟨.polynomial 66,[19, 166, 162],⟨areaIndex (3,4,5),true,(293807/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,1,3),false,(13263/20000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (0,1,4),false,(296409/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (1,3,4),false,(524769/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,5,9),false,(584353/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37],⟨areaIndex (1,2,5),true,(98399/250000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,5),false,(706193/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(706193/1000000)⟩, ⟨areaIndex (1,2,5),true,(98399/250000)⟩, ⟨areaIndex (3,5,9),false,(584353/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(524769/1000000)⟩, ⟨areaIndex (0,1,4),false,(296409/500000)⟩, ⟨areaIndex (0,1,3),false,(13263/20000)⟩,
   ⟨areaIndex (3,4,5),true,(293807/1000000)⟩, ⟨areaIndex (2,3,4),true,(298429/1000000)⟩, ⟨areaIndex (1,4,5),true,(86157/200000)⟩,
   ⟨areaIndex (1,3,9),true,(404813/1000000)⟩, ⟨areaIndex (0,3,4),true,(6737/20000)⟩, ⟨areaIndex (0,2,4),true,(277769/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[7],⟨areaIndex (2,4,5),false,(701571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[5, 189, 198, 18, 6, 4],⟨areaIndex (1,3,8),false,(245801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 190, 199, 19, 13, 34],⟨areaIndex (2,4,8),true,(150173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 191, 200, 20, 28, 4, 2],⟨areaIndex (2,5,8),false,(200949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 192, 201, 21, 14, 35],⟨areaIndex (3,4,8),true,(58361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[165, 174, 28, 193, 44, 12, 189],⟨areaIndex (2,3,8),true,(68879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[166, 175, 29, 194, 195, 33, 157],⟨areaIndex (3,7,8),true,(1704/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[36, 34, 187, 190, 8, 197, 15],⟨areaIndex (1,5,7),true,(444767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[8, 159, 26, 191, 15, 14],⟨areaIndex (3,4,7),true,(115849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[166, 178, 182, 4, 199, 17],⟨areaIndex (1,5,8),true,(3826/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[167, 179, 183, 5, 38, 12],⟨areaIndex (3,8,9),false,(195733/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[13, 24, 183, 162, 50, 12, 202],⟨areaIndex (1,2,7),true,(29831/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29831/125000)⟩, ⟨areaIndex (3,8,9),false,(195733/500000)⟩, ⟨areaIndex (1,5,8),true,(3826/15625)⟩,
   ⟨areaIndex (3,4,7),true,(115849/1000000)⟩, ⟨areaIndex (1,5,7),true,(444767/1000000)⟩, ⟨areaIndex (3,7,8),true,(1704/15625)⟩,
   ⟨areaIndex (2,3,8),true,(68879/200000)⟩, ⟨areaIndex (3,4,8),true,(58361/500000)⟩, ⟨areaIndex (2,5,8),false,(200949/500000)⟩,
   ⟨areaIndex (2,4,8),true,(150173/1000000)⟩, ⟨areaIndex (1,3,8),false,(245801/500000)⟩, ⟨areaIndex (2,4,5),false,(701571/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[1, 179, 184, 5, 185, 14],⟨areaIndex (3,5,7),false,(71153/250000)⟩⟩, .regular ⟨.polynomial 58,[34, 210, 8],⟨areaIndex (0,3,4),true,(69153/200000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 203, 197],⟨areaIndex (1,2,3),true,(53081/125000)⟩⟩, .regular ⟨.polynomial 1,[203, 5, 184],⟨areaIndex (1,4,5),true,(26929/62500)⟩⟩,
   .regular ⟨.polynomial 36,[199, 196, 7],⟨areaIndex (2,3,4),true,(301849/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 32, 186],⟨areaIndex (2,4,5),true,(515279/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 191, 187],⟨areaIndex (3,4,5),true,(151361/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 1, 20, 2, 19],⟨areaIndex (1,2,4),true,(239041/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 1, 210, 3, 20],⟨areaIndex (1,3,4),true,(6892/15625)⟩⟩, .regular ⟨.polynomial 40,[24, 21, 6, 2, 4],⟨areaIndex (1,3,5),false,(801851/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[212, 13, 211, 3, 25],⟨areaIndex (3,5,7),true,(187447/1000000)⟩⟩, .regular ⟨.polynomial 60,[26, 25, 32, 4, 213],⟨areaIndex (3,4,9),false,(60753/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(60753/200000)⟩, ⟨areaIndex (3,5,7),true,(187447/1000000)⟩, ⟨areaIndex (1,3,5),false,(801851/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(6892/15625)⟩, ⟨areaIndex (1,2,4),true,(239041/500000)⟩, ⟨areaIndex (3,4,5),true,(151361/500000)⟩,
   ⟨areaIndex (2,4,5),true,(515279/1000000)⟩, ⟨areaIndex (2,3,4),true,(301849/1000000)⟩, ⟨areaIndex (1,4,5),true,(26929/62500)⟩,
   ⟨areaIndex (1,2,3),true,(53081/125000)⟩, ⟨areaIndex (0,3,4),true,(69153/200000)⟩, ⟨areaIndex (3,5,7),false,(71153/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[7, 1, 207, 5, 24],⟨areaIndex (3,4,7),true,(59993/500000)⟩⟩, .regular ⟨.polynomial 68,[37, 8, 11, 5, 28],⟨areaIndex (0,2,4),true,(588357/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 214, 223, 6, 30],⟨areaIndex (2,4,8),true,(1673/10000)⟩⟩, .regular ⟨.polynomial 61,[13, 215, 224, 6, 31],⟨areaIndex (3,4,8),true,(123439/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[233, 212, 52, 29, 6],⟨areaIndex (0,2,5),true,(18459/125000)⟩⟩, .regular ⟨.polynomial 43,[0, 202, 225, 213, 25],⟨areaIndex (0,3,5),true,(174433/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[220, 199, 14, 203, 187],⟨areaIndex (1,5,8),true,(244883/1000000)⟩⟩, .regular ⟨.polynomial 45,[220, 49, 23, 214, 18],⟨areaIndex (1,2,7),true,(240097/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[52, 205, 228, 26, 28],⟨areaIndex (0,3,8),true,(153939/1000000)⟩⟩, .regular ⟨.polynomial 64,[18, 230, 16, 50, 13, 0, 36],⟨areaIndex (0,2,8),true,(190933/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 7, 207, 8, 230, 17, 33],⟨areaIndex (0,3,8),true,(159601/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 3, 19, 218, 225, 215, 38],⟨areaIndex (2,5,7),true,(322271/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(322271/1000000)⟩, ⟨areaIndex (0,3,8),true,(159601/1000000)⟩, ⟨areaIndex (0,2,8),true,(190933/500000)⟩,
   ⟨areaIndex (0,3,8),true,(153939/1000000)⟩, ⟨areaIndex (1,2,7),true,(240097/1000000)⟩, ⟨areaIndex (1,5,8),true,(244883/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(174433/1000000)⟩, ⟨areaIndex (0,2,5),true,(18459/125000)⟩, ⟨areaIndex (3,4,8),true,(123439/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1673/10000)⟩, ⟨areaIndex (0,2,4),true,(588357/1000000)⟩, ⟨areaIndex (3,4,7),true,(59993/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[48, 209, 224, 6, 233, 226, 193],⟨areaIndex (0,1,8),true,(59311/200000)⟩⟩, .regular ⟨.polynomial 69,[244, 12, 11, 226, 49, 220, 199],⟨areaIndex (0,3,7),true,(144823/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 207, 222, 226, 39, 10, 16],⟨areaIndex (2,4,8),true,(180143/1000000)⟩⟩, .regular ⟨.polynomial 65,[24, 208, 22, 8, 19, 212, 42],⟨areaIndex (2,5,8),true,(7521/25000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 53, 230, 217, 41, 212, 40],⟨areaIndex (1,7,9),true,(122991/500000)⟩⟩, .regular ⟨.polynomial 54,[231, 208, 214, 0, 10, 213, 39],⟨areaIndex (5,7,9),true,(51879/250000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 239, 230],⟨areaIndex (0,1,4),true,(96511/200000)⟩⟩, .regular ⟨.polynomial 19,[9, 240, 4],⟨areaIndex (0,2,4),true,(655009/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 241, 16],⟨areaIndex (0,3,4),true,(9401/25000)⟩⟩, .regular ⟨.polynomial 22,[13, 234, 228],⟨areaIndex (1,2,3),true,(426097/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[234, 15, 215],⟨areaIndex (1,4,5),true,(430883/1000000)⟩⟩, .regular ⟨.polynomial 57,[230, 227, 22],⟨areaIndex (2,3,4),true,(152993/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(152993/500000)⟩, ⟨areaIndex (1,4,5),true,(430883/1000000)⟩, ⟨areaIndex (1,2,3),true,(426097/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(9401/25000)⟩, ⟨areaIndex (0,2,4),true,(655009/1000000)⟩, ⟨areaIndex (0,1,4),true,(96511/200000)⟩,
   ⟨areaIndex (5,7,9),true,(51879/250000)⟩, ⟨areaIndex (1,7,9),true,(122991/500000)⟩, ⟨areaIndex (2,5,8),true,(7521/25000)⟩,
   ⟨areaIndex (2,4,8),true,(180143/1000000)⟩, ⟨areaIndex (0,3,7),true,(144823/1000000)⟩, ⟨areaIndex (0,1,8),true,(59311/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 66,[20, 221, 217],⟨areaIndex (3,4,5),true,(309439/1000000)⟩⟩, .regular ⟨.polynomial 25,[26, 221, 7],⟨areaIndex (3,5,9),true,(487963/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[29],⟨areaIndex (0,1,4),false,(8733/15625)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (1,3,4),false,(103489/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (3,5,9),false,(568721/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,5),false,(390197/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(426097/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,5),false,(690561/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(347007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 245, 254, 20, 13, 37],⟨areaIndex (2,4,8),true,(9427/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 246, 255, 21, 29, 3, 1],⟨areaIndex (2,5,8),false,(183791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 247, 256, 22, 14, 38],⟨areaIndex (3,4,8),true,(27193/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(27193/200000)⟩, ⟨areaIndex (2,5,8),false,(183791/500000)⟩, ⟨areaIndex (2,4,8),true,(9427/50000)⟩,
   ⟨areaIndex (2,4,5),false,(347007/500000)⟩, ⟨areaIndex (2,3,5),false,(690561/1000000)⟩, ⟨areaIndex (1,2,5),true,(426097/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(390197/1000000)⟩, ⟨areaIndex (3,5,9),false,(568721/1000000)⟩, ⟨areaIndex (1,3,4),false,(103489/200000)⟩,
   ⟨areaIndex (0,1,4),false,(8733/15625)⟩, ⟨areaIndex (3,5,9),true,(487963/1000000)⟩, ⟨areaIndex (3,4,5),true,(309439/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[9, 248, 257, 23, 22, 249, 35],⟨areaIndex (3,7,8),true,(115941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[5, 38, 25, 244, 13, 12],⟨areaIndex (3,4,7),true,(12473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[8, 231, 235, 2, 16, 42, 7],⟨areaIndex (1,2,8),true,(438487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[9, 232, 236, 3, 253, 16],⟨areaIndex (1,5,8),true,(247149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[10, 233, 237, 4, 40, 11],⟨areaIndex (3,8,9),false,(185011/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[12, 23, 237, 42, 19, 10, 256],⟨areaIndex (1,2,7),true,(26901/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[1, 233, 238, 5, 239, 13],⟨areaIndex (3,5,7),false,(259467/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 256, 250],⟨areaIndex (1,2,3),true,(45501/100000)⟩⟩,
   .regular ⟨.polynomial 1,[256, 4, 237],⟨areaIndex (1,4,5),true,(433149/1000000)⟩⟩, .regular ⟨.polynomial 36,[252, 249, 7],⟨areaIndex (2,3,4),true,(31073/100000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 30, 239],⟨areaIndex (2,4,5),true,(29119/50000)⟩⟩, .regular ⟨.polynomial 2,[11, 244, 240],⟨areaIndex (3,4,5),true,(64393/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(64393/200000)⟩, ⟨areaIndex (2,4,5),true,(29119/50000)⟩, ⟨areaIndex (2,3,4),true,(31073/100000)⟩,
   ⟨areaIndex (1,4,5),true,(433149/1000000)⟩, ⟨areaIndex (1,2,3),true,(45501/100000)⟩, ⟨areaIndex (3,5,7),false,(259467/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26901/100000)⟩, ⟨areaIndex (3,8,9),false,(185011/500000)⟩, ⟨areaIndex (1,5,8),true,(247149/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(438487/1000000)⟩, ⟨areaIndex (3,4,7),true,(12473/100000)⟩, ⟨areaIndex (3,7,8),true,(115941/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[4, 1, 17, 2, 16],⟨areaIndex (1,2,4),true,(575459/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 1, 263, 3, 17],⟨areaIndex (1,3,4),true,(60607/125000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 2, 264, 4, 22],⟨areaIndex (2,3,5),true,(64707/100000)⟩⟩, .regular ⟨.polynomial 40,[23, 19, 265, 5, 3],⟨areaIndex (1,2,3),false,(524907/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 20, 266, 6, 8],⟨areaIndex (3,4,5),false,(11607/31250)⟩⟩, .regular ⟨.polynomial 40,[25, 21, 9, 5, 7],⟨areaIndex (1,3,5),false,(1357/2000)⟩⟩,
   .regular ⟨.polynomial 70,[4, 261, 267, 8, 2],⟨areaIndex (3,4,7),true,(140957/1000000)⟩⟩, .regular ⟨.polynomial 67,[269, 0, 268, 7, 27],⟨areaIndex (3,5,7),true,(222967/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 0, 263, 8, 24],⟨areaIndex (3,4,7),true,(143687/1000000)⟩⟩, .regular ⟨.polynomial 71,[8, 9, 12, 11, 29],⟨areaIndex (2,4,5),true,(154543/250000)⟩⟩,
   .regular ⟨.polynomial 62,[287, 7, 52, 27, 4],⟨areaIndex (0,2,5),true,(39647/200000)⟩⟩, .regular ⟨.polynomial 43,[0, 256, 279, 8, 24],⟨areaIndex (0,3,5),true,(106933/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(106933/500000)⟩, ⟨areaIndex (0,2,5),true,(39647/200000)⟩, ⟨areaIndex (2,4,5),true,(154543/250000)⟩,
   ⟨areaIndex (3,4,7),true,(143687/1000000)⟩, ⟨areaIndex (3,5,7),true,(222967/1000000)⟩, ⟨areaIndex (3,4,7),true,(140957/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(1357/2000)⟩, ⟨areaIndex (3,4,5),false,(11607/31250)⟩, ⟨areaIndex (1,2,3),false,(524907/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(64707/100000)⟩, ⟨areaIndex (1,3,4),true,(60607/125000)⟩, ⟨areaIndex (1,2,4),true,(575459/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[9, 253, 2, 257, 7],⟨areaIndex (2,5,8),true,(316801/1000000)⟩⟩, .regular ⟨.polynomial 72,[30, 282, 0, 42, 22, 283, 250],⟨areaIndex (1,5,8),true,(54267/200000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 259, 274, 2, 283, 276, 9],⟨areaIndex (0,1,8),true,(326129/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 276, 18, 270, 32, 6, 20],⟨areaIndex (1,2,4),true,(38299/62500)⟩⟩,
   .regular ⟨.polynomial 65,[20, 257, 18, 2, 0, 261, 29],⟨areaIndex (1,3,4),true,(249763/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 286, 277],⟨areaIndex (0,1,4),true,(512129/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (0,1,4),false,(250237/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(250237/500000)⟩, ⟨areaIndex (0,1,4),true,(512129/1000000)⟩, ⟨areaIndex (1,3,4),true,(249763/500000)⟩,
   ⟨areaIndex (1,2,4),true,(38299/62500)⟩, ⟨areaIndex (0,1,8),true,(326129/1000000)⟩, ⟨areaIndex (1,5,8),true,(54267/200000)⟩,
   ⟨areaIndex (2,5,8),true,(316801/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (0,1,4)) (low := (512129/1000000))
    (high := (250237/500000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpmpStage0
