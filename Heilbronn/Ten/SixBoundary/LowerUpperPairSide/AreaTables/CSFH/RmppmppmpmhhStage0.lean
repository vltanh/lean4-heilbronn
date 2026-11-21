module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(15019/25000)), ((74899/500000),(201211/500000)), ((640841/1000000),(440367/500000)), ((51/80),(907/1000)), ((640841/1000000),(440367/500000)), ((778407/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((241609/500000),(393867/500000)), ((246309/1000000),(17849/31250)), ((70551/200000),(8683/15625)), ((590353/1000000),(893069/1000000)), ((793759/1000000),(1)), ((127233/1000000),(516141/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,7) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(331900644597/500000000000)⟩, ⟨areaIndex (2,8,9),false,(469446765097/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(527979/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(440367/500000)⟩, ⟨areaIndex (2,3,5),false,(940401787/1000000000)⟩, ⟨areaIndex (1,8,9),false,(733466221957/1000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(463759444759/500000000000)⟩, ⟨areaIndex (1,5,7),false,(11304622251/15625000000)⟩, ⟨areaIndex (1,4,9),false,(787725125981/1000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩, ⟨areaIndex (1,3,5),false,(493034393/500000000)⟩, ⟨areaIndex (1,2,4),false,(91367/125000)⟩,
   ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,4,9),false,(210679959889/250000000000)⟩,
   ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩, ⟨areaIndex (0,2,3),false,(1360118719/1562500000)⟩,
   ⟨areaIndex (0,1,9),false,(294042121519/500000000000)⟩, ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (0,1,3),false,(1131246427/1562500000)⟩,
   ⟨areaIndex (0,1,2),false,(1372240973/3125000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(310076685419/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59633/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(532029308501/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(360851461623/500000000000)⟩, ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(371127667739/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(101377647531/500000000000)⟩, ⟨areaIndex (0,2,4),true,(640841/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(335985301181/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (331900644597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (469446765097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (527979/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (940401787/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (733466221957/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (463759444759/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (11304622251/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (787725125981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (331479731467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (493034393/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (91367/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (82869869/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (210679959889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (273394365711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1360118719/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (294042121519/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (124918428763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (1131246427/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (1372240973/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (310076685419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59633/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (532029308501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (360851461623/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (20468627/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (371127667739/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (101377647531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (640841/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (335985301181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (208932383367/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 1 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 3 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 2 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 5 6 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 8 0 3 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 1 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 6 7 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,6,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,6,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (5,6,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,9) 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 1 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 3 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 9 0 1 3 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,5,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (4,5,9) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 6 0 5 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 2 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,5,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,3,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,6,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,6,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 63, 25],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩, .regular ⟨.polynomial 1,[78, 56, 76, 58, 21],⟨areaIndex (1,5,7),true,(290061/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 52, 54, 53, 9],⟨areaIndex (1,6,9),true,(50581/500000)⟩⟩, .regular ⟨.polynomial 3,[76, 44, 75, 47, 5],⟨areaIndex (0,2,7),true,(148593/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 45, 48, 47, 6],⟨areaIndex (2,5,7),true,(2166/15625)⟩⟩, .regular ⟨.polynomial 5,[78, 41, 75, 54, 7],⟨areaIndex (0,3,4),true,(133887/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 8, 76, 51, 79],⟨areaIndex (4,5,8),false,(349777/1000000)⟩⟩, .regular ⟨.polynomial 7,[52, 33, 2, 36, 7],⟨areaIndex (2,5,8),true,(29163/250000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 33, 71, 60, 21],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩, .regular ⟨.polynomial 9,[78, 34, 72, 37, 22],⟨areaIndex (4,7,9),true,(102043/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 88, 8, 4, 65, 81, 20],⟨areaIndex (0,4,7),true,(160761/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 81, 37, 5, 44, 0, 26],⟨areaIndex (3,7,8),true,(3049/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3049/31250)⟩, ⟨areaIndex (0,4,7),true,(160761/1000000)⟩, ⟨areaIndex (4,7,9),true,(102043/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(72877/500000)⟩, ⟨areaIndex (2,5,8),true,(29163/250000)⟩, ⟨areaIndex (4,5,8),false,(349777/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(133887/1000000)⟩, ⟨areaIndex (2,5,7),true,(2166/15625)⟩, ⟨areaIndex (0,2,7),true,(148593/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(50581/500000)⟩, ⟨areaIndex (1,5,7),true,(290061/1000000)⟩, ⟨areaIndex (0,5,7),false,(434833/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 81, 36, 6, 44, 82, 27],⟨areaIndex (3,8,9),true,(33337/250000)⟩⟩, .regular ⟨.polynomial 13,[86, 68, 57, 92, 9, 71, 25],⟨areaIndex (0,4,7),true,(185217/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 93, 77, 71, 80, 69, 23],⟨areaIndex (0,5,7),true,(49749/250000)⟩⟩, .regular ⟨.polynomial 14,[40, 94, 78, 72, 81, 70, 14],⟨areaIndex (1,3,9),true,(75849/250000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 73, 41, 72, 43, 71, 25],⟨areaIndex (5,6,7),true,(9589/62500)⟩⟩, .regular ⟨.polynomial 16,[66, 92, 11, 77, 90, 72, 34],⟨areaIndex (1,4,7),true,(30249/250000)⟩⟩,
   .regular ⟨.polynomial 17,[97, 62, 73, 91, 93, 67, 29],⟨areaIndex (0,3,7),true,(180227/1000000)⟩⟩, .regular ⟨.polynomial 18,[98, 48, 76, 89, 96, 55, 35],⟨areaIndex (1,4,8),true,(184637/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 90, 5, 56, 1, 49, 36],⟨areaIndex (4,7,8),true,(493/5000)⟩⟩, .regular ⟨.polynomial 20,[53, 1, 73, 57, 5, 50, 31],⟨areaIndex (4,8,9),true,(146309/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[71, 5, 60, 64, 67, 53, 26],⟨areaIndex (4,6,7),true,(97287/1000000)⟩⟩, .regular ⟨.polynomial 22,[99, 87, 20],⟨areaIndex (0,1,9),true,(143581/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(143581/500000)⟩, ⟨areaIndex (4,6,7),true,(97287/1000000)⟩, ⟨areaIndex (4,8,9),true,(146309/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(493/5000)⟩, ⟨areaIndex (1,4,8),true,(184637/1000000)⟩, ⟨areaIndex (0,3,7),true,(180227/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(30249/250000)⟩, ⟨areaIndex (5,6,7),true,(9589/62500)⟩, ⟨areaIndex (1,3,9),true,(75849/250000)⟩,
   ⟨areaIndex (0,5,7),true,(49749/250000)⟩, ⟨areaIndex (0,4,7),true,(185217/1000000)⟩, ⟨areaIndex (3,8,9),true,(33337/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5, 87, 54],⟨areaIndex (0,3,9),true,(366227/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 88, 15],⟨areaIndex (0,4,9),true,(19013/50000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 89, 51],⟨areaIndex (0,5,9),true,(96249/250000)⟩⟩, .regular ⟨.polynomial 26,[87, 9, 71],⟨areaIndex (1,2,4),true,(76749/250000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 19, 58],⟨areaIndex (1,3,9),true,(165877/500000)⟩⟩, .regular ⟨.polynomial 28,[82, 80, 12],⟨areaIndex (1,5,7),true,(10607/31250)⟩⟩,
   .regular ⟨.polynomial 29,[74, 71, 9],⟨areaIndex (2,4,8),true,(1423/5000)⟩⟩, .regular ⟨.polynomial 30,[64, 19, 57],⟨areaIndex (3,5,7),true,(17723/62500)⟩⟩,
   .regular ⟨.polynomial 31,[65, 19, 56],⟨areaIndex (3,5,9),true,(79837/250000)⟩⟩, .regular ⟨.polynomial 32,[62, 11, 57],⟨areaIndex (4,5,9),true,(332309/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 59, 57],⟨areaIndex (5,6,9),true,(10607/31250)⟩⟩, .support 34 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [110, 56] ⟨areaIndex (0,2,7),true,(3981/25000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3981/25000)⟩, ⟨areaIndex (5,6,9),true,(10607/31250)⟩, ⟨areaIndex (4,5,9),true,(332309/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(79837/250000)⟩, ⟨areaIndex (3,5,7),true,(17723/62500)⟩, ⟨areaIndex (2,4,8),true,(1423/5000)⟩,
   ⟨areaIndex (1,5,7),true,(10607/31250)⟩, ⟨areaIndex (1,3,9),true,(165877/500000)⟩, ⟨areaIndex (1,2,4),true,(76749/250000)⟩,
   ⟨areaIndex (0,5,9),true,(96249/250000)⟩, ⟨areaIndex (0,4,9),true,(19013/50000)⟩, ⟨areaIndex (0,3,9),true,(366227/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[107],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 36,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,9, false⟩,[56, 35, 102, 114, 52, 46],⟨areaIndex (4,6,9),false,(140151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[54, 68, 106, 109, 114, 21, 9],⟨areaIndex (1,7,8),true,(185021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[55, 69, 107, 110, 21, 77, 8],⟨areaIndex (3,7,8),true,(17531/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[56, 70, 108, 111, 16, 76, 8],⟨areaIndex (3,8,9),true,(177969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[55, 67, 105, 27, 61, 60],⟨areaIndex (0,1,7),false,(449321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[56, 68, 106, 28, 123, 105, 102],⟨areaIndex (1,2,7),true,(60431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[57, 69, 107, 29, 121, 50],⟨areaIndex (1,5,7),false,(317853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[58, 70, 108, 30, 21, 97],⟨areaIndex (1,7,9),true,(4593/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[59, 71, 109, 31, 20, 12],⟨areaIndex (4,7,9),true,(106741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[59, 94, 102, 3, 125, 120, 41],⟨areaIndex (0,4,7),true,(29169/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(29169/125000)⟩, ⟨areaIndex (4,7,9),true,(106741/1000000)⟩, ⟨areaIndex (1,7,9),true,(4593/31250)⟩,
   ⟨areaIndex (1,5,7),false,(317853/500000)⟩, ⟨areaIndex (1,2,7),true,(60431/500000)⟩, ⟨areaIndex (0,1,7),false,(449321/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(177969/1000000)⟩, ⟨areaIndex (3,7,8),true,(17531/125000)⟩, ⟨areaIndex (1,7,8),true,(185021/1000000)⟩,
   ⟨areaIndex (4,6,9),false,(140151/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[60, 95, 103, 4, 28, 17, 84],⟨areaIndex (4,7,8),true,(33183/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[60, 93, 31, 5, 20, 95, 84],⟨areaIndex (3,7,9),true,(123377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[5, 33, 101, 103, 102, 4],⟨areaIndex (1,6,9),true,(123029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[56, 73, 5, 11, 109, 87, 86],⟨areaIndex (3,4,7),true,(10197/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[54, 3, 93, 96, 97, 44],⟨areaIndex (2,5,7),true,(14279/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[55, 4, 94, 97, 56, 46],⟨areaIndex (4,5,7),false,(316037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[0, 80, 5, 83, 99, 1],⟨areaIndex (2,5,8),true,(1539/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[16, 78, 8, 32, 27, 116, 114],⟨areaIndex (1,2,7),true,(607/5000)⟩⟩,
   .regular ⟨.polynomial 37,[132, 120, 5],⟨areaIndex (0,1,9),true,(309029/1000000)⟩⟩, .regular ⟨.polynomial 38,[38, 120, 7],⟨areaIndex (0,3,9),true,(99151/250000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 113, 105],⟨areaIndex (1,2,3),true,(1537/5000)⟩⟩, .regular ⟨.polynomial 40,[103, 100, 10],⟨areaIndex (2,4,8),true,(79683/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(79683/250000)⟩, ⟨areaIndex (1,2,3),true,(1537/5000)⟩, ⟨areaIndex (0,3,9),true,(99151/250000)⟩,
   ⟨areaIndex (0,1,9),true,(309029/1000000)⟩, ⟨areaIndex (1,2,7),true,(607/5000)⟩, ⟨areaIndex (2,5,8),true,(1539/12500)⟩,
   ⟨areaIndex (4,5,7),false,(316037/500000)⟩, ⟨areaIndex (2,5,7),true,(14279/100000)⟩, ⟨areaIndex (3,4,7),true,(10197/100000)⟩,
   ⟨areaIndex (1,6,9),true,(123029/1000000)⟩, ⟨areaIndex (3,7,9),true,(123377/1000000)⟩, ⟨areaIndex (4,7,8),true,(33183/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[93, 19, 86],⟨areaIndex (3,5,7),true,(40781/125000)⟩⟩, .regular ⟨.polynomial 42,[94, 19, 85],⟨areaIndex (3,5,9),true,(363969/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[91, 13, 88],⟨areaIndex (4,5,7),true,(79683/250000)⟩⟩, .regular ⟨.polynomial 4,[108, 104, 107, 8, 65],⟨areaIndex (2,5,7),true,(14393/100000)⟩⟩,
   .regular ⟨.polynomial 7,[109, 90, 0, 93, 10],⟨areaIndex (2,5,8),true,(15411/125000)⟩⟩, .regular ⟨.polynomial 44,[17, 90, 128, 2, 64],⟨areaIndex (4,7,9),true,(118077/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 91, 129, 118, 79],⟨areaIndex (1,7,9),true,(37563/250000)⟩⟩, .regular ⟨.polynomial 14,[92, 146, 130, 124, 40, 122, 76],⟨areaIndex (0,5,7),true,(42773/200000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 125, 93, 124, 33, 123, 77],⟨areaIndex (5,6,7),true,(161901/1000000)⟩⟩, .regular ⟨.polynomial 45,[127, 5, 17, 131, 124, 114, 31],⟨areaIndex (1,4,7),true,(128511/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 140, 43, 106, 12, 99, 86],⟨areaIndex (4,8,9),true,(42901/250000)⟩⟩, .regular ⟨.polynomial 47,[150, 96, 126, 44, 146, 9, 77],⟨areaIndex (0,3,7),true,(189983/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(189983/1000000)⟩, ⟨areaIndex (4,8,9),true,(42901/250000)⟩, ⟨areaIndex (1,4,7),true,(128511/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(161901/1000000)⟩, ⟨areaIndex (0,5,7),true,(42773/200000)⟩, ⟨areaIndex (1,7,9),true,(37563/250000)⟩,
   ⟨areaIndex (4,7,9),true,(118077/1000000)⟩, ⟨areaIndex (2,5,8),true,(15411/125000)⟩, ⟨areaIndex (2,5,7),true,(14393/100000)⟩,
   ⟨areaIndex (4,5,7),true,(79683/250000)⟩, ⟨areaIndex (3,5,9),true,(363969/1000000)⟩, ⟨areaIndex (3,5,7),true,(40781/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[121, 3, 110, 114, 117, 103, 34],⟨areaIndex (4,6,7),true,(3187/31250)⟩⟩, .regular ⟨.polynomial 23,[1, 136, 23],⟨areaIndex (0,3,9),true,(10159/25000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 137, 8],⟨areaIndex (0,4,9),true,(444429/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 138, 100],⟨areaIndex (0,5,9),true,(79973/200000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 6, 120],⟨areaIndex (1,2,4),true,(342911/1000000)⟩⟩, .regular ⟨.polynomial 27,[132, 10, 27],⟨areaIndex (1,3,9),true,(366629/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[107, 7, 102],⟨areaIndex (4,5,9),true,(89401/250000)⟩⟩, .regular ⟨.polynomial 33,[10, 104, 102],⟨areaIndex (5,6,9),true,(347901/1000000)⟩⟩,
   .support 48 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [20, 81] ⟨areaIndex (4,8,9),true,(43117/250000)⟩, .regular ⟨.polynomial 49,[22],⟨areaIndex (1,2,5),true,(1537/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[99, 129, 10, 46, 152, 22, 118],⟨areaIndex (4,7,8),true,(71133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[98, 112, 150, 153, 11, 31, 22],⟨areaIndex (3,7,8),true,(31017/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(31017/200000)⟩, ⟨areaIndex (4,7,8),true,(71133/500000)⟩, ⟨areaIndex (1,2,5),true,(1537/5000)⟩,
   ⟨areaIndex (4,8,9),true,(43117/250000)⟩, ⟨areaIndex (5,6,9),true,(347901/1000000)⟩, ⟨areaIndex (4,5,9),true,(89401/250000)⟩,
   ⟨areaIndex (1,3,9),true,(366629/1000000)⟩, ⟨areaIndex (1,2,4),true,(342911/1000000)⟩, ⟨areaIndex (0,5,9),true,(79973/200000)⟩,
   ⟨areaIndex (0,4,9),true,(444429/1000000)⟩, ⟨areaIndex (0,3,9),true,(10159/25000)⟩, ⟨areaIndex (4,6,7),true,(3187/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[99, 113, 151, 154, 10, 119, 22],⟨areaIndex (3,8,9),true,(3006/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[98, 110, 148, 17, 165, 3, 144],⟨areaIndex (1,2,7),true,(31279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[99, 111, 149, 18, 11, 7],⟨areaIndex (4,7,9),true,(120143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[98, 131, 17, 1, 9, 133, 122],⟨areaIndex (3,7,9),true,(63907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[43, 19, 139, 141, 140, 21],⟨areaIndex (1,6,9),true,(123509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[91, 6, 130, 133, 134, 24],⟨areaIndex (2,5,7),true,(143959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[36, 116, 7, 119, 135, 0],⟨areaIndex (2,5,8),true,(30823/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[52, 114, 4, 18, 14, 152, 150],⟨areaIndex (1,2,7),true,(63083/500000)⟩⟩,
   .regular ⟨.polynomial 37,[168, 156, 3],⟨areaIndex (0,1,9),true,(309509/1000000)⟩⟩, .regular ⟨.polynomial 50,[45, 156, 6],⟨areaIndex (0,4,9),true,(89299/200000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 149, 141],⟨areaIndex (1,2,3),true,(156083/500000)⟩⟩, .regular ⟨.polynomial 40,[139, 136, 12],⟨areaIndex (2,4,8),true,(164133/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(164133/500000)⟩, ⟨areaIndex (1,2,3),true,(156083/500000)⟩, ⟨areaIndex (0,4,9),true,(89299/200000)⟩,
   ⟨areaIndex (0,1,9),true,(309509/1000000)⟩, ⟨areaIndex (1,2,7),true,(63083/500000)⟩, ⟨areaIndex (2,5,8),true,(30823/250000)⟩,
   ⟨areaIndex (2,5,7),true,(143959/1000000)⟩, ⟨areaIndex (1,6,9),true,(123509/1000000)⟩, ⟨areaIndex (3,7,9),true,(63907/500000)⟩,
   ⟨areaIndex (4,7,9),true,(120143/1000000)⟩, ⟨areaIndex (1,2,7),true,(31279/250000)⟩, ⟨areaIndex (3,8,9),true,(3006/15625)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 51,[6, 136, 121],⟨areaIndex (2,5,9),true,(329959/1000000)⟩⟩, .regular ⟨.polynomial 41,[130, 13, 123],⟨areaIndex (3,5,7),true,(68217/200000)⟩⟩,
   .regular ⟨.polynomial 42,[131, 13, 122],⟨areaIndex (3,5,9),true,(23649/62500)⟩⟩, .regular ⟨.polynomial 52,[128, 18, 123],⟨areaIndex (4,5,9),true,(89617/250000)⟩⟩,
   .regular ⟨.polynomial 4,[145, 141, 144, 9, 102],⟨areaIndex (2,5,7),true,(3599/25000)⟩⟩, .regular ⟨.polynomial 8,[8, 126, 164, 153, 114],⟨areaIndex (1,7,9),true,(37581/250000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 127, 165, 2, 115],⟨areaIndex (4,7,9),true,(60291/500000)⟩⟩, .regular ⟨.polynomial 14,[128, 182, 166, 160, 27, 158, 112],⟨areaIndex (0,5,7),true,(215951/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[127, 161, 129, 160, 24, 159, 113],⟨areaIndex (5,6,7),true,(16309/100000)⟩⟩, .regular ⟨.polynomial 53,[130, 181, 168, 158, 29, 156, 104],⟨areaIndex (1,6,9),true,(62651/500000)⟩⟩,
   .regular ⟨.polynomial 54,[100, 15, 142, 69, 176, 154, 109],⟨areaIndex (0,3,8),true,(24297/200000)⟩⟩, .regular ⟨.polynomial 45,[165, 6, 55, 25, 162, 152, 69],⟨areaIndex (1,4,7),true,(131709/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(131709/1000000)⟩, ⟨areaIndex (0,3,8),true,(24297/200000)⟩, ⟨areaIndex (1,6,9),true,(62651/500000)⟩,
   ⟨areaIndex (5,6,7),true,(16309/100000)⟩, ⟨areaIndex (0,5,7),true,(215951/1000000)⟩, ⟨areaIndex (4,7,9),true,(60291/500000)⟩,
   ⟨areaIndex (1,7,9),true,(37581/250000)⟩, ⟨areaIndex (2,5,7),true,(3599/25000)⟩, ⟨areaIndex (4,5,9),true,(89617/250000)⟩,
   ⟨areaIndex (3,5,9),true,(23649/62500)⟩, ⟨areaIndex (3,5,7),true,(68217/200000)⟩, ⟨areaIndex (2,5,9),true,(329959/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 55,[9, 12, 11, 144, 154, 137, 70],⟨areaIndex (4,8,9),true,(36063/200000)⟩⟩, .regular ⟨.polynomial 47,[188, 134, 164, 33, 184, 10, 115],⟨areaIndex (0,3,7),true,(19581/100000)⟩⟩,
   .regular ⟨.polynomial 21,[159, 5, 148, 152, 155, 141, 72],⟨areaIndex (4,6,7),true,(102141/1000000)⟩⟩, .regular ⟨.polynomial 22,[187, 175, 5],⟨areaIndex (0,1,9),true,(155651/500000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 179, 145],⟨areaIndex (0,3,5),true,(61497/200000)⟩⟩, .regular ⟨.polynomial 24,[65, 176, 10],⟨areaIndex (0,4,9),true,(223467/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 177, 139],⟨areaIndex (0,5,9),true,(401951/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 7, 159],⟨areaIndex (1,2,4),true,(2807/8000)⟩⟩,
   .regular ⟨.polynomial 27,[171, 14, 28],⟨areaIndex (1,3,9),true,(185569/500000)⟩⟩, .regular ⟨.polynomial 57,[16, 157, 142],⟨areaIndex (2,5,9),true,(8249/25000)⟩⟩,
   .regular ⟨.polynomial 32,[147, 9, 142],⟨areaIndex (4,5,9),true,(73263/200000)⟩⟩, .regular ⟨.polynomial 33,[14, 144, 142],⟨areaIndex (5,6,9),true,(34909/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(34909/100000)⟩, ⟨areaIndex (4,5,9),true,(73263/200000)⟩, ⟨areaIndex (2,5,9),true,(8249/25000)⟩,
   ⟨areaIndex (1,3,9),true,(185569/500000)⟩, ⟨areaIndex (1,2,4),true,(2807/8000)⟩, ⟨areaIndex (0,5,9),true,(401951/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(223467/500000)⟩, ⟨areaIndex (0,3,5),true,(61497/200000)⟩, ⟨areaIndex (0,1,9),true,(155651/500000)⟩,
   ⟨areaIndex (4,6,7),true,(102141/1000000)⟩, ⟨areaIndex (0,3,7),true,(19581/100000)⟩, ⟨areaIndex (4,8,9),true,(36063/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 49,[25],⟨areaIndex (1,2,5),true,(156083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[138, 168, 11, 85, 191, 25, 157],⟨areaIndex (4,7,8),true,(72961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[137, 151, 189, 192, 12, 70, 24],⟨areaIndex (3,7,8),true,(793/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[136, 148, 186, 19, 11, 175],⟨areaIndex (1,7,9),true,(2353/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[137, 149, 187, 20, 10, 5],⟨areaIndex (4,7,9),true,(121823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[136, 169, 17, 33, 8, 171, 160],⟨areaIndex (3,7,9),true,(32097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[129, 155, 35, 30, 172, 161, 27],⟨areaIndex (3,8,9),true,(199367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[88, 150, 2, 16, 11, 188, 186],⟨areaIndex (1,2,7),true,(127223/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[80, 191, 3],⟨areaIndex (0,4,9),true,(17927/40000)⟩⟩, .regular ⟨.polynomial 39,[1, 184, 176],⟨areaIndex (1,2,3),true,(313223/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[185, 6, 4],⟨areaIndex (1,3,9),true,(18599/50000)⟩⟩, .regular ⟨.polynomial 40,[175, 172, 9],⟨areaIndex (2,4,8),true,(165961/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(165961/500000)⟩, ⟨areaIndex (1,3,9),true,(18599/50000)⟩, ⟨areaIndex (1,2,3),true,(313223/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(17927/40000)⟩, ⟨areaIndex (1,2,7),true,(127223/1000000)⟩, ⟨areaIndex (3,8,9),true,(199367/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(32097/250000)⟩, ⟨areaIndex (4,7,9),true,(121823/1000000)⟩, ⟨areaIndex (1,7,9),true,(2353/15625)⟩,
   ⟨areaIndex (3,7,8),true,(793/5000)⟩, ⟨areaIndex (4,7,8),true,(72961/500000)⟩, ⟨areaIndex (1,2,5),true,(156083/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[165, 9, 158],⟨areaIndex (3,5,7),true,(1723/5000)⟩⟩, .regular ⟨.polynomial 42,[166, 6, 157],⟨areaIndex (3,5,9),true,(385367/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 159, 197, 15, 147],⟨areaIndex (4,7,9),true,(122009/1000000)⟩⟩, .regular ⟨.polynomial 14,[160, 214, 198, 192, 20, 190, 144],⟨areaIndex (0,5,7),true,(54061/250000)⟩⟩,
   .regular ⟨.polynomial 15,[159, 193, 161, 192, 16, 191, 145],⟨areaIndex (5,6,7),true,(20407/125000)⟩⟩, .regular ⟨.polynomial 53,[162, 213, 200, 190, 22, 188, 136],⟨areaIndex (1,6,9),true,(31437/250000)⟩⟩,
   .regular ⟨.polynomial 45,[196, 37, 86, 17, 193, 183, 100],⟨areaIndex (1,4,7),true,(26449/200000)⟩⟩, .regular ⟨.polynomial 55,[5, 7, 21, 175, 185, 168, 101],⟨areaIndex (4,8,9),true,(36879/200000)⟩⟩,
   .regular ⟨.polynomial 47,[219, 165, 195, 25, 215, 6, 146],⟨areaIndex (0,3,7),true,(4953/25000)⟩⟩, .regular ⟨.polynomial 21,[190, 4, 179, 183, 186, 172, 103],⟨areaIndex (4,6,7),true,(102163/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[218, 206, 4],⟨areaIndex (0,1,9),true,(77937/250000)⟩⟩, .regular ⟨.polynomial 24,[95, 206, 8],⟨areaIndex (0,4,9),true,(448361/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(448361/1000000)⟩, ⟨areaIndex (0,1,9),true,(77937/250000)⟩, ⟨areaIndex (4,6,7),true,(102163/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(4953/25000)⟩, ⟨areaIndex (4,8,9),true,(36879/200000)⟩, ⟨areaIndex (1,4,7),true,(26449/200000)⟩,
   ⟨areaIndex (1,6,9),true,(31437/250000)⟩, ⟨areaIndex (5,6,7),true,(20407/125000)⟩, ⟨areaIndex (0,5,7),true,(54061/250000)⟩,
   ⟨areaIndex (4,7,9),true,(122009/1000000)⟩, ⟨areaIndex (3,5,9),true,(385367/1000000)⟩, ⟨areaIndex (3,5,7),true,(1723/5000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[8, 207, 169],⟨areaIndex (0,5,9),true,(100561/250000)⟩⟩, .regular ⟨.polynomial 26,[17, 6, 189],⟨areaIndex (1,2,4),true,(88117/250000)⟩⟩,
   .regular ⟨.polynomial 32,[175, 6, 170],⟨areaIndex (4,5,9),true,(74079/200000)⟩⟩, .regular ⟨.polynomial 33,[10, 172, 170],⟨areaIndex (5,6,9),true,(43657/125000)⟩⟩,
   .regular ⟨.polynomial 49,[18],⟨areaIndex (1,2,5),true,(313223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[166, 196, 8, 113, 219, 17, 185],⟨areaIndex (4,7,8),true,(73689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[165, 179, 217, 220, 9, 98, 17],⟨areaIndex (3,7,8),true,(159591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[164, 176, 214, 15, 8, 203],⟨areaIndex (1,7,9),true,(150659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[165, 177, 215, 16, 8, 5],⟨areaIndex (4,7,9),true,(15331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[164, 197, 14, 25, 22, 199, 188],⟨areaIndex (3,7,9),true,(25699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[157, 183, 63, 22, 200, 189, 20],⟨areaIndex (3,8,9),true,(12699/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[116, 178, 2, 13, 9, 216, 214],⟨areaIndex (1,2,7),true,(25487/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(25487/200000)⟩, ⟨areaIndex (3,8,9),true,(12699/62500)⟩, ⟨areaIndex (3,7,9),true,(25699/200000)⟩,
   ⟨areaIndex (4,7,9),true,(15331/125000)⟩, ⟨areaIndex (1,7,9),true,(150659/1000000)⟩, ⟨areaIndex (3,7,8),true,(159591/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(73689/500000)⟩, ⟨areaIndex (1,2,5),true,(313223/1000000)⟩, ⟨areaIndex (5,6,9),true,(43657/125000)⟩,
   ⟨areaIndex (4,5,9),true,(74079/200000)⟩, ⟨areaIndex (1,2,4),true,(88117/250000)⟩, ⟨areaIndex (0,5,9),true,(100561/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[108, 219, 3],⟨areaIndex (0,4,9),true,(449/1000)⟩⟩, .regular ⟨.polynomial 39,[1, 212, 204],⟨areaIndex (1,2,3),true,(62687/200000)⟩⟩,
   .regular ⟨.polynomial 58,[213, 6, 4],⟨areaIndex (1,3,9),true,(186077/500000)⟩⟩, .regular ⟨.polynomial 40,[203, 200, 9],⟨areaIndex (2,4,8),true,(166689/500000)⟩⟩,
   .regular ⟨.polynomial 41,[193, 9, 186],⟨areaIndex (3,5,7),true,(345591/1000000)⟩⟩, .regular ⟨.polynomial 42,[194, 6, 185],⟨areaIndex (3,5,9),true,(6081/15625)⟩⟩,
   .regular ⟨.polynomial 9,[5, 187, 225, 15, 175],⟨areaIndex (4,7,9),true,(15343/125000)⟩⟩, .regular ⟨.polynomial 14,[188, 242, 226, 220, 18, 218, 172],⟨areaIndex (0,5,7),true,(43257/200000)⟩⟩,
   .regular ⟨.polynomial 15,[187, 221, 189, 220, 16, 219, 173],⟨areaIndex (5,6,7),true,(2041/12500)⟩⟩, .regular ⟨.polynomial 53,[190, 241, 228, 218, 20, 216, 164],⟨areaIndex (1,6,9),true,(12581/100000)⟩⟩,
   .regular ⟨.polynomial 45,[224, 65, 114, 17, 221, 211, 128],⟨areaIndex (1,4,7),true,(33091/250000)⟩⟩, .regular ⟨.polynomial 55,[5, 7, 49, 203, 213, 196, 129],⟨areaIndex (4,8,9),true,(186417/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(186417/1000000)⟩, ⟨areaIndex (1,4,7),true,(33091/250000)⟩, ⟨areaIndex (1,6,9),true,(12581/100000)⟩,
   ⟨areaIndex (5,6,7),true,(2041/12500)⟩, ⟨areaIndex (0,5,7),true,(43257/200000)⟩, ⟨areaIndex (4,7,9),true,(15343/125000)⟩,
   ⟨areaIndex (3,5,9),true,(6081/15625)⟩, ⟨areaIndex (3,5,7),true,(345591/1000000)⟩, ⟨areaIndex (2,4,8),true,(166689/500000)⟩,
   ⟨areaIndex (1,3,9),true,(186077/500000)⟩, ⟨areaIndex (1,2,3),true,(62687/200000)⟩, ⟨areaIndex (0,4,9),true,(449/1000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[247, 193, 223, 23, 243, 6, 174],⟨areaIndex (0,3,7),true,(199297/1000000)⟩⟩, .regular ⟨.polynomial 21,[218, 4, 207, 211, 214, 200, 131],⟨areaIndex (4,6,7),true,(51083/500000)⟩⟩,
   .regular ⟨.polynomial 22,[246, 234, 4],⟨areaIndex (0,1,9),true,(31181/100000)⟩⟩, .regular ⟨.polynomial 24,[123, 234, 8],⟨areaIndex (0,4,9),true,(56137/125000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 235, 197],⟨areaIndex (0,5,9),true,(80457/200000)⟩⟩, .regular ⟨.polynomial 26,[17, 6, 217],⟨areaIndex (1,2,4),true,(352799/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[218, 216, 4],⟨areaIndex (2,4,6),true,(144083/500000)⟩⟩, .regular ⟨.polynomial 32,[204, 7, 199],⟨areaIndex (4,5,9),true,(372417/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 201, 199],⟨areaIndex (5,6,9),true,(2183/6250)⟩⟩, .regular ⟨.polynomial 49,[19],⟨areaIndex (1,2,5),true,(62687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[195, 225, 9, 142, 248, 18, 214],⟨areaIndex (4,7,8),true,(74017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[194, 208, 246, 249, 10, 127, 18],⟨areaIndex (3,7,8),true,(159959/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(159959/1000000)⟩, ⟨areaIndex (4,7,8),true,(74017/500000)⟩, ⟨areaIndex (1,2,5),true,(62687/200000)⟩,
   ⟨areaIndex (5,6,9),true,(2183/6250)⟩, ⟨areaIndex (4,5,9),true,(372417/1000000)⟩, ⟨areaIndex (2,4,6),true,(144083/500000)⟩,
   ⟨areaIndex (1,2,4),true,(352799/1000000)⟩, ⟨areaIndex (0,5,9),true,(80457/200000)⟩, ⟨areaIndex (0,4,9),true,(56137/125000)⟩,
   ⟨areaIndex (0,1,9),true,(31181/100000)⟩, ⟨areaIndex (4,6,7),true,(51083/500000)⟩, ⟨areaIndex (0,3,7),true,(199297/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[193, 205, 243, 16, 9, 232],⟨areaIndex (1,7,9),true,(150669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[194, 206, 244, 17, 9, 5],⟨areaIndex (4,7,9),true,(123061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[193, 226, 15, 26, 23, 228, 217],⟨areaIndex (3,7,9),true,(128517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[186, 212, 92, 23, 229, 218, 21],⟨areaIndex (3,8,9),true,(25639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[145, 207, 2, 14, 10, 245, 243],⟨areaIndex (1,2,7),true,(63739/500000)⟩⟩, .regular ⟨.polynomial 50,[137, 248, 3],⟨areaIndex (0,4,9),true,(449413/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 241, 233],⟨areaIndex (1,2,3),true,(156739/500000)⟩⟩, .regular ⟨.polynomial 58,[242, 6, 4],⟨areaIndex (1,3,9),true,(186093/500000)⟩⟩,
   .regular ⟨.polynomial 40,[232, 229, 9],⟨areaIndex (2,4,8),true,(167017/500000)⟩⟩, .regular ⟨.polynomial 41,[222, 9, 215],⟨areaIndex (3,5,7),true,(345959/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[223, 6, 214],⟨areaIndex (3,5,9),true,(48889/125000)⟩⟩, .regular ⟨.polynomial 9,[5, 216, 254, 15, 204],⟨areaIndex (4,7,9),true,(123109/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(123109/1000000)⟩, ⟨areaIndex (3,5,9),true,(48889/125000)⟩, ⟨areaIndex (3,5,7),true,(345959/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(167017/500000)⟩, ⟨areaIndex (1,3,9),true,(186093/500000)⟩, ⟨areaIndex (1,2,3),true,(156739/500000)⟩,
   ⟨areaIndex (0,4,9),true,(449413/1000000)⟩, ⟨areaIndex (1,2,7),true,(63739/500000)⟩, ⟨areaIndex (3,8,9),true,(25639/125000)⟩,
   ⟨areaIndex (3,7,9),true,(128517/1000000)⟩, ⟨areaIndex (4,7,9),true,(123061/1000000)⟩, ⟨areaIndex (1,7,9),true,(150669/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[217, 271, 255, 249, 19, 247, 201],⟨areaIndex (0,5,7),true,(216291/1000000)⟩⟩, .regular ⟨.polynomial 15,[216, 250, 218, 249, 16, 248, 202],⟨areaIndex (5,6,7),true,(163283/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[219, 270, 257, 247, 21, 245, 193],⟨areaIndex (1,6,9),true,(125819/1000000)⟩⟩, .regular ⟨.polynomial 45,[253, 94, 143, 17, 250, 240, 157],⟨areaIndex (1,4,7),true,(33097/250000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 7, 78, 232, 242, 225, 158],⟨areaIndex (4,8,9),true,(187409/1000000)⟩⟩, .regular ⟨.polynomial 47,[276, 222, 252, 24, 272, 6, 203],⟨areaIndex (0,3,7),true,(199881/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[274, 262, 3],⟨areaIndex (0,1,9),true,(311819/1000000)⟩⟩, .regular ⟨.polynomial 24,[151, 262, 7],⟨areaIndex (0,4,9),true,(449461/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 263, 225],⟨areaIndex (0,5,9),true,(402291/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 5, 245],⟨areaIndex (1,2,4),true,(176433/500000)⟩⟩,
   .regular ⟨.polynomial 32,[231, 5, 226],⟨areaIndex (4,5,9),true,(373409/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 228, 226],⟨areaIndex (5,6,9),true,(349283/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(349283/1000000)⟩, ⟨areaIndex (4,5,9),true,(373409/1000000)⟩, ⟨areaIndex (1,2,4),true,(176433/500000)⟩,
   ⟨areaIndex (0,5,9),true,(402291/1000000)⟩, ⟨areaIndex (0,4,9),true,(449461/1000000)⟩, ⟨areaIndex (0,1,9),true,(311819/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(199881/1000000)⟩, ⟨areaIndex (4,8,9),true,(187409/1000000)⟩, ⟨areaIndex (1,4,7),true,(33097/250000)⟩,
   ⟨areaIndex (1,6,9),true,(125819/1000000)⟩, ⟨areaIndex (5,6,7),true,(163283/1000000)⟩, ⟨areaIndex (0,5,7),true,(216291/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[17],⟨areaIndex (1,2,5),true,(156739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[222, 252, 7, 169, 275, 16, 241],⟨areaIndex (4,7,8),true,(74173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[221, 235, 273, 276, 8, 154, 16],⟨areaIndex (3,7,8),true,(160121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[220, 232, 270, 14, 8, 259],⟨areaIndex (1,7,9),true,(15067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[221, 233, 271, 15, 8, 5],⟨areaIndex (4,7,9),true,(1926/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[220, 253, 13, 24, 21, 255, 244],⟨areaIndex (3,7,9),true,(128521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[213, 239, 119, 21, 256, 245, 19],⟨areaIndex (3,8,9),true,(12879/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[172, 234, 2, 41, 9, 272, 270],⟨areaIndex (1,2,7),true,(127487/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[267, 4, 2],⟨areaIndex (1,3,9),true,(372191/1000000)⟩⟩, .regular ⟨.polynomial 40,[257, 254, 7],⟨areaIndex (2,4,8),true,(167173/500000)⟩⟩,
   .regular ⟨.polynomial 41,[247, 7, 240],⟨areaIndex (3,5,7),true,(346121/1000000)⟩⟩, .regular ⟨.polynomial 42,[248, 4, 239],⟨areaIndex (3,5,9),true,(6126/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(6126/15625)⟩, ⟨areaIndex (3,5,7),true,(346121/1000000)⟩, ⟨areaIndex (2,4,8),true,(167173/500000)⟩,
   ⟨areaIndex (1,3,9),true,(372191/1000000)⟩, ⟨areaIndex (1,2,7),true,(127487/1000000)⟩, ⟨areaIndex (3,8,9),true,(12879/62500)⟩,
   ⟨areaIndex (3,7,9),true,(128521/1000000)⟩, ⟨areaIndex (4,7,9),true,(1926/15625)⟩, ⟨areaIndex (1,7,9),true,(15067/100000)⟩,
   ⟨areaIndex (3,7,8),true,(160121/1000000)⟩, ⟨areaIndex (4,7,8),true,(74173/500000)⟩, ⟨areaIndex (1,2,5),true,(156739/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[241, 295, 279, 273, 15, 271, 225],⟨areaIndex (0,5,7),true,(54073/250000)⟩⟩, .regular ⟨.polynomial 15,[240, 274, 242, 273, 13, 272, 226],⟨areaIndex (5,6,7),true,(40821/250000)⟩⟩,
   .regular ⟨.polynomial 45,[276, 117, 166, 13, 273, 263, 180],⟨areaIndex (1,4,7),true,(132393/1000000)⟩⟩, .regular ⟨.polynomial 47,[298, 244, 274, 18, 294, 3, 225],⟨areaIndex (0,3,7),true,(25021/125000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 283, 245],⟨areaIndex (0,5,9),true,(100573/250000)⟩⟩, .regular ⟨.polynomial 33,[3, 246, 244],⟨areaIndex (5,6,9),true,(87321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[239, 269, 2, 186, 292, 8, 258],⟨areaIndex (4,7,8),true,(74249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[238, 252, 290, 293, 3, 171, 8],⟨areaIndex (3,7,8),true,(80099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[235, 268, 5, 12, 11, 270, 259],⟨areaIndex (3,7,9),true,(64261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[228, 254, 134, 11, 271, 260, 9],⟨areaIndex (3,8,9),true,(206531/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[281, 18, 1],⟨areaIndex (1,3,9),true,(11631/31250)⟩⟩, .regular ⟨.polynomial 40,[271, 268, 4],⟨areaIndex (2,4,8),true,(167249/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(167249/500000)⟩, ⟨areaIndex (1,3,9),true,(11631/31250)⟩, ⟨areaIndex (3,8,9),true,(206531/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64261/500000)⟩, ⟨areaIndex (3,7,8),true,(80099/500000)⟩, ⟨areaIndex (4,7,8),true,(74249/500000)⟩,
   ⟨areaIndex (5,6,9),true,(87321/250000)⟩, ⟨areaIndex (0,5,9),true,(100573/250000)⟩, ⟨areaIndex (0,3,7),true,(25021/125000)⟩,
   ⟨areaIndex (1,4,7),true,(132393/1000000)⟩, ⟨areaIndex (5,6,7),true,(40821/250000)⟩, ⟨areaIndex (0,5,7),true,(54073/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[261, 4, 254],⟨areaIndex (3,5,7),true,(173099/500000)⟩⟩, .regular ⟨.polynomial 42,[262, 3, 253],⟨areaIndex (3,5,9),true,(392531/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[261, 5, 253],⟨areaIndex (3,6,9),true,(157261/500000)⟩⟩, .regular ⟨.polynomial 47,[310, 256, 286, 10, 306, 1, 237],⟨areaIndex (0,3,7),true,(200309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[249, 279, 0, 196, 302, 4, 268],⟨areaIndex (4,7,8),true,(37143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[248, 262, 300, 303, 1, 181, 4],⟨areaIndex (3,7,8),true,(32047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[237, 263, 143, 6, 280, 269, 4],⟨areaIndex (3,8,9),true,(5169/25000)⟩⟩, .regular ⟨.polynomial 40,[279, 276, 2],⟨areaIndex (2,4,8),true,(83643/250000)⟩⟩,
   .regular ⟨.polynomial 41,[269, 2, 262],⟨areaIndex (3,5,7),true,(69247/200000)⟩⟩, .regular ⟨.polynomial 42,[270, 2, 261],⟨areaIndex (3,5,9),true,(9819/25000)⟩⟩,
   .regular ⟨.polynomial 47,[317, 263, 293, 17, 313, 0, 244],⟨areaIndex (0,3,7),true,(100189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[256, 286, 0, 203, 309, 3, 275],⟨areaIndex (4,7,8),true,(2322/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(2322/15625)⟩, ⟨areaIndex (0,3,7),true,(100189/500000)⟩, ⟨areaIndex (3,5,9),true,(9819/25000)⟩,
   ⟨areaIndex (3,5,7),true,(69247/200000)⟩, ⟨areaIndex (2,4,8),true,(83643/250000)⟩, ⟨areaIndex (3,8,9),true,(5169/25000)⟩,
   ⟨areaIndex (3,7,8),true,(32047/200000)⟩, ⟨areaIndex (4,7,8),true,(37143/250000)⟩, ⟨areaIndex (0,3,7),true,(200309/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(157261/500000)⟩, ⟨areaIndex (3,5,9),true,(392531/1000000)⟩, ⟨areaIndex (3,5,7),true,(173099/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[255, 269, 307, 310, 1, 188, 3],⟨areaIndex (3,7,8),true,(160253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[244, 270, 150, 5, 287, 276, 3],⟨areaIndex (3,8,9),true,(25859/125000)⟩⟩,
   .regular ⟨.polynomial 40,[286, 283, 2],⟨areaIndex (2,4,8),true,(20913/62500)⟩⟩, .regular ⟨.polynomial 41,[276, 2, 269],⟨areaIndex (3,5,7),true,(346253/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[277, 2, 268],⟨areaIndex (3,5,9),true,(49109/125000)⟩⟩, .regular ⟨.polynomial 43,[274, 5, 271],⟨areaIndex (4,5,7),true,(20913/62500)⟩⟩,
   .regular ⟨.polynomial 47,[325, 271, 301, 25, 321, 1, 252],⟨areaIndex (0,3,7),true,(200411/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 310, 22],⟨areaIndex (0,3,9),true,(421933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,5, false⟩,[205, 299, 313, 324, 135, 305, 4],⟨areaIndex (3,5,6),true,(401243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[206, 300, 314, 325, 320, 303, 3],⟨areaIndex (4,5,6),true,(342881/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(342881/1000000)⟩, ⟨areaIndex (3,5,6),true,(401243/1000000)⟩, ⟨areaIndex (0,3,9),true,(421933/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(200411/1000000)⟩, ⟨areaIndex (4,5,7),true,(20913/62500)⟩, ⟨areaIndex (3,5,9),true,(49109/125000)⟩,
   ⟨areaIndex (3,5,7),true,(346253/1000000)⟩, ⟨areaIndex (2,4,8),true,(20913/62500)⟩, ⟨areaIndex (3,8,9),true,(25859/125000)⟩,
   ⟨areaIndex (3,7,8),true,(160253/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(24297/200000)⟩, ⟨areaIndex (0,3,9),true,(421933/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(100573/250000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(11631/31250)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,6),true,(144083/500000)⟩, ⟨areaIndex (2,4,8),true,(20913/62500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,6),true,(401243/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(157261/500000)⟩, ⟨areaIndex (4,5,6),true,(342881/1000000)⟩, ⟨areaIndex (5,6,9),true,(87321/250000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhStage0
