module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(15019/25000)), ((74899/500000),(201211/500000)), ((640841/1000000),(440367/500000)), ((51/80),(907/1000)), ((640841/1000000),(440367/500000)), ((778407/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((241609/500000),(393867/500000)), ((246309/1000000),(17849/31250)), ((74899/500000),(70551/200000)), ((590353/1000000),(893069/1000000)), ((793759/1000000),(1)), ((127233/1000000),(516141/1000000))]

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
   Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,7) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(198776020429/250000000000)⟩, ⟨areaIndex (3,5,9),false,(798947413/1000000000)⟩, ⟨areaIndex (2,4,5),false,(440367/500000)⟩,
   ⟨areaIndex (2,3,5),false,(940401787/1000000000)⟩, ⟨areaIndex (1,8,9),false,(379644524969/500000000000)⟩, ⟨areaIndex (1,5,9),false,(463759444759/500000000000)⟩,
   ⟨areaIndex (1,5,8),false,(168368475031/500000000000)⟩, ⟨areaIndex (1,5,7),false,(11304622251/15625000000)⟩, ⟨areaIndex (1,4,9),false,(787725125981/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(440367/500000)⟩, ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩, ⟨areaIndex (1,3,5),false,(493034393/500000000)⟩,
   ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,4,9),false,(210679959889/250000000000)⟩,
   ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩, ⟨areaIndex (0,2,4),false,(440367/500000)⟩,
   ⟨areaIndex (0,2,3),false,(1360118719/1562500000)⟩, ⟨areaIndex (0,1,9),false,(294042121519/500000000000)⟩, ⟨areaIndex (0,1,8),false,(340558525729/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (0,1,3),false,(1131246427/1562500000)⟩, ⟨areaIndex (0,1,2),false,(1372240973/3125000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(38936169633/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(144043/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(59633/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(532029308501/1000000000000)⟩,
   ⟨areaIndex (1,3,8),true,(158918651153/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(360851461623/500000000000)⟩, ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(371127667739/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(202381281/1562500000)⟩,
   ⟨areaIndex (0,2,4),true,(640841/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(335985301181/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (198776020429/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (798947413/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (379644524969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (168368475031/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (340558525729/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (38936169633/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (144043/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (158918651153/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (202381281/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 5 6 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 9 2 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 1 3 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 8 0 1 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 8 0 1 4 7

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

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,6,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (5,6,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[(0,1,7),(0,1,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(1,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,1,9) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,4,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 0 3 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 7 1 5 8 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,4,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 6 0 5 7 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,4,6,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,6,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 64, 27],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩, .regular ⟨.polynomial 1,[32, 31, 27],⟨areaIndex (4,5,9),true,(21359/62500)⟩⟩,
   .regular ⟨.polynomial 2,[80, 56, 79, 57, 24],⟨areaIndex (1,7,8),true,(33607/250000)⟩⟩, .regular ⟨.polynomial 3,[55, 52, 54, 53, 10],⟨areaIndex (1,6,9),true,(50581/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 30, 55, 37, 5],⟨areaIndex (1,5,8),true,(20599/125000)⟩⟩, .regular ⟨.polynomial 4,[62, 31, 56, 38, 11],⟨areaIndex (3,5,9),true,(97747/250000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 32, 47, 37, 6],⟨areaIndex (2,5,8),true,(113807/1000000)⟩⟩, .regular ⟨.polynomial 6,[61, 35, 4, 40, 13],⟨areaIndex (3,7,8),true,(62453/500000)⟩⟩,
   .regular ⟨.polynomial 7,[84, 35, 72, 59, 21],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩, .regular ⟨.polynomial 8,[82, 36, 73, 3, 22],⟨areaIndex (3,7,9),true,(100363/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[80, 37, 74, 8, 23],⟨areaIndex (4,7,9),true,(106787/1000000)⟩⟩, .regular ⟨.polynomial 10,[38, 93, 75, 68, 78, 66, 21],⟨areaIndex (0,5,7),true,(49749/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(49749/250000)⟩, ⟨areaIndex (4,7,9),true,(106787/1000000)⟩, ⟨areaIndex (3,7,9),true,(100363/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(72877/500000)⟩, ⟨areaIndex (3,7,8),true,(62453/500000)⟩, ⟨areaIndex (2,5,8),true,(113807/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(97747/250000)⟩, ⟨areaIndex (1,5,8),true,(20599/125000)⟩, ⟨areaIndex (1,6,9),true,(50581/500000)⟩,
   ⟨areaIndex (1,7,8),true,(33607/250000)⟩, ⟨areaIndex (4,5,9),true,(21359/62500)⟩, ⟨areaIndex (0,5,7),false,(434833/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[39, 94, 76, 69, 79, 67, 11],⟨areaIndex (1,3,9),true,(75849/250000)⟩⟩, .regular ⟨.polynomial 11,[37, 95, 76, 68, 77, 67, 23],⟨areaIndex (0,7,8),true,(71171/500000)⟩⟩,
   .regular ⟨.polynomial 12,[57, 68, 53, 72, 56, 69, 26],⟨areaIndex (4,7,8),true,(107969/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 72, 42, 71, 44, 70, 25],⟨areaIndex (5,6,7),true,(9589/62500)⟩⟩,
   .regular ⟨.polynomial 14,[90, 11, 51, 96, 87, 73, 25],⟨areaIndex (0,3,8),true,(55131/500000)⟩⟩, .regular ⟨.polynomial 15,[65, 95, 91, 77, 92, 72, 35],⟨areaIndex (1,4,7),true,(12053/100000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 77, 57, 69, 11, 9, 22],⟨areaIndex (2,5,7),true,(739/6250)⟩⟩, .regular ⟨.polynomial 17,[101, 50, 76, 90, 99, 54, 35],⟨areaIndex (1,4,8),true,(184637/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 0, 71, 55, 7, 51, 31],⟨areaIndex (4,8,9),true,(167279/1000000)⟩⟩, .regular ⟨.polynomial 19,[103, 49, 76, 89, 99, 54, 27],⟨areaIndex (0,3,7),true,(6817/31250)⟩⟩,
   .regular ⟨.polynomial 20,[103, 50, 4, 90, 100, 53, 28],⟨areaIndex (0,4,7),true,(101567/500000)⟩⟩, .regular ⟨.polynomial 21,[71, 7, 60, 63, 67, 55, 26],⟨areaIndex (4,6,7),true,(97287/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(97287/1000000)⟩, ⟨areaIndex (0,4,7),true,(101567/500000)⟩, ⟨areaIndex (0,3,7),true,(6817/31250)⟩,
   ⟨areaIndex (4,8,9),true,(167279/1000000)⟩, ⟨areaIndex (1,4,8),true,(184637/1000000)⟩, ⟨areaIndex (2,5,7),true,(739/6250)⟩,
   ⟨areaIndex (1,4,7),true,(12053/100000)⟩, ⟨areaIndex (0,3,8),true,(55131/500000)⟩, ⟨areaIndex (5,6,7),true,(9589/62500)⟩,
   ⟨areaIndex (4,7,8),true,(107969/1000000)⟩, ⟨areaIndex (0,7,8),true,(71171/500000)⟩, ⟨areaIndex (1,3,9),true,(75849/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[103, 89, 20],⟨areaIndex (0,1,9),true,(143581/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 89, 15],⟨areaIndex (0,3,9),true,(411507/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 90, 15],⟨areaIndex (0,4,9),true,(402921/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 91, 54],⟨areaIndex (0,5,9),true,(96249/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 92, 52],⟨areaIndex (0,8,9),true,(164171/500000)⟩⟩, .regular ⟨.polynomial 27,[89, 11, 72],⟨areaIndex (1,2,4),true,(30653/100000)⟩⟩,
   .regular ⟨.polynomial 28,[82, 80, 14],⟨areaIndex (1,5,7),true,(10607/31250)⟩⟩, .regular ⟨.polynomial 29,[37, 82, 57],⟨areaIndex (1,8,9),true,(450263/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 36, 56],⟨areaIndex (1,7,8),false,(65067/125000)⟩⟩, .regular ⟨.polynomial 31,[76, 72, 18],⟨areaIndex (2,4,8),true,(293969/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 72, 61],⟨areaIndex (2,5,9),true,(3803/12500)⟩⟩, .regular ⟨.polynomial 33,[68, 27, 63],⟨areaIndex (3,5,7),true,(155453/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(155453/500000)⟩, ⟨areaIndex (2,5,9),true,(3803/12500)⟩, ⟨areaIndex (2,4,8),true,(293969/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(65067/125000)⟩, ⟨areaIndex (1,8,9),true,(450263/1000000)⟩, ⟨areaIndex (1,5,7),true,(10607/31250)⟩,
   ⟨areaIndex (1,2,4),true,(30653/100000)⟩, ⟨areaIndex (0,8,9),true,(164171/500000)⟩, ⟨areaIndex (0,5,9),true,(96249/250000)⟩,
   ⟨areaIndex (0,4,9),true,(402921/1000000)⟩, ⟨areaIndex (0,3,9),true,(411507/1000000)⟩, ⟨areaIndex (0,1,9),true,(143581/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[67, 15, 62],⟨areaIndex (4,5,9),true,(353279/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 64, 62],⟨areaIndex (5,6,9),true,(10607/31250)⟩⟩,
   .support 36 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [116, 61] ⟨areaIndex (0,2,7),true,(3981/25000)⟩, .support 37 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [117, 59] ⟨areaIndex (1,7,8),true,(4653/25000)⟩,
   .support 38 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [118, 7] ⟨areaIndex (0,1,8),true,(27407/200000)⟩, .regular ⟨.polynomial 39,[113],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 40,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,9, false⟩,[62, 39, 108, 122, 57, 51],⟨areaIndex (4,6,9),false,(140151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[62, 90, 22, 5, 115, 10, 79],⟨areaIndex (4,7,8),true,(143363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[62, 88, 22, 6, 19, 90, 79],⟨areaIndex (3,7,9),true,(15829/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 77, 114, 117, 24, 82, 10],⟨areaIndex (3,7,8),true,(151347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[60, 74, 111, 35, 68, 66],⟨areaIndex (0,1,7),false,(449321/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(449321/1000000)⟩, ⟨areaIndex (3,7,8),true,(151347/1000000)⟩, ⟨areaIndex (3,7,9),true,(15829/125000)⟩,
   ⟨areaIndex (4,7,8),true,(143363/1000000)⟩, ⟨areaIndex (4,6,9),false,(140151/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(27407/200000)⟩, ⟨areaIndex (1,7,8),true,(4653/25000)⟩,
   ⟨areaIndex (0,2,7),true,(3981/25000)⟩, ⟨areaIndex (5,6,9),true,(10607/31250)⟩, ⟨areaIndex (4,5,9),true,(353279/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[61, 75, 112, 36, 131, 110, 107],⟨areaIndex (1,2,7),true,(60431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[62, 76, 113, 37, 129, 54],⟨areaIndex (1,5,7),false,(317853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[63, 77, 114, 38, 25, 101],⟨areaIndex (1,7,9),true,(4593/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[64, 78, 115, 39, 67, 52],⟨areaIndex (3,5,7),false,(130517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[65, 79, 116, 40, 67, 52],⟨areaIndex (4,5,7),false,(319401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[66, 80, 117, 41, 26, 16],⟨areaIndex (4,7,9),true,(113277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[66, 100, 109, 5, 135, 129, 128],⟨areaIndex (0,4,7),true,(115107/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[65, 9, 4, 110, 14, 38, 26],⟨areaIndex (0,7,8),true,(9123/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[6, 40, 106, 108, 107, 5],⟨areaIndex (1,6,9),true,(123029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[61, 81, 6, 17, 115, 92, 91],⟨areaIndex (3,4,7),true,(20333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 86, 11, 91, 140, 138, 136],⟨areaIndex (0,1,8),true,(165803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 87, 14, 90, 103, 40],⟨areaIndex (2,5,8),true,(118249/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(118249/1000000)⟩, ⟨areaIndex (0,1,8),true,(165803/1000000)⟩, ⟨areaIndex (3,4,7),true,(20333/200000)⟩,
   ⟨areaIndex (1,6,9),true,(123029/1000000)⟩, ⟨areaIndex (0,7,8),true,(9123/62500)⟩, ⟨areaIndex (0,4,7),true,(115107/500000)⟩,
   ⟨areaIndex (4,7,9),true,(113277/1000000)⟩, ⟨areaIndex (4,5,7),false,(319401/500000)⟩, ⟨areaIndex (3,5,7),false,(130517/200000)⟩,
   ⟨areaIndex (1,7,9),true,(4593/31250)⟩, ⟨areaIndex (1,5,7),false,(317853/500000)⟩, ⟨areaIndex (1,2,7),true,(60431/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[16, 85, 6, 36, 30, 121, 119],⟨areaIndex (1,2,7),true,(60669/500000)⟩⟩, .regular ⟨.polynomial 41,[140, 126, 4],⟨areaIndex (0,1,9),true,(309029/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 126, 16],⟨areaIndex (0,3,9),true,(27361/62500)⟩⟩, .regular ⟨.polynomial 43,[7, 127, 87],⟨areaIndex (0,8,9),true,(5187/15625)⟩⟩,
   .regular ⟨.polynomial 44,[107, 103, 19],⟨areaIndex (2,4,8),true,(329363/1000000)⟩⟩, .regular ⟨.polynomial 45,[98, 18, 93],⟨areaIndex (3,5,7),true,(337347/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[97, 21, 94],⟨areaIndex (4,5,7),true,(329363/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 94, 131, 0, 66],⟨areaIndex (4,7,9),true,(119679/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[122, 94, 36, 101, 74],⟨areaIndex (3,8,9),true,(212133/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 96, 133, 120, 82],⟨areaIndex (1,7,9),true,(37563/250000)⟩⟩,
   .regular ⟨.polynomial 10,[97, 152, 134, 127, 42, 125, 80],⟨areaIndex (0,5,7),true,(42773/200000)⟩⟩, .regular ⟨.polynomial 11,[95, 153, 7, 126, 135, 125, 81],⟨areaIndex (0,7,8),true,(37443/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(37443/250000)⟩, ⟨areaIndex (0,5,7),true,(42773/200000)⟩, ⟨areaIndex (1,7,9),true,(37563/250000)⟩,
   ⟨areaIndex (3,8,9),true,(212133/1000000)⟩, ⟨areaIndex (4,7,9),true,(119679/1000000)⟩, ⟨areaIndex (4,5,7),true,(329363/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(337347/1000000)⟩, ⟨areaIndex (2,4,8),true,(329363/1000000)⟩, ⟨areaIndex (0,8,9),true,(5187/15625)⟩,
   ⟨areaIndex (0,3,9),true,(27361/62500)⟩, ⟨areaIndex (0,1,9),true,(309029/1000000)⟩, ⟨areaIndex (1,2,7),true,(60669/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[97, 129, 99, 128, 34, 127, 82],⟨areaIndex (5,6,7),true,(161901/1000000)⟩⟩, .regular ⟨.polynomial 49,[121, 42, 110, 12, 117, 128, 30],⟨areaIndex (1,4,7),true,(128233/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[148, 14, 109, 32, 145, 121, 76],⟨areaIndex (0,3,8),true,(30033/250000)⟩⟩, .regular ⟨.polynomial 51,[70, 113, 101, 14, 126, 114, 79],⟨areaIndex (2,5,7),true,(120049/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[70, 11, 41, 111, 121, 107, 33],⟨areaIndex (4,8,9),true,(22839/125000)⟩⟩, .regular ⟨.polynomial 21,[125, 4, 114, 117, 121, 109, 34],⟨areaIndex (4,6,7),true,(3187/31250)⟩⟩,
   .regular ⟨.polynomial 24,[23, 142, 10],⟨areaIndex (0,4,9),true,(442893/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 143, 106],⟨areaIndex (0,5,9),true,(79973/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 144, 104],⟨areaIndex (0,8,9),true,(83943/250000)⟩⟩, .regular ⟨.polynomial 27,[20, 7, 124],⟨areaIndex (1,2,4),true,(342571/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[134, 132, 9],⟨areaIndex (1,5,7),true,(347901/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 121, 110],⟨areaIndex (2,5,9),true,(306049/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(306049/1000000)⟩, ⟨areaIndex (1,5,7),true,(347901/1000000)⟩, ⟨areaIndex (1,2,4),true,(342571/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(83943/250000)⟩, ⟨areaIndex (0,5,9),true,(79973/200000)⟩, ⟨areaIndex (0,4,9),true,(442893/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(3187/31250)⟩, ⟨areaIndex (4,8,9),true,(22839/125000)⟩, ⟨areaIndex (2,5,7),true,(120049/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(30033/250000)⟩, ⟨areaIndex (1,4,7),true,(128233/1000000)⟩, ⟨areaIndex (5,6,7),true,(161901/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[117, 15, 110],⟨areaIndex (3,5,9),true,(398133/1000000)⟩⟩, .regular ⟨.polynomial 34,[116, 8, 111],⟨areaIndex (4,5,9),true,(46089/125000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 113, 111],⟨areaIndex (5,6,9),true,(347901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[105, 133, 65, 48, 158, 22, 122],⟨areaIndex (4,7,8),true,(152233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[105, 131, 33, 49, 25, 133, 122],⟨areaIndex (3,7,9),true,(64703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[104, 120, 157, 160, 67, 31, 23],⟨areaIndex (3,7,8),true,(161561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[103, 117, 154, 19, 11, 4],⟨areaIndex (4,7,9),true,(121577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[101, 2, 21, 146, 32, 16, 10],⟨areaIndex (0,7,8),true,(2489/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[39, 120, 4, 123, 136, 16],⟨areaIndex (2,5,8),true,(118513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[49, 118, 2, 15, 11, 154, 152],⟨areaIndex (1,2,7),true,(126121/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[72, 158, 5],⟨areaIndex (0,3,9),true,(8811/20000)⟩⟩, .regular ⟨.polynomial 54,[40, 159, 4],⟨areaIndex (0,4,9),true,(444791/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(444791/1000000)⟩, ⟨areaIndex (0,3,9),true,(8811/20000)⟩, ⟨areaIndex (1,2,7),true,(126121/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(118513/1000000)⟩, ⟨areaIndex (0,7,8),true,(2489/15625)⟩, ⟨areaIndex (4,7,9),true,(121577/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(161561/1000000)⟩, ⟨areaIndex (3,7,9),true,(64703/500000)⟩, ⟨areaIndex (4,7,8),true,(152233/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(347901/1000000)⟩, ⟨areaIndex (4,5,9),true,(46089/125000)⟩, ⟨areaIndex (3,5,9),true,(398133/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 43,[4, 160, 120],⟨areaIndex (0,8,9),true,(21581/62500)⟩⟩, .regular ⟨.polynomial 44,[140, 136, 9],⟨areaIndex (2,4,8),true,(338233/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[131, 8, 126],⟨areaIndex (3,5,7),true,(347561/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 126, 163, 13, 112],⟨areaIndex (4,7,9),true,(121861/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[127, 182, 164, 157, 20, 155, 110],⟨areaIndex (0,5,7),true,(215951/1000000)⟩⟩, .regular ⟨.polynomial 13,[126, 158, 128, 157, 14, 156, 111],⟨areaIndex (5,6,7),true,(16309/100000)⟩⟩,
   .regular ⟨.polynomial 55,[129, 181, 166, 154, 22, 152, 101],⟨areaIndex (1,6,9),true,(62651/500000)⟩⟩, .regular ⟨.polynomial 49,[151, 20, 140, 9, 147, 158, 60],⟨areaIndex (1,4,7),true,(129839/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[178, 11, 139, 62, 175, 151, 106],⟨areaIndex (0,3,8),true,(120171/1000000)⟩⟩, .regular ⟨.polynomial 51,[100, 143, 131, 11, 156, 144, 109],⟨areaIndex (2,5,7),true,(24127/200000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 8, 22, 141, 151, 137, 63],⟨areaIndex (4,8,9),true,(94693/500000)⟩⟩, .regular ⟨.polynomial 21,[155, 5, 144, 147, 151, 139, 64],⟨areaIndex (4,6,7),true,(102141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(102141/1000000)⟩, ⟨areaIndex (4,8,9),true,(94693/500000)⟩, ⟨areaIndex (2,5,7),true,(24127/200000)⟩,
   ⟨areaIndex (0,3,8),true,(120171/1000000)⟩, ⟨areaIndex (1,4,7),true,(129839/1000000)⟩, ⟨areaIndex (1,6,9),true,(62651/500000)⟩,
   ⟨areaIndex (5,6,7),true,(16309/100000)⟩, ⟨areaIndex (0,5,7),true,(215951/1000000)⟩, ⟨areaIndex (4,7,9),true,(121861/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(347561/1000000)⟩, ⟨areaIndex (2,4,8),true,(338233/1000000)⟩, ⟨areaIndex (0,8,9),true,(21581/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[187, 173, 5],⟨areaIndex (0,1,9),true,(155651/500000)⟩⟩, .regular ⟨.polynomial 24,[54, 173, 9],⟨areaIndex (0,4,9),true,(17803/40000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 174, 137],⟨areaIndex (0,5,9),true,(401951/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 7, 154],⟨areaIndex (1,2,4),true,(2181/6250)⟩⟩,
   .regular ⟨.polynomial 34,[143, 5, 138],⟨areaIndex (4,5,9),true,(187693/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 140, 138],⟨areaIndex (5,6,9),true,(34909/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[132, 160, 92, 75, 185, 16, 149],⟨areaIndex (4,7,8),true,(19307/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[132, 158, 60, 76, 20, 160, 149],⟨areaIndex (3,7,9),true,(129699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 147, 184, 187, 94, 58, 17],⟨areaIndex (3,7,8),true,(163299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[130, 144, 181, 16, 8, 168],⟨areaIndex (1,7,9),true,(2353/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[131, 145, 182, 17, 8, 5],⟨areaIndex (4,7,9),true,(15363/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[129, 3, 1, 174, 60, 14, 22],⟨areaIndex (0,7,8),true,(80339/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(80339/500000)⟩, ⟨areaIndex (4,7,9),true,(15363/125000)⟩, ⟨areaIndex (1,7,9),true,(2353/15625)⟩,
   ⟨areaIndex (3,7,8),true,(163299/1000000)⟩, ⟨areaIndex (3,7,9),true,(129699/1000000)⟩, ⟨areaIndex (4,7,8),true,(19307/125000)⟩,
   ⟨areaIndex (5,6,9),true,(34909/100000)⟩, ⟨areaIndex (4,5,9),true,(187693/500000)⟩, ⟨areaIndex (1,2,4),true,(2181/6250)⟩,
   ⟨areaIndex (0,5,9),true,(401951/1000000)⟩, ⟨areaIndex (0,4,9),true,(17803/40000)⟩, ⟨areaIndex (0,1,9),true,(155651/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[67, 148, 5, 151, 164, 14],⟨areaIndex (2,5,8),true,(59299/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[77, 146, 2, 13, 9, 182, 180],⟨areaIndex (1,2,7),true,(126969/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[100, 186, 6],⟨areaIndex (0,3,9),true,(440843/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 187, 147],⟨areaIndex (0,8,9),true,(173339/500000)⟩⟩,
   .regular ⟨.polynomial 44,[167, 163, 9],⟨areaIndex (2,4,8),true,(42557/125000)⟩⟩, .regular ⟨.polynomial 45,[158, 8, 153],⟨areaIndex (3,5,7),true,(349299/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[153, 208, 190, 183, 15, 181, 136],⟨areaIndex (0,5,7),true,(54061/250000)⟩⟩, .regular ⟨.polynomial 13,[152, 184, 154, 183, 13, 182, 137],⟨areaIndex (5,6,7),true,(20407/125000)⟩⟩,
   .regular ⟨.polynomial 55,[155, 207, 192, 180, 17, 178, 127],⟨areaIndex (1,6,9),true,(31437/250000)⟩⟩, .regular ⟨.polynomial 50,[203, 8, 164, 87, 200, 176, 131],⟨areaIndex (0,3,8),true,(15023/125000)⟩⟩,
   .regular ⟨.polynomial 51,[125, 168, 156, 8, 181, 169, 134],⟨areaIndex (2,5,7),true,(60369/500000)⟩⟩, .regular ⟨.polynomial 22,[210, 196, 2],⟨areaIndex (0,1,9),true,(77937/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(77937/250000)⟩, ⟨areaIndex (2,5,7),true,(60369/500000)⟩, ⟨areaIndex (0,3,8),true,(15023/125000)⟩,
   ⟨areaIndex (1,6,9),true,(31437/250000)⟩, ⟨areaIndex (5,6,7),true,(20407/125000)⟩, ⟨areaIndex (0,5,7),true,(54061/250000)⟩,
   ⟨areaIndex (3,5,7),true,(349299/1000000)⟩, ⟨areaIndex (2,4,8),true,(42557/125000)⟩, ⟨areaIndex (0,8,9),true,(173339/500000)⟩,
   ⟨areaIndex (0,3,9),true,(440843/1000000)⟩, ⟨areaIndex (1,2,7),true,(126969/1000000)⟩, ⟨areaIndex (2,5,8),true,(59299/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[5, 196, 159],⟨areaIndex (0,5,9),true,(100561/250000)⟩⟩, .regular ⟨.polynomial 35,[5, 160, 158],⟨areaIndex (5,6,9),true,(43657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[152, 180, 112, 95, 205, 9, 169],⟨areaIndex (4,7,8),true,(155013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[152, 178, 80, 96, 12, 180, 169],⟨areaIndex (3,7,9),true,(12973/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[151, 167, 204, 207, 114, 78, 10],⟨areaIndex (3,7,8),true,(81797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[150, 164, 201, 10, 5, 188],⟨areaIndex (1,7,9),true,(150659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[148, 2, 0, 193, 79, 8, 14],⟨areaIndex (0,7,8),true,(160883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[86, 167, 4, 170, 183, 8],⟨areaIndex (2,5,8),true,(118613/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[118, 204, 4],⟨areaIndex (0,3,9),true,(220437/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 205, 165],⟨areaIndex (0,8,9),true,(346883/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[185, 181, 7],⟨areaIndex (2,4,8),true,(341013/1000000)⟩⟩, .regular ⟨.polynomial 45,[176, 6, 171],⟨areaIndex (3,5,7),true,(174797/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(174797/500000)⟩, ⟨areaIndex (2,4,8),true,(341013/1000000)⟩, ⟨areaIndex (0,8,9),true,(346883/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(220437/500000)⟩, ⟨areaIndex (2,5,8),true,(118613/1000000)⟩, ⟨areaIndex (0,7,8),true,(160883/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(150659/1000000)⟩, ⟨areaIndex (3,7,8),true,(81797/500000)⟩, ⟨areaIndex (3,7,9),true,(12973/100000)⟩,
   ⟨areaIndex (4,7,8),true,(155013/1000000)⟩, ⟨areaIndex (5,6,9),true,(43657/125000)⟩, ⟨areaIndex (0,5,9),true,(100561/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[171, 226, 208, 201, 11, 199, 154],⟨areaIndex (0,5,7),true,(43257/200000)⟩⟩, .regular ⟨.polynomial 13,[170, 202, 172, 201, 11, 200, 155],⟨areaIndex (5,6,7),true,(2041/12500)⟩⟩,
   .regular ⟨.polynomial 55,[173, 225, 210, 198, 13, 196, 145],⟨areaIndex (1,6,9),true,(12581/100000)⟩⟩, .regular ⟨.polynomial 50,[221, 7, 182, 105, 218, 194, 149],⟨areaIndex (0,3,8),true,(60093/500000)⟩⟩,
   .regular ⟨.polynomial 21,[196, 2, 185, 188, 192, 180, 105],⟨areaIndex (4,6,7),true,(51083/500000)⟩⟩, .regular ⟨.polynomial 22,[228, 214, 2],⟨areaIndex (0,1,9),true,(31181/100000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 218, 183],⟨areaIndex (0,3,5),true,(153093/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 215, 178],⟨areaIndex (0,5,9),true,(80457/200000)⟩⟩,
   .regular ⟨.polynomial 57,[195, 192, 3],⟨areaIndex (2,4,6),true,(144083/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 180, 178],⟨areaIndex (5,6,9),true,(2183/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[172, 200, 132, 115, 225, 11, 189],⟨areaIndex (4,7,8),true,(9697/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[172, 198, 100, 116, 14, 200, 189],⟨areaIndex (3,7,9),true,(129733/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(129733/1000000)⟩, ⟨areaIndex (4,7,8),true,(9697/62500)⟩, ⟨areaIndex (5,6,9),true,(2183/6250)⟩,
   ⟨areaIndex (2,4,6),true,(144083/500000)⟩, ⟨areaIndex (0,5,9),true,(80457/200000)⟩, ⟨areaIndex (0,3,5),true,(153093/500000)⟩,
   ⟨areaIndex (0,1,9),true,(31181/100000)⟩, ⟨areaIndex (4,6,7),true,(51083/500000)⟩, ⟨areaIndex (0,3,8),true,(60093/500000)⟩,
   ⟨areaIndex (1,6,9),true,(12581/100000)⟩, ⟨areaIndex (5,6,7),true,(2041/12500)⟩, ⟨areaIndex (0,5,7),true,(43257/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[171, 187, 224, 227, 134, 98, 12],⟨areaIndex (3,7,8),true,(40911/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[170, 184, 221, 12, 7, 208],⟨areaIndex (1,7,9),true,(150669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[168, 2, 0, 213, 99, 10, 16],⟨areaIndex (0,7,8),true,(160913/1000000)⟩⟩, .regular ⟨.polynomial 42,[137, 223, 3],⟨areaIndex (0,3,9),true,(440877/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 224, 184],⟨areaIndex (0,8,9),true,(346913/1000000)⟩⟩, .regular ⟨.polynomial 44,[204, 200, 6],⟨areaIndex (2,4,8),true,(10661/31250)⟩⟩,
   .regular ⟨.polynomial 45,[195, 5, 190],⟨areaIndex (3,5,7),true,(87411/250000)⟩⟩, .regular ⟨.polynomial 58,[195, 7, 188],⟨areaIndex (3,6,9),true,(315733/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[191, 246, 228, 221, 12, 219, 174],⟨areaIndex (0,5,7),true,(216291/1000000)⟩⟩, .regular ⟨.polynomial 13,[190, 222, 192, 221, 11, 220, 175],⟨areaIndex (5,6,7),true,(163283/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[193, 245, 230, 218, 14, 216, 165],⟨areaIndex (1,6,9),true,(125819/1000000)⟩⟩, .regular ⟨.polynomial 22,[246, 232, 0],⟨areaIndex (0,1,9),true,(311819/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(311819/1000000)⟩, ⟨areaIndex (1,6,9),true,(125819/1000000)⟩, ⟨areaIndex (5,6,7),true,(163283/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(216291/1000000)⟩, ⟨areaIndex (3,6,9),true,(315733/1000000)⟩, ⟨areaIndex (3,5,7),true,(87411/250000)⟩,
   ⟨areaIndex (2,4,8),true,(10661/31250)⟩, ⟨areaIndex (0,8,9),true,(346913/1000000)⟩, ⟨areaIndex (0,3,9),true,(440877/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(160913/1000000)⟩, ⟨areaIndex (1,7,9),true,(150669/1000000)⟩, ⟨areaIndex (3,7,8),true,(40911/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[3, 232, 195],⟨areaIndex (0,5,9),true,(402291/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 196, 194],⟨areaIndex (5,6,9),true,(349283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[188, 216, 148, 131, 241, 8, 205],⟨areaIndex (4,7,8),true,(155187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[186, 202, 239, 242, 149, 113, 8],⟨areaIndex (3,7,8),true,(163653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[185, 199, 236, 7, 4, 223],⟨areaIndex (1,7,9),true,(15067/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[183, 17, 0, 228, 114, 25, 12],⟨areaIndex (0,7,8),true,(160917/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 238, 198],⟨areaIndex (0,8,9),true,(346917/1000000)⟩⟩, .regular ⟨.polynomial 44,[218, 214, 4],⟨areaIndex (2,4,8),true,(341187/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[209, 4, 204],⟨areaIndex (3,5,7),true,(349653/1000000)⟩⟩, .regular ⟨.polynomial 10,[204, 259, 241, 234, 8, 232, 187],⟨areaIndex (0,5,7),true,(54073/250000)⟩⟩,
   .regular ⟨.polynomial 13,[203, 235, 205, 234, 8, 233, 188],⟨areaIndex (5,6,7),true,(40821/250000)⟩⟩, .regular ⟨.polynomial 25,[1, 243, 206],⟨areaIndex (0,5,9),true,(100573/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(100573/250000)⟩, ⟨areaIndex (5,6,7),true,(40821/250000)⟩, ⟨areaIndex (0,5,7),true,(54073/250000)⟩,
   ⟨areaIndex (3,5,7),true,(349653/1000000)⟩, ⟨areaIndex (2,4,8),true,(341187/1000000)⟩, ⟨areaIndex (0,8,9),true,(346917/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(160917/1000000)⟩, ⟨areaIndex (1,7,9),true,(15067/100000)⟩, ⟨areaIndex (3,7,8),true,(163653/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(155187/1000000)⟩, ⟨areaIndex (5,6,9),true,(349283/1000000)⟩, ⟨areaIndex (0,5,9),true,(402291/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[1, 207, 205],⟨areaIndex (5,6,9),true,(87321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,5, false⟩,[133, 231, 247, 260, 30, 238, 4],⟨areaIndex (3,5,6),true,(200593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[200, 228, 160, 143, 253, 6, 217],⟨areaIndex (4,7,8),true,(38799/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[193, 27, 10, 238, 124, 35, 8],⟨areaIndex (0,7,8),true,(80459/500000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 248, 208],⟨areaIndex (0,8,9),true,(173459/500000)⟩⟩, .regular ⟨.polynomial 46,[216, 2, 213],⟨areaIndex (4,5,7),true,(85299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[138, 236, 252, 265, 258, 239, 0],⟨areaIndex (4,5,6),true,(68849/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(68849/200000)⟩, ⟨areaIndex (4,5,7),true,(85299/250000)⟩, ⟨areaIndex (0,8,9),true,(173459/500000)⟩,
   ⟨areaIndex (0,7,8),true,(80459/500000)⟩, ⟨areaIndex (4,7,8),true,(38799/250000)⟩, ⟨areaIndex (3,5,6),true,(200593/500000)⟩,
   ⟨areaIndex (5,6,9),true,(87321/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(440877/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(100573/250000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(173459/500000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(20599/125000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,6),true,(144083/500000)⟩, ⟨areaIndex (3,5,6),true,(200593/500000)⟩, ⟨areaIndex (3,5,7),false,(130517/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(315733/1000000)⟩, ⟨areaIndex (4,5,6),true,(68849/200000)⟩,
   ⟨areaIndex (5,6,9),true,(87321/250000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlStage0
