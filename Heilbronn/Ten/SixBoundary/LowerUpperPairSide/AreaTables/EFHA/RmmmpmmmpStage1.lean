module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31051/250000),(279417/1000000)), ((117393/1000000),(167249/500000)), ((456299/1000000),(861941/1000000)), ((210739/500000),(791987/1000000)), ((117393/1000000),(97591/200000)), ((282459/500000),(181019/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((113503/250000),(907/1000)), ((263367/500000),(859643/1000000)), ((210393/1000000),(19869/31250)), ((71197/200000),(665459/1000000)), ((71/100),(1)), ((124621/1000000),(272113/500000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(17504183/25000000)⟩, ⟨areaIndex (3,4,9),false,(324672836581/500000000000)⟩, ⟨areaIndex (3,4,5),false,(1262685663/2500000000)⟩,
   ⟨areaIndex (2,7,9),false,(93726680721/200000000000)⟩, ⟨areaIndex (2,3,9),false,(181423780783/500000000000)⟩, ⟨areaIndex (2,3,5),false,(213370983177/250000000000)⟩,
   ⟨areaIndex (2,3,4),false,(406055073111/500000000000)⟩, ⟨areaIndex (1,5,9),false,(862731505483/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(882607/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(94678232683/200000000000)⟩, ⟨areaIndex (1,3,9),false,(294510951581/500000000000)⟩, ⟨areaIndex (1,3,5),false,(222954228139/250000000000)⟩,
   ⟨areaIndex (1,3,4),false,(882607/1000000)⟩, ⟨areaIndex (1,2,9),false,(50650297481/125000000000)⟩, ⟨areaIndex (1,2,5),false,(33694333603/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(186137/250000)⟩, ⟨areaIndex (1,2,3),false,(147418084219/250000000000)⟩, ⟨areaIndex (0,5,9),false,(780891/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(875747047119/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(76207933581/200000000000)⟩, ⟨areaIndex (0,3,9),false,(333683/500000)⟩,
   ⟨areaIndex (0,3,5),false,(780891/1000000)⟩, ⟨areaIndex (0,3,4),false,(420449056659/500000000000)⟩, ⟨areaIndex (0,2,9),false,(507666734269/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(673081969431/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(101936305357/125000000000)⟩, ⟨areaIndex (0,2,3),false,(72122209837/100000000000)⟩,
   ⟨areaIndex (0,1,2),false,(52009842129/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(5516014787/12500000000)⟩, ⟨areaIndex (2,3,4),true,(73921467827/250000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(117393/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(3230860043/6250000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(76479810881/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(285501/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(129924914463/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(117393/1000000)⟩, ⟨areaIndex (0,1,3),true,(79550943341/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (17504183/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (324672836581/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (1262685663/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (93726680721/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (181423780783/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (213370983177/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (406055073111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (862731505483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (882607/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (94678232683/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (294510951581/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (222954228139/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (882607/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (50650297481/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (33694333603/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (186137/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (147418084219/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (780891/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (875747047119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (76207933581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (333683/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (780891/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (420449056659/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (507666734269/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (673081969431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (101936305357/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (72122209837/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (52009842129/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (5516014787/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (73921467827/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (117393/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (3230860043/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (76479810881/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (285501/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (129924914463/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (117393/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (79550943341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 3 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 3 4 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 9 0 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 8 0 3 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 1 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 0 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((875379/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,5,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 4 0 3 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 8 0 3 4 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 3 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((875379/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,4,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,3,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,3,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,3,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,3,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (3,4,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (3,4,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,2,3,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,3,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,3,4) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,4,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation69 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 5 0 3 4 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 8 1 3 4 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 8 2 3 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 5 7 0 3 4 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 7 8 0 2 3 4

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,3,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,5,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,4,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (1,5,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,5,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def terms82 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms83 : SignedPoly := [((-1),[(0,1,5),(0,5,8)]), ((-1023/1000),[(0,1,5)]), ((1023/1000),[(0,1,8)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms84 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms85 : SignedPoly := [((1),[(2,5,9),(2,5,7)]), ((1023/1000),[(2,5,9)]), ((-1023/1000),[(2,7,9)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 7) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   clause82_holds S hbox hs,
   clause83_holds S hs,
   clause84_holds S hs,
   clause85_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 62, 38],⟨areaIndex (0,3,7),false,(468899/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 65, 39],⟨areaIndex (0,4,7),false,(654899/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 40, 37],⟨areaIndex (4,5,7),false,(12763/40000)⟩⟩, .regular ⟨.polynomial 2,[69, 59, 67, 64, 1],⟨areaIndex (0,3,8),true,(111759/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 54, 57, 56, 12],⟨areaIndex (1,2,3),true,(25631/250000)⟩⟩, .regular ⟨.polynomial 4,[72, 41, 71, 49, 11],⟨areaIndex (0,3,9),true,(33749/200000)⟩⟩,
   .regular ⟨.polynomial 5,[72, 41, 71, 44, 8],⟨areaIndex (0,3,7),true,(45089/250000)⟩⟩, .regular ⟨.polynomial 6,[3, 43, 1, 44, 29],⟨areaIndex (3,8,9),true,(93067/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 44, 60, 52, 14],⟨areaIndex (1,3,9),true,(14337/125000)⟩⟩, .regular ⟨.polynomial 8,[61, 44, 60, 47, 11],⟨areaIndex (1,3,7),true,(222971/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 46, 1, 49, 22],⟨areaIndex (3,5,9),true,(39933/200000)⟩⟩, .regular ⟨.polynomial 10,[57, 46, 56, 49, 13],⟨areaIndex (2,3,7),true,(67849/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(67849/500000)⟩, ⟨areaIndex (3,5,9),true,(39933/200000)⟩, ⟨areaIndex (1,3,7),true,(222971/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(14337/125000)⟩, ⟨areaIndex (3,8,9),true,(93067/1000000)⟩, ⟨areaIndex (0,3,7),true,(45089/250000)⟩,
   ⟨areaIndex (0,3,9),true,(33749/200000)⟩, ⟨areaIndex (1,2,3),true,(25631/250000)⟩, ⟨areaIndex (0,3,8),true,(111759/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(12763/40000)⟩, ⟨areaIndex (0,4,7),false,(654899/1000000)⟩, ⟨areaIndex (0,3,7),false,(468899/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[82, 49, 78, 60, 24],⟨areaIndex (0,4,8),true,(22047/200000)⟩⟩, .regular ⟨.polynomial 12,[75, 48, 72, 51, 12],⟨areaIndex (4,5,7),true,(6917/62500)⟩⟩,
   .regular ⟨.polynomial 13,[53, 70, 49, 1, 52, 72, 11],⟨areaIndex (0,3,8),true,(28111/200000)⟩⟩, .regular ⟨.polynomial 14,[1, 9, 50, 75, 53, 72, 17],⟨areaIndex (0,7,9),true,(158759/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 70, 56, 68, 60, 65, 21],⟨areaIndex (1,4,9),true,(152463/500000)⟩⟩, .regular ⟨.polynomial 16,[54, 85, 4, 8, 2, 0, 39],⟨areaIndex (1,8,9),true,(96859/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[63, 48, 58, 56, 62, 4, 18],⟨areaIndex (2,4,7),true,(110371/1000000)⟩⟩, .regular ⟨.polynomial 18,[85, 47, 55, 77, 13, 51, 37],⟨areaIndex (3,5,8),true,(121247/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[91, 51, 72, 76, 90, 54, 42],⟨areaIndex (1,7,8),true,(26833/250000)⟩⟩, .regular ⟨.polynomial 20,[87, 49, 60, 76, 84, 13, 42],⟨areaIndex (4,8,9),true,(63481/500000)⟩⟩,
   .regular ⟨.polynomial 21,[44, 15, 60],⟨areaIndex (0,4,7),false,(567543/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 79, 54],⟨areaIndex (0,4,7),true,(59247/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(59247/200000)⟩, ⟨areaIndex (0,4,7),false,(567543/1000000)⟩, ⟨areaIndex (4,8,9),true,(63481/500000)⟩,
   ⟨areaIndex (1,7,8),true,(26833/250000)⟩, ⟨areaIndex (3,5,8),true,(121247/1000000)⟩, ⟨areaIndex (2,4,7),true,(110371/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(96859/1000000)⟩, ⟨areaIndex (1,4,9),true,(152463/500000)⟩, ⟨areaIndex (0,7,9),true,(158759/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(28111/200000)⟩, ⟨areaIndex (4,5,7),true,(6917/62500)⟩, ⟨areaIndex (0,4,8),true,(22047/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[36, 14, 62],⟨areaIndex (1,4,7),false,(141659/250000)⟩⟩, .regular ⟨.polynomial 24,[73, 7, 3],⟨areaIndex (1,4,9),true,(316821/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 7, 64],⟨areaIndex (2,3,4),true,(339069/1000000)⟩⟩, .regular ⟨.polynomial 26,[65, 62, 13],⟨areaIndex (3,4,5),true,(9271/31250)⟩⟩,
   .regular ⟨.polynomial 27,[94],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (3,5,9),false,(578707/1000000)⟩⟩,
   .support 29 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [24, 1] ⟨areaIndex (1,3,9),true,(118269/1000000)⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,5),false,(21979/31250)⟩⟩,
   .regular ⟨.polynomial 31,[75],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[55, 71, 9, 26, 54, 52],⟨areaIndex (0,5,7),false,(9512/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[56, 72, 10, 27, 106, 29, 88],⟨areaIndex (1,2,7),true,(17031/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[57, 73, 11, 28, 103, 4, 9],⟨areaIndex (1,7,9),true,(149907/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(149907/1000000)⟩, ⟨areaIndex (1,2,7),true,(17031/125000)⟩, ⟨areaIndex (0,5,7),false,(9512/15625)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(21979/31250)⟩, ⟨areaIndex (1,3,9),true,(118269/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(578707/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(9271/31250)⟩,
   ⟨areaIndex (2,3,4),true,(339069/1000000)⟩, ⟨areaIndex (1,4,9),true,(316821/1000000)⟩, ⟨areaIndex (1,4,7),false,(141659/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[58, 74, 12, 29, 99, 8],⟨areaIndex (4,5,7),true,(57399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[14, 68, 93, 24, 103, 30],⟨areaIndex (0,3,8),true,(9297/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[15, 69, 94, 25, 98, 22],⟨areaIndex (0,8,9),true,(93497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[16, 70, 95, 26, 111, 93, 4],⟨areaIndex (1,2,8),true,(65939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[17, 71, 96, 27, 111, 92, 30],⟨areaIndex (1,3,8),true,(259157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[18, 72, 97, 28, 109, 15, 5],⟨areaIndex (1,8,9),true,(140729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[19, 73, 98, 29, 36, 78, 75],⟨areaIndex (3,8,9),true,(13589/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[9, 72, 99, 101, 110, 88, 31],⟨areaIndex (2,3,8),true,(201347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[61, 72, 5, 102, 110, 16, 80],⟨areaIndex (3,4,8),true,(16527/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[62, 73, 6, 103, 21, 8, 75],⟨areaIndex (4,7,8),true,(59907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[58, 1, 94, 5, 117, 68],⟨areaIndex (0,3,8),false,(377789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[58, 27, 94, 6, 100, 91, 87],⟨areaIndex (2,8,9),true,(2941/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2941/20000)⟩, ⟨areaIndex (0,3,8),false,(377789/1000000)⟩, ⟨areaIndex (4,7,8),true,(59907/500000)⟩,
   ⟨areaIndex (3,4,8),true,(16527/50000)⟩, ⟨areaIndex (2,3,8),true,(201347/1000000)⟩, ⟨areaIndex (3,8,9),true,(13589/100000)⟩,
   ⟨areaIndex (1,8,9),true,(140729/1000000)⟩, ⟨areaIndex (1,3,8),true,(259157/1000000)⟩, ⟨areaIndex (1,2,8),true,(65939/500000)⟩,
   ⟨areaIndex (0,8,9),true,(93497/1000000)⟩, ⟨areaIndex (0,3,8),true,(9297/62500)⟩, ⟨areaIndex (4,5,7),true,(57399/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[23, 2, 27, 96, 117, 111, 107],⟨areaIndex (0,5,8),true,(123527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[56, 77, 7, 96, 39, 84, 82],⟨areaIndex (3,7,8),true,(10701/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 30, 91, 6, 122, 121, 119],⟨areaIndex (0,1,8),true,(5087/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[53, 14, 86, 89, 73, 114],⟨areaIndex (0,4,7),false,(514103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[54, 15, 87, 90, 73, 71],⟨areaIndex (0,5,7),false,(14087/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[55, 16, 88, 91, 65, 102],⟨areaIndex (1,4,7),false,(535961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[56, 17, 89, 92, 65, 63],⟨areaIndex (1,5,7),false,(650561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[57, 18, 90, 93, 28, 100],⟨areaIndex (2,3,7),true,(71843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[57, 86, 89, 94, 36, 88, 84],⟨areaIndex (5,7,8),true,(19409/200000)⟩⟩, .regular ⟨.polynomial 32,[113, 7],⟨areaIndex (0,3,4),true,(35343/50000)⟩⟩,
   .regular ⟨.polynomial 33,[37, 8],⟨areaIndex (1,3,4),true,(90149/125000)⟩⟩, .regular ⟨.polynomial 34,[21, 10, 39],⟨areaIndex (0,3,5),true,(196763/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(196763/500000)⟩, ⟨areaIndex (1,3,4),true,(90149/125000)⟩, ⟨areaIndex (0,3,4),true,(35343/50000)⟩,
   ⟨areaIndex (5,7,8),true,(19409/200000)⟩, ⟨areaIndex (2,3,7),true,(71843/500000)⟩, ⟨areaIndex (1,5,7),false,(650561/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(535961/1000000)⟩, ⟨areaIndex (0,5,7),false,(14087/25000)⟩, ⟨areaIndex (0,4,7),false,(514103/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(5087/50000)⟩, ⟨areaIndex (3,7,8),true,(10701/100000)⟩, ⟨areaIndex (0,5,8),true,(123527/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[11, 116, 3],⟨areaIndex (0,5,7),true,(78393/250000)⟩⟩, .regular ⟨.polynomial 36,[21, 109, 103],⟨areaIndex (1,2,4),true,(158939/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 43, 100],⟨areaIndex (2,3,4),true,(347057/1000000)⟩⟩, .regular ⟨.polynomial 38,[104, 15, 91],⟨areaIndex (2,5,9),true,(6661/20000)⟩⟩,
   .regular ⟨.polynomial 1,[102, 99, 27],⟨areaIndex (3,4,5),true,(150399/500000)⟩⟩, .regular ⟨.polynomial 39,[137, 5, 134, 132, 36],⟨areaIndex (0,2,5),true,(7943/40000)⟩⟩,
   .regular ⟨.polynomial 40,[138, 117, 135, 61, 37],⟨areaIndex (1,2,5),true,(188267/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 36, 120, 8, 75],⟨areaIndex (1,2,3),true,(118587/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[135, 104, 10, 112, 35],⟨areaIndex (0,3,9),true,(11983/62500)⟩⟩, .regular ⟨.polynomial 5,[11, 104, 9, 107, 71],⟨areaIndex (0,3,7),true,(40523/200000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 106, 11, 114, 37],⟨areaIndex (1,3,9),true,(138913/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 106, 122, 109, 73],⟨areaIndex (1,3,7),true,(113989/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(113989/500000)⟩, ⟨areaIndex (1,3,9),true,(138913/1000000)⟩, ⟨areaIndex (0,3,7),true,(40523/200000)⟩,
   ⟨areaIndex (0,3,9),true,(11983/62500)⟩, ⟨areaIndex (1,2,3),true,(118587/1000000)⟩, ⟨areaIndex (1,2,5),true,(188267/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(7943/40000)⟩, ⟨areaIndex (3,4,5),true,(150399/500000)⟩, ⟨areaIndex (2,5,9),true,(6661/20000)⟩,
   ⟨areaIndex (2,3,4),true,(347057/1000000)⟩, ⟨areaIndex (1,2,4),true,(158939/500000)⟩, ⟨areaIndex (0,5,7),true,(78393/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[123, 108, 1, 7, 84],⟨areaIndex (3,5,9),true,(210751/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 108, 118, 111, 75],⟨areaIndex (2,3,7),true,(145157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[144, 9, 137, 15, 96],⟨areaIndex (1,4,5),true,(121753/1000000)⟩⟩, .regular ⟨.polynomial 11,[145, 30, 17, 123, 87],⟨areaIndex (0,4,8),true,(23689/200000)⟩⟩,
   .regular ⟨.polynomial 42,[119, 3, 12, 11, 44],⟨areaIndex (4,5,9),true,(5651/25000)⟩⟩, .regular ⟨.polynomial 13,[12, 133, 112, 1, 115, 28, 30],⟨areaIndex (4,5,7),true,(133613/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 126, 28, 148, 134, 19, 24],⟨areaIndex (0,3,8),true,(183737/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 28, 142, 38, 19, 127, 101],⟨areaIndex (1,5,8),true,(108577/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 16, 37, 14, 11, 121, 48],⟨areaIndex (0,8,9),true,(37681/250000)⟩⟩, .regular ⟨.polynomial 46,[22, 17, 117, 14, 10, 124, 49],⟨areaIndex (1,4,9),true,(7364/15625)⟩⟩,
   .regular ⟨.polynomial 17,[127, 112, 18, 120, 126, 4, 52],⟨areaIndex (2,4,7),true,(145909/1000000)⟩⟩, .regular ⟨.polynomial 18,[25, 111, 119, 34, 14, 115, 101],⟨areaIndex (3,5,8),true,(134779/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(134779/1000000)⟩, ⟨areaIndex (2,4,7),true,(145909/1000000)⟩, ⟨areaIndex (1,4,9),true,(7364/15625)⟩,
   ⟨areaIndex (0,8,9),true,(37681/250000)⟩, ⟨areaIndex (1,5,8),true,(108577/1000000)⟩, ⟨areaIndex (0,3,8),true,(183737/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(133613/1000000)⟩, ⟨areaIndex (4,5,9),true,(5651/25000)⟩, ⟨areaIndex (0,4,8),true,(23689/200000)⟩,
   ⟨areaIndex (1,4,5),true,(121753/1000000)⟩, ⟨areaIndex (2,3,7),true,(145157/1000000)⟩, ⟨areaIndex (3,5,9),true,(210751/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[155, 38, 25, 140, 154, 34, 106],⟨areaIndex (1,7,8),true,(117369/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 141, 39],⟨areaIndex (0,4,7),true,(331259/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 3, 124],⟨areaIndex (2,3,4),true,(192033/500000)⟩⟩, .regular ⟨.polynomial 26,[125, 122, 9],⟨areaIndex (3,4,5),true,(319613/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[30],⟨areaIndex (0,1,3),false,(14657/50000)⟩⟩, .regular ⟨.polynomial 47,[12],⟨areaIndex (3,4,9),false,(649339/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (3,5,9),false,(277883/500000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,5),false,(680387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[114, 130, 6, 22, 114],⟨areaIndex (0,3,7),false,(1302/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[115, 131, 7, 23, 165, 25, 31],⟨areaIndex (1,2,7),true,(9829/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[116, 132, 8, 24, 162, 23, 12],⟨areaIndex (1,7,9),true,(202237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[117, 133, 9, 25, 158, 7],⟨areaIndex (4,5,7),true,(2128/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2128/15625)⟩, ⟨areaIndex (1,7,9),true,(202237/1000000)⟩, ⟨areaIndex (1,2,7),true,(9829/62500)⟩,
   ⟨areaIndex (0,3,7),false,(1302/3125)⟩, ⟨areaIndex (2,3,5),false,(680387/1000000)⟩, ⟨areaIndex (3,5,9),false,(277883/500000)⟩,
   ⟨areaIndex (3,4,9),false,(649339/1000000)⟩, ⟨areaIndex (0,1,3),false,(14657/50000)⟩, ⟨areaIndex (3,4,5),true,(319613/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(192033/500000)⟩, ⟨areaIndex (0,4,7),true,(331259/1000000)⟩, ⟨areaIndex (1,7,8),true,(117369/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[44, 50, 152, 20, 168, 34, 2],⟨areaIndex (1,2,8),true,(29697/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[45, 51, 153, 21, 168, 38, 25],⟨areaIndex (1,3,8),true,(276651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[46, 52, 154, 22, 166, 16, 3],⟨areaIndex (1,8,9),true,(933/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[47, 53, 155, 23, 166, 12, 25],⟨areaIndex (2,3,8),true,(3361/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[48, 54, 156, 24, 31, 136, 133],⟨areaIndex (3,8,9),true,(29931/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[118, 129, 20, 52, 43, 13, 137],⟨areaIndex (3,4,8),true,(168897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[119, 130, 21, 53, 16, 6, 132],⟨areaIndex (4,7,8),true,(8107/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[115, 1, 151, 5, 173, 45],⟨areaIndex (0,4,8),true,(11941/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[115, 20, 24, 6, 157, 148, 40],⟨areaIndex (2,8,9),true,(83733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[51, 2, 20, 153, 174, 168, 44],⟨areaIndex (0,5,8),true,(131273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[113, 134, 7, 26, 34, 141, 139],⟨areaIndex (3,7,8),true,(2151/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 23, 148, 7, 179, 178, 176],⟨areaIndex (0,1,8),true,(20407/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(20407/200000)⟩, ⟨areaIndex (3,7,8),true,(2151/20000)⟩, ⟨areaIndex (0,5,8),true,(131273/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(83733/500000)⟩, ⟨areaIndex (0,4,8),true,(11941/100000)⟩, ⟨areaIndex (4,7,8),true,(8107/62500)⟩,
   ⟨areaIndex (3,4,8),true,(168897/500000)⟩, ⟨areaIndex (3,8,9),true,(29931/200000)⟩, ⟨areaIndex (2,3,8),true,(3361/15625)⟩,
   ⟨areaIndex (1,8,9),true,(933/5000)⟩, ⟨areaIndex (1,3,8),true,(276651/1000000)⟩, ⟨areaIndex (1,2,8),true,(29697/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 24, 149, 8, 151, 20],⟨areaIndex (4,5,8),true,(49477/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[111, 13, 144, 147, 121, 34],⟨areaIndex (1,4,7),false,(267579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[112, 14, 145, 148, 23, 155],⟨areaIndex (2,3,7),true,(37993/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[21, 141, 144, 149, 27, 2, 139],⟨areaIndex (5,7,8),true,(24959/250000)⟩⟩,
   .regular ⟨.polynomial 32,[168, 5],⟨areaIndex (0,3,4),true,(3537/5000)⟩⟩, .regular ⟨.polynomial 33,[28, 6],⟨areaIndex (1,3,4),true,(731769/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 8, 30],⟨areaIndex (0,3,5),true,(449789/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 171, 12],⟨areaIndex (0,4,7),true,(171061/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 172, 4],⟨areaIndex (0,5,7),true,(324109/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 165, 159],⟨areaIndex (1,2,4),true,(66897/200000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 38, 34],⟨areaIndex (1,3,5),true,(520007/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 36, 157],⟨areaIndex (2,3,4),true,(390881/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(390881/1000000)⟩, ⟨areaIndex (1,3,5),true,(520007/1000000)⟩, ⟨areaIndex (1,2,4),true,(66897/200000)⟩,
   ⟨areaIndex (0,5,7),true,(324109/1000000)⟩, ⟨areaIndex (0,4,7),true,(171061/500000)⟩, ⟨areaIndex (0,3,5),true,(449789/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(731769/1000000)⟩, ⟨areaIndex (0,3,4),true,(3537/5000)⟩, ⟨areaIndex (5,7,8),true,(24959/250000)⟩,
   ⟨areaIndex (2,3,7),true,(37993/250000)⟩, ⟨areaIndex (1,4,7),false,(267579/500000)⟩, ⟨areaIndex (4,5,8),true,(49477/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[20, 161, 36],⟨areaIndex (2,3,5),true,(442883/1000000)⟩⟩, .regular ⟨.polynomial 51,[163, 162, 12],⟨areaIndex (2,4,5),true,(142477/500000)⟩⟩,
   .regular ⟨.polynomial 38,[163, 17, 150],⟨areaIndex (2,5,9),true,(176733/500000)⟩⟩, .regular ⟨.polynomial 1,[161, 158, 27],⟨areaIndex (3,4,5),true,(20137/62500)⟩⟩,
   .regular ⟨.polynomial 39,[196, 9, 193, 191, 35],⟨areaIndex (0,2,5),true,(14071/62500)⟩⟩, .regular ⟨.polynomial 40,[197, 6, 194, 57, 36],⟨areaIndex (1,2,5),true,(50649/250000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 55, 179, 12, 134],⟨areaIndex (1,2,3),true,(519/4000)⟩⟩, .regular ⟨.polynomial 4,[194, 163, 14, 171, 94],⟨areaIndex (0,3,9),true,(191797/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 163, 13, 166, 130],⟨areaIndex (0,3,7),true,(106537/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 165, 1, 5, 151],⟨areaIndex (3,5,9),true,(111361/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 166, 16, 174, 97],⟨areaIndex (1,3,9),true,(144597/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 166, 12, 169, 133],⟨areaIndex (1,3,7),true,(230491/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(230491/1000000)⟩, ⟨areaIndex (1,3,9),true,(144597/1000000)⟩, ⟨areaIndex (3,5,9),true,(111361/500000)⟩,
   ⟨areaIndex (0,3,7),true,(106537/500000)⟩, ⟨areaIndex (0,3,9),true,(191797/1000000)⟩, ⟨areaIndex (1,2,3),true,(519/4000)⟩,
   ⟨areaIndex (1,2,5),true,(50649/250000)⟩, ⟨areaIndex (0,2,5),true,(14071/62500)⟩, ⟨areaIndex (3,4,5),true,(20137/62500)⟩,
   ⟨areaIndex (2,5,9),true,(176733/500000)⟩, ⟨areaIndex (2,4,5),true,(142477/500000)⟩, ⟨areaIndex (2,3,5),true,(442883/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 10,[12, 167, 11, 170, 134],⟨areaIndex (2,3,7),true,(76761/500000)⟩⟩, .regular ⟨.polynomial 41,[203, 9, 196, 19, 155],⟨areaIndex (1,4,5),true,(12591/100000)⟩⟩,
   .regular ⟨.polynomial 11,[204, 32, 21, 182, 146],⟨areaIndex (0,4,8),true,(119467/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 51, 176, 11, 43],⟨areaIndex (4,5,8),true,(50243/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 6, 13, 12, 44],⟨areaIndex (4,5,9),true,(260659/1000000)⟩⟩, .regular ⟨.polynomial 12,[21, 172, 20, 175, 44],⟨areaIndex (4,5,7),true,(18589/125000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 186, 31, 208, 194, 24, 28],⟨areaIndex (0,3,8),true,(187787/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 31, 202, 41, 24, 187, 161],⟨areaIndex (1,5,8),true,(29859/250000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 43, 17, 42, 184, 0, 48],⟨areaIndex (1,8,9),true,(208653/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 18, 40, 16, 13, 182, 49],⟨areaIndex (0,8,9),true,(43323/250000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 172, 19, 180, 186, 4, 51],⟨areaIndex (2,4,7),true,(158143/1000000)⟩⟩, .regular ⟨.polynomial 18,[30, 171, 179, 37, 15, 7, 161],⟨areaIndex (3,5,8),true,(138951/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(138951/1000000)⟩, ⟨areaIndex (2,4,7),true,(158143/1000000)⟩, ⟨areaIndex (0,8,9),true,(43323/250000)⟩,
   ⟨areaIndex (1,8,9),true,(208653/1000000)⟩, ⟨areaIndex (1,5,8),true,(29859/250000)⟩, ⟨areaIndex (0,3,8),true,(187787/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18589/125000)⟩, ⟨areaIndex (4,5,9),true,(260659/1000000)⟩, ⟨areaIndex (4,5,8),true,(50243/500000)⟩,
   ⟨areaIndex (0,4,8),true,(119467/1000000)⟩, ⟨areaIndex (1,4,5),true,(12591/100000)⟩, ⟨areaIndex (2,3,7),true,(76761/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[215, 41, 30, 200, 214, 37, 166],⟨areaIndex (1,7,8),true,(120487/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 201, 42],⟨areaIndex (0,4,7),true,(342179/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 3, 184],⟨areaIndex (2,3,4),true,(80933/200000)⟩⟩, .regular ⟨.polynomial 55,[47, 188, 3],⟨areaIndex (2,3,5),true,(89411/200000)⟩⟩,
   .regular ⟨.polynomial 56,[190, 189, 12],⟨areaIndex (2,4,5),true,(143243/500000)⟩⟩, .regular ⟨.polynomial 26,[187, 184, 11],⟨areaIndex (3,4,5),true,(41839/125000)⟩⟩,
   .regular ⟨.polynomial 27,[37],⟨areaIndex (0,1,3),false,(1463/5000)⟩⟩, .regular ⟨.polynomial 47,[14],⟨areaIndex (3,4,9),false,(1921/3125)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (3,5,9),false,(540667/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,5),false,(83161/125000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,4),false,(356757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[177, 193, 9, 26, 177],⟨areaIndex (0,3,7),false,(10143/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(10143/25000)⟩, ⟨areaIndex (2,3,4),false,(356757/500000)⟩, ⟨areaIndex (2,3,5),false,(83161/125000)⟩,
   ⟨areaIndex (3,5,9),false,(540667/1000000)⟩, ⟨areaIndex (3,4,9),false,(1921/3125)⟩, ⟨areaIndex (0,1,3),false,(1463/5000)⟩,
   ⟨areaIndex (3,4,5),true,(41839/125000)⟩, ⟨areaIndex (2,4,5),true,(143243/500000)⟩, ⟨areaIndex (2,3,5),true,(89411/200000)⟩,
   ⟨areaIndex (2,3,4),true,(80933/200000)⟩, ⟨areaIndex (0,4,7),true,(342179/1000000)⟩, ⟨areaIndex (1,7,8),true,(120487/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[178, 194, 10, 27, 228, 29, 38],⟨areaIndex (1,2,7),true,(169143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[105, 54, 213, 22, 229, 39, 0],⟨areaIndex (1,2,8),true,(77189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[106, 55, 214, 23, 229, 44, 26],⟨areaIndex (1,3,8),true,(55857/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[107, 56, 215, 24, 226, 12, 26],⟨areaIndex (2,3,8),true,(11289/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[108, 57, 216, 25, 32, 196, 193],⟨areaIndex (3,8,9),true,(75787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[178, 189, 19, 55, 48, 11, 197],⟨areaIndex (3,4,8),true,(342383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[179, 190, 20, 56, 16, 24, 192],⟨areaIndex (4,7,8),true,(135039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[175, 1, 211, 4, 235, 189, 188],⟨areaIndex (0,2,8),false,(226567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[176, 2, 212, 5, 234, 51],⟨areaIndex (0,4,8),true,(120077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[176, 21, 25, 6, 218, 209, 42],⟨areaIndex (2,8,9),true,(21821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[56, 3, 21, 214, 235, 229, 49],⟨areaIndex (0,5,8),true,(66581/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[174, 195, 26, 27, 35, 202, 200],⟨areaIndex (3,7,8),true,(107821/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(107821/1000000)⟩, ⟨areaIndex (0,5,8),true,(66581/500000)⟩, ⟨areaIndex (2,8,9),true,(21821/125000)⟩,
   ⟨areaIndex (0,4,8),true,(120077/1000000)⟩, ⟨areaIndex (0,2,8),false,(226567/500000)⟩, ⟨areaIndex (4,7,8),true,(135039/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(342383/1000000)⟩, ⟨areaIndex (3,8,9),true,(75787/500000)⟩, ⟨areaIndex (2,3,8),true,(11289/50000)⟩,
   ⟨areaIndex (1,3,8),true,(55857/200000)⟩, ⟨areaIndex (1,2,8),true,(77189/500000)⟩, ⟨areaIndex (1,2,7),true,(169143/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 24, 209, 8, 240, 239, 237],⟨areaIndex (0,1,8),true,(639/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 25, 210, 9, 15],⟨areaIndex (2,3,8),false,(433337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 26, 211, 10, 21, 20],⟨areaIndex (4,5,8),true,(1666/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[173, 33, 206, 209, 44, 53, 45],⟨areaIndex (1,2,7),true,(180861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[174, 34, 207, 210, 184, 38],⟨areaIndex (1,4,7),false,(66799/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[175, 35, 208, 211, 26, 25],⟨areaIndex (2,3,7),true,(39207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[22, 204, 207, 212, 30, 3, 202],⟨areaIndex (5,7,8),true,(102013/1000000)⟩⟩, .regular ⟨.polynomial 32,[231, 7],⟨areaIndex (0,3,4),true,(707671/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[31, 8],⟨areaIndex (1,3,4),true,(367579/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 10, 33],⟨areaIndex (0,3,5),true,(4599/10000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 234, 15],⟨areaIndex (0,4,7),true,(87029/250000)⟩⟩, .regular ⟨.polynomial 35,[12, 235, 4],⟨areaIndex (0,5,7),true,(13127/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(13127/40000)⟩, ⟨areaIndex (0,4,7),true,(87029/250000)⟩, ⟨areaIndex (0,3,5),true,(4599/10000)⟩,
   ⟨areaIndex (1,3,4),true,(367579/500000)⟩, ⟨areaIndex (0,3,4),true,(707671/1000000)⟩, ⟨areaIndex (5,7,8),true,(102013/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(39207/250000)⟩, ⟨areaIndex (1,4,7),false,(66799/125000)⟩, ⟨areaIndex (1,2,7),true,(180861/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1666/15625)⟩, ⟨areaIndex (2,3,8),false,(433337/1000000)⟩, ⟨areaIndex (0,1,8),true,(639/6250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[22, 228, 222],⟨areaIndex (1,2,4),true,(170189/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 41, 37],⟨areaIndex (1,3,5),true,(67209/125000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 39, 220],⟨areaIndex (2,3,4),true,(407971/1000000)⟩⟩, .regular ⟨.polynomial 50,[23, 224, 39],⟨areaIndex (2,3,5),true,(457731/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[226, 225, 13],⟨areaIndex (2,4,5),true,(18289/62500)⟩⟩, .regular ⟨.polynomial 38,[226, 19, 213],⟨areaIndex (2,5,9),true,(45071/125000)⟩⟩,
   .regular ⟨.polynomial 39,[258, 8, 255, 253, 35],⟨areaIndex (0,2,5),true,(45753/200000)⟩⟩, .regular ⟨.polynomial 40,[259, 5, 256, 60, 36],⟨areaIndex (1,2,5),true,(212133/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 57, 241, 11, 196],⟨areaIndex (1,2,3),true,(133227/1000000)⟩⟩, .regular ⟨.polynomial 4,[256, 225, 13, 233, 34],⟨areaIndex (0,3,9),true,(38769/200000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 225, 12, 228, 192],⟨areaIndex (0,3,7),true,(107493/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 227, 1, 41, 213],⟨areaIndex (3,5,9),true,(229747/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(229747/1000000)⟩, ⟨areaIndex (0,3,7),true,(107493/500000)⟩, ⟨areaIndex (0,3,9),true,(38769/200000)⟩,
   ⟨areaIndex (1,2,3),true,(133227/1000000)⟩, ⟨areaIndex (1,2,5),true,(212133/1000000)⟩, ⟨areaIndex (0,2,5),true,(45753/200000)⟩,
   ⟨areaIndex (2,5,9),true,(45071/125000)⟩, ⟨areaIndex (2,4,5),true,(18289/62500)⟩, ⟨areaIndex (2,3,5),true,(457731/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(407971/1000000)⟩, ⟨areaIndex (1,3,5),true,(67209/125000)⟩, ⟨areaIndex (1,2,4),true,(170189/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 7,[3, 228, 15, 236, 37],⟨areaIndex (1,3,9),true,(29583/200000)⟩⟩, .regular ⟨.polynomial 8,[16, 228, 11, 231, 195],⟨areaIndex (1,3,7),true,(234367/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 229, 10, 232, 196],⟨areaIndex (2,3,7),true,(79701/500000)⟩⟩, .regular ⟨.polynomial 57,[233, 3, 231, 230, 197],⟨areaIndex (3,7,9),true,(23419/250000)⟩⟩,
   .regular ⟨.polynomial 41,[266, 46, 259, 19, 218],⟨areaIndex (1,4,5),true,(4001/31250)⟩⟩, .regular ⟨.polynomial 11,[267, 35, 21, 245, 209],⟨areaIndex (0,4,8),true,(60053/500000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 54, 239, 48, 44],⟨areaIndex (4,5,8),true,(53953/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 7, 13, 49, 45],⟨areaIndex (4,5,9),true,(141229/500000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 235, 20, 238, 44],⟨areaIndex (4,5,7),true,(7751/50000)⟩⟩, .regular ⟨.polynomial 43,[10, 249, 33, 271, 257, 24, 28],⟨areaIndex (0,3,8),true,(94519/500000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 33, 265, 43, 24, 250, 224],⟨areaIndex (1,5,8),true,(61223/500000)⟩⟩, .regular ⟨.polynomial 54,[11, 45, 17, 44, 247, 0, 49],⟨areaIndex (1,8,9),true,(221793/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(221793/1000000)⟩, ⟨areaIndex (1,5,8),true,(61223/500000)⟩, ⟨areaIndex (0,3,8),true,(94519/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7751/50000)⟩, ⟨areaIndex (4,5,9),true,(141229/500000)⟩, ⟨areaIndex (4,5,8),true,(53953/500000)⟩,
   ⟨areaIndex (0,4,8),true,(60053/500000)⟩, ⟨areaIndex (1,4,5),true,(4001/31250)⟩, ⟨areaIndex (3,7,9),true,(23419/250000)⟩,
   ⟨areaIndex (2,3,7),true,(79701/500000)⟩, ⟨areaIndex (1,3,7),true,(234367/1000000)⟩, ⟨areaIndex (1,3,9),true,(29583/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 45,[2, 18, 43, 17, 14, 245, 50],⟨areaIndex (0,8,9),true,(18167/100000)⟩⟩, .regular ⟨.polynomial 17,[21, 235, 19, 243, 249, 4, 52],⟨areaIndex (2,4,7),true,(8371/50000)⟩⟩,
   .regular ⟨.polynomial 18,[30, 234, 242, 39, 16, 7, 224],⟨areaIndex (3,5,8),true,(141459/1000000)⟩⟩, .regular ⟨.polynomial 19,[278, 44, 30, 263, 277, 39, 229],⟨areaIndex (1,7,8),true,(121907/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 6, 38],⟨areaIndex (0,2,3),false,(697433/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 265, 46],⟨areaIndex (0,4,7),true,(69629/200000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 4, 248],⟨areaIndex (2,3,4),true,(209911/500000)⟩⟩, .regular ⟨.polynomial 55,[51, 252, 4],⟨areaIndex (2,3,5),true,(460239/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[254, 253, 13],⟨areaIndex (2,4,5),true,(146953/500000)⟩⟩, .regular ⟨.polynomial 26,[251, 248, 12],⟨areaIndex (3,4,5),true,(17051/50000)⟩⟩,
   .regular ⟨.polynomial 59,[252, 18, 244],⟨areaIndex (3,4,9),true,(69919/250000)⟩⟩, .regular ⟨.polynomial 27,[39],⟨areaIndex (0,1,3),false,(292329/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(292329/1000000)⟩, ⟨areaIndex (3,4,9),true,(69919/250000)⟩, ⟨areaIndex (3,4,5),true,(17051/50000)⟩,
   ⟨areaIndex (2,4,5),true,(146953/500000)⟩, ⟨areaIndex (2,3,5),true,(460239/1000000)⟩, ⟨areaIndex (2,3,4),true,(209911/500000)⟩,
   ⟨areaIndex (0,4,7),true,(69629/200000)⟩, ⟨areaIndex (0,2,3),false,(697433/1000000)⟩, ⟨areaIndex (1,7,8),true,(121907/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(141459/1000000)⟩, ⟨areaIndex (2,4,7),true,(8371/50000)⟩, ⟨areaIndex (0,8,9),true,(18167/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[16],⟨areaIndex (3,4,9),false,(592921/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (3,5,9),false,(534359/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(32949/50000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(353047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[242, 258, 10, 29, 242],⟨areaIndex (0,3,7),false,(199877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[169, 58, 277, 23, 293, 40, 49],⟨areaIndex (1,2,8),true,(39569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[170, 59, 278, 24, 293, 45, 28],⟨areaIndex (1,3,8),true,(70223/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[171, 60, 279, 25, 290, 12, 28],⟨areaIndex (2,3,8),true,(46579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[172, 61, 280, 26, 34, 9, 28],⟨areaIndex (3,8,9),true,(76817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[242, 253, 20, 58, 49, 11, 10],⟨areaIndex (3,4,8),true,(344919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[243, 254, 21, 59, 16, 25, 256],⟨areaIndex (4,7,8),true,(27563/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[239, 1, 275, 4, 299, 18, 252],⟨areaIndex (0,2,8),false,(448017/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(448017/1000000)⟩, ⟨areaIndex (4,7,8),true,(27563/200000)⟩, ⟨areaIndex (3,4,8),true,(344919/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(76817/500000)⟩, ⟨areaIndex (2,3,8),true,(46579/200000)⟩, ⟨areaIndex (1,3,8),true,(70223/250000)⟩,
   ⟨areaIndex (1,2,8),true,(39569/250000)⟩, ⟨areaIndex (0,3,7),false,(199877/500000)⟩, ⟨areaIndex (2,3,4),false,(353047/500000)⟩,
   ⟨areaIndex (2,3,5),false,(32949/50000)⟩, ⟨areaIndex (3,5,9),false,(534359/1000000)⟩, ⟨areaIndex (3,4,9),false,(592921/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[240, 2, 276, 5, 298, 52],⟨areaIndex (0,4,8),true,(120443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[241, 3, 277, 6, 245, 244],⟨areaIndex (1,2,8),false,(437263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[241, 23, 27, 7, 283, 274, 44],⟨areaIndex (2,8,9),true,(88637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[58, 4, 23, 279, 300, 294, 51],⟨areaIndex (0,5,8),true,(133927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[239, 260, 28, 29, 38, 267, 36],⟨areaIndex (3,7,8),true,(54167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 26, 274, 9, 305, 304, 302],⟨areaIndex (0,1,8),true,(12791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 27, 275, 10, 15],⟨areaIndex (2,3,8),false,(424521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 28, 276, 11, 22, 21],⟨areaIndex (4,5,8),true,(55609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[238, 35, 271, 274, 47, 55, 48],⟨areaIndex (1,2,7),true,(185899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[239, 36, 272, 275, 249, 40],⟨areaIndex (1,4,7),false,(267001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[240, 37, 273, 276, 27, 26],⟨areaIndex (2,3,7),true,(81023/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[241, 38, 274, 277, 19, 26],⟨areaIndex (2,4,7),false,(391949/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(391949/1000000)⟩, ⟨areaIndex (2,3,7),true,(81023/500000)⟩, ⟨areaIndex (1,4,7),false,(267001/500000)⟩,
   ⟨areaIndex (1,2,7),true,(185899/1000000)⟩, ⟨areaIndex (4,5,8),true,(55609/500000)⟩, ⟨areaIndex (2,3,8),false,(424521/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12791/125000)⟩, ⟨areaIndex (3,7,8),true,(54167/500000)⟩, ⟨areaIndex (0,5,8),true,(133927/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(88637/500000)⟩, ⟨areaIndex (1,2,8),false,(437263/1000000)⟩, ⟨areaIndex (0,4,8),true,(120443/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[242, 39, 275, 278, 25, 48],⟨areaIndex (3,7,9),true,(469/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[24, 271, 0, 279, 34, 5, 269],⟨areaIndex (5,7,8),true,(51741/500000)⟩⟩,
   .regular ⟨.polynomial 32,[298, 9],⟨areaIndex (0,3,4),true,(88523/125000)⟩⟩, .regular ⟨.polynomial 33,[35, 10],⟨areaIndex (1,3,4),true,(737091/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[42, 12, 37],⟨areaIndex (0,3,5),true,(58053/125000)⟩⟩, .regular ⟨.polynomial 48,[16, 301, 18],⟨areaIndex (0,4,7),true,(175629/500000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 302, 4],⟨areaIndex (0,5,7),true,(330409/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 295, 289],⟨areaIndex (1,2,4),true,(86069/250000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 45, 41],⟨areaIndex (1,3,5),true,(544797/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 43, 287],⟨areaIndex (2,3,4),true,(211233/500000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 291, 43],⟨areaIndex (2,3,5),true,(233677/500000)⟩⟩, .regular ⟨.polynomial 51,[293, 292, 15],⟨areaIndex (2,4,5),true,(148609/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(148609/500000)⟩, ⟨areaIndex (2,3,5),true,(233677/500000)⟩, ⟨areaIndex (2,3,4),true,(211233/500000)⟩,
   ⟨areaIndex (1,3,5),true,(544797/1000000)⟩, ⟨areaIndex (1,2,4),true,(86069/250000)⟩, ⟨areaIndex (0,5,7),true,(330409/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(175629/500000)⟩, ⟨areaIndex (0,3,5),true,(58053/125000)⟩, ⟨areaIndex (1,3,4),true,(737091/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(88523/125000)⟩, ⟨areaIndex (5,7,8),true,(51741/500000)⟩, ⟨areaIndex (3,7,9),true,(469/5000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[293, 21, 280],⟨areaIndex (2,5,9),true,(181637/500000)⟩⟩, .regular ⟨.polynomial 60,[291, 12, 283],⟨areaIndex (3,4,9),true,(1399/5000)⟩⟩,
   .regular ⟨.polynomial 39,[326, 9, 323, 321, 38],⟨areaIndex (0,2,5),true,(14401/62500)⟩⟩, .regular ⟨.polynomial 40,[327, 6, 324, 66, 39],⟨areaIndex (1,2,5),true,(107851/500000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 63, 309, 12, 264],⟨areaIndex (1,2,3),true,(135363/1000000)⟩⟩, .regular ⟨.polynomial 4,[324, 3, 14, 301, 37],⟨areaIndex (0,3,9),true,(49061/250000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 293, 13, 296, 260],⟨areaIndex (0,3,7),true,(215913/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 5, 1, 45, 281],⟨areaIndex (3,5,9),true,(234117/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 6, 16, 304, 40],⟨areaIndex (1,3,9),true,(75361/500000)⟩⟩, .regular ⟨.polynomial 8,[17, 296, 12, 299, 263],⟨areaIndex (1,3,7),true,(47207/200000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 297, 11, 300, 264],⟨areaIndex (2,3,7),true,(163843/1000000)⟩⟩, .regular ⟨.polynomial 57,[301, 3, 9, 298, 265],⟨areaIndex (3,7,9),true,(23657/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(23657/250000)⟩, ⟨areaIndex (2,3,7),true,(163843/1000000)⟩, ⟨areaIndex (1,3,7),true,(47207/200000)⟩,
   ⟨areaIndex (1,3,9),true,(75361/500000)⟩, ⟨areaIndex (3,5,9),true,(234117/1000000)⟩, ⟨areaIndex (0,3,7),true,(215913/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(49061/250000)⟩, ⟨areaIndex (1,2,3),true,(135363/1000000)⟩, ⟨areaIndex (1,2,5),true,(107851/500000)⟩,
   ⟨areaIndex (0,2,5),true,(14401/62500)⟩, ⟨areaIndex (3,4,9),true,(1399/5000)⟩, ⟨areaIndex (2,5,9),true,(181637/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 41,[334, 50, 327, 20, 286],⟨areaIndex (1,4,5),true,(129127/1000000)⟩⟩, .regular ⟨.polynomial 11,[335, 39, 22, 313, 277],⟨areaIndex (0,4,8),true,(120497/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 59, 307, 52, 47],⟨areaIndex (4,5,8),true,(111929/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 7, 14, 53, 48],⟨areaIndex (4,5,9),true,(146793/500000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 303, 21, 306, 47],⟨areaIndex (4,5,7),true,(31717/200000)⟩⟩, .regular ⟨.polynomial 43,[10, 317, 36, 339, 325, 25, 31],⟨areaIndex (0,3,8),true,(189787/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[56, 36, 333, 47, 25, 318, 292],⟨areaIndex (1,5,8),true,(123927/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 49, 18, 48, 315, 0, 52],⟨areaIndex (1,8,9),true,(114283/500000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 19, 47, 17, 14, 313, 53],⟨areaIndex (0,8,9),true,(186037/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 303, 20, 311, 317, 4, 33],⟨areaIndex (3,5,9),true,(58679/250000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 304, 21, 312, 318, 5, 56],⟨areaIndex (2,4,7),true,(86081/500000)⟩⟩, .regular ⟨.polynomial 18,[32, 303, 21, 43, 17, 8, 293],⟨areaIndex (3,5,8),true,(143077/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(143077/1000000)⟩, ⟨areaIndex (2,4,7),true,(86081/500000)⟩, ⟨areaIndex (3,5,9),true,(58679/250000)⟩,
   ⟨areaIndex (0,8,9),true,(186037/1000000)⟩, ⟨areaIndex (1,8,9),true,(114283/500000)⟩, ⟨areaIndex (1,5,8),true,(123927/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(189787/1000000)⟩, ⟨areaIndex (4,5,7),true,(31717/200000)⟩, ⟨areaIndex (4,5,9),true,(146793/500000)⟩,
   ⟨areaIndex (4,5,8),true,(111929/1000000)⟩, ⟨areaIndex (0,4,8),true,(120497/1000000)⟩, ⟨areaIndex (1,4,5),true,(129127/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[347, 49, 32, 332, 346, 43, 298],⟨areaIndex (1,7,8),true,(61359/500000)⟩⟩, .regular ⟨.polynomial 58,[49, 7, 42],⟨areaIndex (0,2,3),false,(682751/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 334, 51],⟨areaIndex (0,4,7),true,(21957/62500)⟩⟩, .regular ⟨.polynomial 61,[49, 56, 44],⟨areaIndex (1,2,3),false,(145223/250000)⟩⟩,
   .regular ⟨.polynomial 62,[57, 9, 4],⟨areaIndex (1,3,5),true,(68487/125000)⟩⟩, .regular ⟨.polynomial 25,[18, 6, 319],⟨areaIndex (2,3,4),true,(85801/200000)⟩⟩,
   .regular ⟨.polynomial 55,[58, 323, 6],⟨areaIndex (2,3,5),true,(117243/250000)⟩⟩, .regular ⟨.polynomial 56,[325, 324, 16],⟨areaIndex (2,4,5),true,(297929/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[322, 319, 15],⟨areaIndex (3,4,5),true,(68917/200000)⟩⟩, .regular ⟨.polynomial 59,[323, 21, 315],⟨areaIndex (3,4,9),true,(70157/250000)⟩⟩,
   .regular ⟨.polynomial 27,[43],⟨areaIndex (0,1,3),false,(36477/125000)⟩⟩, .regular ⟨.polynomial 47,[19],⟨areaIndex (3,4,9),false,(581793/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(581793/1000000)⟩, ⟨areaIndex (0,1,3),false,(36477/125000)⟩, ⟨areaIndex (3,4,9),true,(70157/250000)⟩,
   ⟨areaIndex (3,4,5),true,(68917/200000)⟩, ⟨areaIndex (2,4,5),true,(297929/1000000)⟩, ⟨areaIndex (2,3,5),true,(117243/250000)⟩,
   ⟨areaIndex (2,3,4),true,(85801/200000)⟩, ⟨areaIndex (1,3,5),true,(68487/125000)⟩, ⟨areaIndex (1,2,3),false,(145223/250000)⟩,
   ⟨areaIndex (0,4,7),true,(21957/62500)⟩, ⟨areaIndex (0,2,3),false,(682751/1000000)⟩, ⟨areaIndex (1,7,8),true,(61359/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (3,5,9),false,(265397/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(131083/200000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(702071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[313, 329, 12, 32, 313],⟨areaIndex (0,3,7),false,(396587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[240, 65, 348, 26, 364, 44, 55],⟨areaIndex (1,2,8),true,(160229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[241, 66, 349, 27, 364, 49, 31],⟨areaIndex (1,3,8),true,(28169/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[242, 67, 350, 28, 361, 12, 31],⟨areaIndex (2,3,8),true,(118773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[243, 68, 351, 29, 37, 9, 31],⟨areaIndex (3,8,9),true,(31103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[313, 324, 23, 64, 53, 11, 10],⟨areaIndex (3,4,8),true,(10837/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[314, 325, 24, 65, 18, 28, 327],⟨areaIndex (4,7,8),true,(34847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[310, 1, 346, 4, 370, 20, 323],⟨areaIndex (0,2,8),false,(8891/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[311, 2, 347, 5, 369, 56],⟨areaIndex (0,4,8),true,(24149/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(24149/200000)⟩, ⟨areaIndex (0,2,8),false,(8891/20000)⟩, ⟨areaIndex (4,7,8),true,(34847/250000)⟩,
   ⟨areaIndex (3,4,8),true,(10837/31250)⟩, ⟨areaIndex (3,8,9),true,(31103/200000)⟩, ⟨areaIndex (2,3,8),true,(118773/500000)⟩,
   ⟨areaIndex (1,3,8),true,(28169/100000)⟩, ⟨areaIndex (1,2,8),true,(160229/1000000)⟩, ⟨areaIndex (0,3,7),false,(396587/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(702071/1000000)⟩, ⟨areaIndex (2,3,5),false,(131083/200000)⟩, ⟨areaIndex (3,5,9),false,(265397/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[312, 3, 348, 6, 20, 315],⟨areaIndex (1,2,8),false,(86953/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[312, 25, 30, 7, 354, 345, 48],⟨areaIndex (2,8,9),true,(2787/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[64, 4, 25, 350, 371, 365, 55],⟨areaIndex (0,5,8),true,(67173/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[310, 331, 31, 32, 41, 338, 39],⟨areaIndex (3,7,8),true,(27163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 28, 345, 9, 48, 23],⟨areaIndex (1,5,8),true,(124831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 29, 346, 10, 15],⟨areaIndex (2,3,8),false,(209669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 30, 347, 11, 22, 21],⟨areaIndex (4,5,8),true,(28483/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[309, 38, 342, 345, 50, 59, 51],⟨areaIndex (1,2,7),true,(188623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[310, 39, 343, 346, 320, 43],⟨areaIndex (1,4,7),false,(2669/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[311, 40, 344, 347, 27, 26],⟨areaIndex (2,3,7),true,(33069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[312, 41, 345, 348, 19, 26],⟨areaIndex (2,4,7),false,(388667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[313, 42, 346, 349, 25, 37],⟨areaIndex (3,7,9),true,(9489/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(9489/100000)⟩, ⟨areaIndex (2,4,7),false,(388667/1000000)⟩, ⟨areaIndex (2,3,7),true,(33069/200000)⟩,
   ⟨areaIndex (1,4,7),false,(2669/5000)⟩, ⟨areaIndex (1,2,7),true,(188623/1000000)⟩, ⟨areaIndex (4,5,8),true,(28483/250000)⟩,
   ⟨areaIndex (2,3,8),false,(209669/500000)⟩, ⟨areaIndex (1,5,8),true,(124831/1000000)⟩, ⟨areaIndex (3,7,8),true,(27163/250000)⟩,
   ⟨areaIndex (0,5,8),true,(67173/500000)⟩, ⟨areaIndex (2,8,9),true,(2787/15625)⟩, ⟨areaIndex (1,2,8),false,(86953/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[24, 342, 0, 350, 36, 5, 340],⟨areaIndex (5,7,8),true,(52209/500000)⟩⟩, .regular ⟨.polynomial 32,[369, 9],⟨areaIndex (0,3,4),true,(354251/500000)⟩⟩,
   .regular ⟨.polynomial 33,[37, 10],⟨areaIndex (1,3,4),true,(36911/50000)⟩⟩, .regular ⟨.polynomial 34,[45, 12, 39],⟨areaIndex (0,3,5),true,(46721/100000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 372, 18],⟨areaIndex (0,4,7),true,(353133/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 373, 4],⟨areaIndex (0,5,7),true,(82941/250000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 366, 360],⟨areaIndex (1,2,4),true,(346229/1000000)⟩⟩, .regular ⟨.polynomial 49,[25, 14, 43],⟨areaIndex (1,3,5),true,(274799/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 45, 358],⟨areaIndex (2,3,4),true,(430507/1000000)⟩⟩, .regular ⟨.polynomial 50,[26, 362, 45],⟨areaIndex (2,3,5),true,(473623/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[364, 363, 15],⟨areaIndex (2,4,5),true,(74983/250000)⟩⟩, .regular ⟨.polynomial 38,[364, 21, 351],⟨areaIndex (2,5,9),true,(22773/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(22773/62500)⟩, ⟨areaIndex (2,4,5),true,(74983/250000)⟩, ⟨areaIndex (2,3,5),true,(473623/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(430507/1000000)⟩, ⟨areaIndex (1,3,5),true,(274799/500000)⟩, ⟨areaIndex (1,2,4),true,(346229/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(82941/250000)⟩, ⟨areaIndex (0,4,7),true,(353133/1000000)⟩, ⟨areaIndex (0,3,5),true,(46721/100000)⟩,
   ⟨areaIndex (1,3,4),true,(36911/50000)⟩, ⟨areaIndex (0,3,4),true,(354251/500000)⟩, ⟨areaIndex (5,7,8),true,(52209/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 60,[362, 12, 354],⟨areaIndex (3,4,9),true,(28089/100000)⟩⟩, .regular ⟨.polynomial 39,[397, 9, 394, 392, 38],⟨areaIndex (0,2,5),true,(231709/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[398, 6, 395, 69, 39],⟨areaIndex (1,2,5),true,(54573/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 66, 380, 12, 335],⟨areaIndex (1,2,3),true,(136911/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[395, 3, 14, 372, 37],⟨areaIndex (0,3,9),true,(98907/500000)⟩⟩, .regular ⟨.polynomial 5,[15, 364, 13, 367, 331],⟨areaIndex (0,3,7),true,(43297/200000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 5, 1, 45, 352],⟨areaIndex (3,5,9),true,(1897/8000)⟩⟩, .regular ⟨.polynomial 7,[3, 6, 16, 375, 40],⟨areaIndex (1,3,9),true,(38141/250000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 367, 12, 370, 334],⟨areaIndex (1,3,7),true,(237127/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 368, 11, 371, 335],⟨areaIndex (2,3,7),true,(83239/500000)⟩⟩,
   .regular ⟨.polynomial 57,[372, 3, 9, 369, 336],⟨areaIndex (3,7,9),true,(47691/500000)⟩⟩, .regular ⟨.polynomial 41,[405, 50, 398, 20, 357],⟨areaIndex (1,4,5),true,(129749/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(129749/1000000)⟩, ⟨areaIndex (3,7,9),true,(47691/500000)⟩, ⟨areaIndex (2,3,7),true,(83239/500000)⟩,
   ⟨areaIndex (1,3,7),true,(237127/1000000)⟩, ⟨areaIndex (1,3,9),true,(38141/250000)⟩, ⟨areaIndex (3,5,9),true,(1897/8000)⟩,
   ⟨areaIndex (0,3,7),true,(43297/200000)⟩, ⟨areaIndex (0,3,9),true,(98907/500000)⟩, ⟨areaIndex (1,2,3),true,(136911/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54573/250000)⟩, ⟨areaIndex (0,2,5),true,(231709/1000000)⟩, ⟨areaIndex (3,4,9),true,(28089/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[406, 39, 22, 384, 348],⟨areaIndex (0,4,8),true,(120779/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 61, 17, 378, 47],⟨areaIndex (1,5,8),true,(62819/500000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 62, 379, 53, 48],⟨areaIndex (4,5,8),true,(114369/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 8, 15, 54, 49],⟨areaIndex (4,5,9),true,(3751/12500)⟩⟩,
   .regular ⟨.polynomial 12,[23, 375, 22, 378, 48],⟨areaIndex (4,5,7),true,(5019/31250)⟩⟩, .regular ⟨.polynomial 43,[11, 389, 37, 411, 397, 26, 32],⟨areaIndex (0,3,8),true,(7609/40000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 49, 18, 48, 386, 4, 52],⟨areaIndex (1,8,9),true,(116199/500000)⟩⟩, .regular ⟨.polynomial 45,[1, 19, 47, 17, 14, 384, 53],⟨areaIndex (0,8,9),true,(118/625)⟩⟩,
   .regular ⟨.polynomial 17,[22, 374, 20, 382, 388, 3, 33],⟨areaIndex (3,5,9),true,(7467/31250)⟩⟩, .regular ⟨.polynomial 17,[23, 375, 21, 383, 389, 4, 56],⟨areaIndex (2,4,7),true,(174963/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[32, 374, 21, 43, 17, 7, 364],⟨areaIndex (3,5,8),true,(144163/1000000)⟩⟩, .regular ⟨.polynomial 19,[418, 49, 32, 403, 417, 43, 369],⟨areaIndex (1,7,8),true,(24637/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24637/200000)⟩, ⟨areaIndex (3,5,8),true,(144163/1000000)⟩, ⟨areaIndex (2,4,7),true,(174963/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(7467/31250)⟩, ⟨areaIndex (0,8,9),true,(118/625)⟩, ⟨areaIndex (1,8,9),true,(116199/500000)⟩,
   ⟨areaIndex (0,3,8),true,(7609/40000)⟩, ⟨areaIndex (4,5,7),true,(5019/31250)⟩, ⟨areaIndex (4,5,9),true,(3751/12500)⟩,
   ⟨areaIndex (4,5,8),true,(114369/1000000)⟩, ⟨areaIndex (1,5,8),true,(62819/500000)⟩, ⟨areaIndex (0,4,8),true,(120779/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 58,[49, 6, 42],⟨areaIndex (0,2,3),false,(673663/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 405, 51],⟨areaIndex (0,4,7),true,(353167/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[49, 56, 44],⟨areaIndex (1,2,3),false,(572413/1000000)⟩⟩, .regular ⟨.polynomial 62,[57, 13, 4],⟨areaIndex (1,3,5),true,(551491/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 6, 390],⟨areaIndex (2,3,4),true,(434441/1000000)⟩⟩, .regular ⟨.polynomial 55,[58, 394, 6],⟨areaIndex (2,3,5),true,(474709/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[396, 395, 15],⟨areaIndex (2,4,5),true,(300369/1000000)⟩⟩, .regular ⟨.polynomial 26,[393, 390, 14],⟨areaIndex (3,4,5),true,(21663/62500)⟩⟩,
   .regular ⟨.polynomial 59,[394, 21, 386],⟨areaIndex (3,4,9),true,(140691/500000)⟩⟩, .regular ⟨.polynomial 27,[43],⟨areaIndex (0,1,3),false,(145749/500000)⟩⟩,
   .regular ⟨.polynomial 47,[18],⟨areaIndex (3,4,9),false,(575299/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (3,5,9),false,(528771/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(528771/1000000)⟩, ⟨areaIndex (3,4,9),false,(575299/1000000)⟩, ⟨areaIndex (0,1,3),false,(145749/500000)⟩,
   ⟨areaIndex (3,4,9),true,(140691/500000)⟩, ⟨areaIndex (3,4,5),true,(21663/62500)⟩, ⟨areaIndex (2,4,5),true,(300369/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(474709/1000000)⟩, ⟨areaIndex (2,3,4),true,(434441/1000000)⟩, ⟨areaIndex (1,3,5),true,(551491/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(572413/1000000)⟩, ⟨areaIndex (0,4,7),true,(353167/1000000)⟩, ⟨areaIndex (0,2,3),false,(673663/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(40837/62500)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(699631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[384, 400, 12, 32, 384],⟨areaIndex (0,3,7),false,(98683/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[311, 65, 419, 26, 435, 44, 55],⟨areaIndex (1,2,8),true,(161273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[312, 66, 420, 27, 435, 49, 31],⟨areaIndex (1,3,8),true,(282193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[313, 67, 421, 28, 432, 12, 31],⟨areaIndex (2,3,8),true,(240267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[314, 68, 422, 29, 37, 9, 31],⟨areaIndex (3,8,9),true,(156801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[384, 395, 23, 64, 53, 11, 10],⟨areaIndex (3,4,8),true,(348019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[385, 396, 24, 65, 18, 27, 398],⟨areaIndex (4,7,8),true,(14033/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[381, 1, 417, 4, 441, 20, 394],⟨areaIndex (0,2,8),false,(221161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[382, 2, 418, 5, 440, 56],⟨areaIndex (0,4,8),true,(120943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[383, 3, 419, 6, 20, 386],⟨areaIndex (1,2,8),false,(432829/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(432829/1000000)⟩, ⟨areaIndex (0,4,8),true,(120943/1000000)⟩, ⟨areaIndex (0,2,8),false,(221161/500000)⟩,
   ⟨areaIndex (4,7,8),true,(14033/100000)⟩, ⟨areaIndex (3,4,8),true,(348019/1000000)⟩, ⟨areaIndex (3,8,9),true,(156801/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(240267/1000000)⟩, ⟨areaIndex (1,3,8),true,(282193/1000000)⟩, ⟨areaIndex (1,2,8),true,(161273/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(98683/250000)⟩, ⟨areaIndex (2,3,4),false,(699631/1000000)⟩, ⟨areaIndex (2,3,5),false,(40837/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[383, 25, 34, 7, 425, 416, 48],⟨areaIndex (2,8,9),true,(178867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[64, 4, 25, 421, 442, 436, 55],⟨areaIndex (0,5,8),true,(67299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[381, 402, 31, 36, 59, 18, 17],⟨areaIndex (3,4,8),true,(174099/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[382, 403, 32, 37, 42, 410, 40],⟨areaIndex (3,7,8),true,(108883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 29, 417, 10, 49, 24],⟨areaIndex (1,5,8),true,(126659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 30, 418, 11, 16],⟨areaIndex (2,3,8),false,(416229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 31, 419, 12, 23, 22],⟨areaIndex (4,5,8),true,(57803/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[381, 38, 414, 417, 51, 60, 52],⟨areaIndex (1,2,7),true,(190437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[382, 39, 415, 418, 392, 44],⟨areaIndex (1,4,7),false,(106737/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[383, 40, 416, 419, 28, 27],⟨areaIndex (2,3,7),true,(167403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[384, 41, 417, 420, 20, 27],⟨areaIndex (2,4,7),false,(96669/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[385, 42, 418, 421, 26, 38],⟨areaIndex (3,7,9),true,(1497/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1497/15625)⟩, ⟨areaIndex (2,4,7),false,(96669/250000)⟩, ⟨areaIndex (2,3,7),true,(167403/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(106737/200000)⟩, ⟨areaIndex (1,2,7),true,(190437/1000000)⟩, ⟨areaIndex (4,5,8),true,(57803/500000)⟩,
   ⟨areaIndex (2,3,8),false,(416229/1000000)⟩, ⟨areaIndex (1,5,8),true,(126659/1000000)⟩, ⟨areaIndex (3,7,8),true,(108883/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(174099/500000)⟩, ⟨areaIndex (0,5,8),true,(67299/500000)⟩, ⟨areaIndex (2,8,9),true,(178867/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[25, 414, 0, 422, 37, 5, 412],⟨areaIndex (5,7,8),true,(21007/200000)⟩⟩, .regular ⟨.polynomial 32,[441, 9],⟨areaIndex (0,3,4),true,(708733/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[38, 10],⟨areaIndex (1,3,4),true,(369459/500000)⟩⟩, .regular ⟨.polynomial 34,[45, 13, 40],⟨areaIndex (0,3,5),true,(234493/500000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 444, 19],⟨areaIndex (0,4,7),true,(354273/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 445, 4],⟨areaIndex (0,5,7),true,(332633/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 438, 432],⟨areaIndex (1,2,4),true,(347273/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 14, 44],⟨areaIndex (1,3,5),true,(110603/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 46, 430],⟨areaIndex (2,3,4),true,(217683/500000)⟩⟩, .regular ⟨.polynomial 50,[27, 434, 46],⟨areaIndex (2,3,5),true,(47743/100000)⟩⟩,
   .regular ⟨.polynomial 51,[436, 435, 15],⟨areaIndex (2,4,5),true,(150803/500000)⟩⟩, .regular ⟨.polynomial 38,[436, 22, 423],⟨areaIndex (2,5,9),true,(364867/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(364867/1000000)⟩, ⟨areaIndex (2,4,5),true,(150803/500000)⟩, ⟨areaIndex (2,3,5),true,(47743/100000)⟩,
   ⟨areaIndex (2,3,4),true,(217683/500000)⟩, ⟨areaIndex (1,3,5),true,(110603/200000)⟩, ⟨areaIndex (1,2,4),true,(347273/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(332633/1000000)⟩, ⟨areaIndex (0,4,7),true,(354273/1000000)⟩, ⟨areaIndex (0,3,5),true,(234493/500000)⟩,
   ⟨areaIndex (1,3,4),true,(369459/500000)⟩, ⟨areaIndex (0,3,4),true,(708733/1000000)⟩, ⟨areaIndex (5,7,8),true,(21007/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[434, 12, 426],⟨areaIndex (3,4,9),true,(17613/62500)⟩⟩, .regular ⟨.polynomial 39,[469, 9, 466, 464, 39],⟨areaIndex (0,2,5),true,(14533/62500)⟩⟩,
   .regular ⟨.polynomial 40,[470, 6, 467, 70, 40],⟨areaIndex (1,2,5),true,(44023/200000)⟩⟩, .regular ⟨.polynomial 3,[8, 67, 452, 12, 407],⟨areaIndex (1,2,3),true,(137887/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[467, 3, 14, 444, 38],⟨areaIndex (0,3,9),true,(49719/250000)⟩⟩, .regular ⟨.polynomial 5,[15, 436, 13, 439, 403],⟨areaIndex (0,3,7),true,(108427/500000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 5, 1, 46, 424],⟨areaIndex (3,5,9),true,(29893/125000)⟩⟩, .regular ⟨.polynomial 7,[3, 6, 16, 447, 41],⟨areaIndex (1,3,9),true,(76881/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 439, 12, 442, 406],⟨areaIndex (1,3,7),true,(47577/200000)⟩⟩, .regular ⟨.polynomial 10,[12, 440, 11, 443, 407],⟨areaIndex (2,3,7),true,(84037/500000)⟩⟩,
   .regular ⟨.polynomial 57,[444, 3, 9, 441, 408],⟨areaIndex (3,7,9),true,(95923/1000000)⟩⟩, .regular ⟨.polynomial 41,[477, 51, 470, 20, 429],⟨areaIndex (1,4,5),true,(130109/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(130109/1000000)⟩, ⟨areaIndex (3,7,9),true,(95923/1000000)⟩, ⟨areaIndex (2,3,7),true,(84037/500000)⟩,
   ⟨areaIndex (1,3,7),true,(47577/200000)⟩, ⟨areaIndex (1,3,9),true,(76881/500000)⟩, ⟨areaIndex (3,5,9),true,(29893/125000)⟩,
   ⟨areaIndex (0,3,7),true,(108427/500000)⟩, ⟨areaIndex (0,3,9),true,(49719/250000)⟩, ⟨areaIndex (1,2,3),true,(137887/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(44023/200000)⟩, ⟨areaIndex (0,2,5),true,(14533/62500)⟩, ⟨areaIndex (3,4,9),true,(17613/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 11,[478, 33, 22, 456, 420],⟨areaIndex (0,4,8),true,(120991/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 62, 17, 450, 48],⟨areaIndex (1,5,8),true,(63639/500000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 63, 451, 54, 49],⟨areaIndex (4,5,8),true,(115879/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 8, 15, 55, 50],⟨areaIndex (4,5,9),true,(303941/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 447, 22, 450, 49],⟨areaIndex (4,5,7),true,(161837/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 461, 37, 483, 469, 26, 32],⟨areaIndex (0,3,8),true,(190503/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 50, 18, 49, 458, 4, 53],⟨areaIndex (1,8,9),true,(58681/250000)⟩⟩, .regular ⟨.polynomial 45,[1, 19, 48, 17, 14, 456, 54],⟨areaIndex (0,8,9),true,(190489/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 446, 20, 454, 460, 3, 33],⟨areaIndex (3,5,9),true,(48301/200000)⟩⟩, .regular ⟨.polynomial 17,[23, 447, 21, 455, 461, 4, 57],⟨areaIndex (2,4,7),true,(88303/500000)⟩⟩,
   .regular ⟨.polynomial 18,[32, 446, 21, 44, 17, 7, 436],⟨areaIndex (3,5,8),true,(144891/1000000)⟩⟩, .regular ⟨.polynomial 19,[490, 50, 32, 475, 489, 43, 441],⟨areaIndex (1,7,8),true,(123473/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123473/1000000)⟩, ⟨areaIndex (3,5,8),true,(144891/1000000)⟩, ⟨areaIndex (2,4,7),true,(88303/500000)⟩,
   ⟨areaIndex (3,5,9),true,(48301/200000)⟩, ⟨areaIndex (0,8,9),true,(190489/1000000)⟩, ⟨areaIndex (1,8,9),true,(58681/250000)⟩,
   ⟨areaIndex (0,3,8),true,(190503/1000000)⟩, ⟨areaIndex (4,5,7),true,(161837/1000000)⟩, ⟨areaIndex (4,5,9),true,(303941/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(115879/1000000)⟩, ⟨areaIndex (1,5,8),true,(63639/500000)⟩, ⟨areaIndex (0,4,8),true,(120991/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 58,[50, 6, 42],⟨areaIndex (0,2,3),false,(41753/62500)⟩⟩, .regular ⟨.polynomial 22,[12, 477, 52],⟨areaIndex (0,4,7),true,(354321/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[50, 57, 44],⟨areaIndex (1,2,3),false,(113373/200000)⟩⟩, .regular ⟨.polynomial 62,[58, 13, 4],⟨areaIndex (1,3,5),true,(277181/500000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 6, 462],⟨areaIndex (2,3,4),true,(5471/12500)⟩⟩, .regular ⟨.polynomial 55,[59, 466, 6],⟨areaIndex (2,3,5),true,(239079/500000)⟩⟩,
   .regular ⟨.polynomial 56,[468, 467, 15],⟨areaIndex (2,4,5),true,(301879/1000000)⟩⟩, .regular ⟨.polynomial 26,[465, 462, 14],⟨areaIndex (3,4,5),true,(347837/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[466, 21, 458],⟨areaIndex (3,4,9),true,(281923/1000000)⟩⟩, .regular ⟨.polynomial 27,[43],⟨areaIndex (0,1,3),false,(291267/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18],⟨areaIndex (3,4,9),false,(285719/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (3,5,9),false,(263771/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(263771/500000)⟩, ⟨areaIndex (3,4,9),false,(285719/500000)⟩, ⟨areaIndex (0,1,3),false,(291267/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(281923/1000000)⟩, ⟨areaIndex (3,4,5),true,(347837/1000000)⟩, ⟨areaIndex (2,4,5),true,(301879/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(239079/500000)⟩, ⟨areaIndex (2,3,4),true,(5471/12500)⟩, ⟨areaIndex (1,3,5),true,(277181/500000)⟩,
   ⟨areaIndex (1,2,3),false,(113373/200000)⟩, ⟨areaIndex (0,4,7),true,(354321/1000000)⟩, ⟨areaIndex (0,2,3),false,(41753/62500)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(652163/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(698121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[456, 472, 12, 32, 456],⟨areaIndex (0,3,7),false,(196789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[383, 66, 491, 26, 507, 44, 55],⟨areaIndex (1,2,8),true,(20241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[384, 67, 492, 27, 507, 49, 31],⟨areaIndex (1,3,8),true,(28253/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[385, 68, 493, 28, 504, 12, 31],⟨areaIndex (2,3,8),true,(30237/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[386, 69, 494, 29, 37, 9, 31],⟨areaIndex (3,8,9),true,(19709/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[456, 467, 23, 65, 53, 11, 10],⟨areaIndex (3,4,8),true,(10901/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[457, 468, 24, 66, 18, 27, 470],⟨areaIndex (4,7,8),true,(140913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[453, 1, 489, 4, 513, 20, 466],⟨areaIndex (0,2,8),false,(440893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[454, 2, 490, 5, 512, 56],⟨areaIndex (0,4,8),true,(30269/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[455, 3, 491, 6, 20, 458],⟨areaIndex (1,2,8),false,(431559/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(431559/1000000)⟩, ⟨areaIndex (0,4,8),true,(30269/250000)⟩, ⟨areaIndex (0,2,8),false,(440893/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(140913/1000000)⟩, ⟨areaIndex (3,4,8),true,(10901/31250)⟩, ⟨areaIndex (3,8,9),true,(19709/125000)⟩,
   ⟨areaIndex (2,3,8),true,(30237/125000)⟩, ⟨areaIndex (1,3,8),true,(28253/100000)⟩, ⟨areaIndex (1,2,8),true,(20241/125000)⟩,
   ⟨areaIndex (0,3,7),false,(196789/500000)⟩, ⟨areaIndex (2,3,4),false,(698121/1000000)⟩, ⟨areaIndex (2,3,5),false,(652163/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[455, 25, 34, 7, 497, 488, 48],⟨areaIndex (2,8,9),true,(22391/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[64, 4, 25, 493, 514, 508, 55],⟨areaIndex (0,5,8),true,(67379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[453, 474, 31, 36, 59, 18, 17],⟨areaIndex (3,4,8),true,(349119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[454, 475, 32, 37, 42, 482, 40],⟨areaIndex (3,7,8),true,(109049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 29, 489, 10, 520, 519, 517],⟨areaIndex (0,1,8),true,(51213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[16, 30, 490, 11, 50, 25],⟨areaIndex (1,5,8),true,(31989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 31, 491, 12, 17],⟨areaIndex (2,3,8),false,(6473/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 32, 492, 13, 24, 23],⟨areaIndex (4,5,8),true,(11667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[454, 39, 487, 490, 52, 61, 53],⟨areaIndex (1,2,7),true,(95791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[455, 40, 488, 491, 465, 45],⟨areaIndex (1,4,7),false,(533619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[456, 41, 489, 492, 29, 28],⟨areaIndex (2,3,7),true,(84317/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[457, 42, 490, 493, 21, 28],⟨areaIndex (2,4,7),false,(96361/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(96361/250000)⟩, ⟨areaIndex (2,3,7),true,(84317/500000)⟩, ⟨areaIndex (1,4,7),false,(533619/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(95791/500000)⟩, ⟨areaIndex (4,5,8),true,(11667/100000)⟩, ⟨areaIndex (2,3,8),false,(6473/15625)⟩,
   ⟨areaIndex (1,5,8),true,(31989/250000)⟩, ⟨areaIndex (0,1,8),true,(51213/500000)⟩, ⟨areaIndex (3,7,8),true,(109049/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(349119/1000000)⟩, ⟨areaIndex (0,5,8),true,(67379/500000)⟩, ⟨areaIndex (2,8,9),true,(22391/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[458, 43, 491, 494, 27, 39],⟨areaIndex (3,7,9),true,(96379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[26, 487, 0, 495, 38, 5, 485],⟨areaIndex (5,7,8),true,(105437/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[514, 10],⟨areaIndex (0,3,4),true,(708899/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 11],⟨areaIndex (1,3,4),true,(184843/250000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 14, 41],⟨areaIndex (0,3,5),true,(58769/125000)⟩⟩, .regular ⟨.polynomial 48,[18, 517, 20],⟨areaIndex (0,4,7),true,(354989/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 518, 4],⟨areaIndex (0,5,7),true,(66639/200000)⟩⟩, .regular ⟨.polynomial 36,[27, 511, 505],⟨areaIndex (1,2,4),true,(43491/125000)⟩⟩,
   .regular ⟨.polynomial 64,[476, 512, 17],⟨areaIndex (1,3,8),false,(55061/125000)⟩⟩, .regular ⟨.polynomial 49,[28, 15, 46],⟨areaIndex (1,3,5),true,(555377/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 48, 504],⟨areaIndex (2,3,4),true,(2739/6250)⟩⟩, .regular ⟨.polynomial 50,[29, 508, 48],⟨areaIndex (2,3,5),true,(479787/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(479787/1000000)⟩, ⟨areaIndex (2,3,4),true,(2739/6250)⟩, ⟨areaIndex (1,3,5),true,(555377/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(55061/125000)⟩, ⟨areaIndex (1,2,4),true,(43491/125000)⟩, ⟨areaIndex (0,5,7),true,(66639/200000)⟩,
   ⟨areaIndex (0,4,7),true,(354989/1000000)⟩, ⟨areaIndex (0,3,5),true,(58769/125000)⟩, ⟨areaIndex (1,3,4),true,(184843/250000)⟩,
   ⟨areaIndex (0,3,4),true,(708899/1000000)⟩, ⟨areaIndex (5,7,8),true,(105437/1000000)⟩, ⟨areaIndex (3,7,9),true,(96379/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 51,[510, 509, 16],⟨areaIndex (2,4,5),true,(30267/100000)⟩⟩, .regular ⟨.polynomial 38,[510, 24, 497],⟨areaIndex (2,5,9),true,(45641/125000)⟩⟩,
   .regular ⟨.polynomial 60,[508, 13, 500],⟨areaIndex (3,4,9),true,(282379/1000000)⟩⟩, .regular ⟨.polynomial 39,[543, 10, 540, 538, 41],⟨areaIndex (0,2,5),true,(46617/200000)⟩⟩,
   .regular ⟨.polynomial 40,[544, 6, 541, 72, 42],⟨areaIndex (1,2,5),true,(44271/200000)⟩⟩, .regular ⟨.polynomial 3,[9, 69, 526, 13, 481],⟨areaIndex (1,2,3),true,(138521/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[541, 3, 15, 518, 40],⟨areaIndex (0,3,9),true,(9977/50000)⟩⟩, .regular ⟨.polynomial 5,[16, 510, 14, 513, 477],⟨areaIndex (0,3,7),true,(2171/10000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 5, 16, 520, 42],⟨areaIndex (1,3,9),true,(38631/250000)⟩⟩, .regular ⟨.polynomial 8,[17, 512, 11, 515, 479],⟨areaIndex (1,3,7),true,(238403/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 513, 10, 516, 480],⟨areaIndex (2,3,7),true,(169037/1000000)⟩⟩, .regular ⟨.polynomial 57,[517, 62, 8, 514, 481],⟨areaIndex (3,7,9),true,(96463/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(96463/1000000)⟩, ⟨areaIndex (2,3,7),true,(169037/1000000)⟩, ⟨areaIndex (1,3,7),true,(238403/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(38631/250000)⟩, ⟨areaIndex (0,3,7),true,(2171/10000)⟩, ⟨areaIndex (0,3,9),true,(9977/50000)⟩,
   ⟨areaIndex (1,2,3),true,(138521/1000000)⟩, ⟨areaIndex (1,2,5),true,(44271/200000)⟩, ⟨areaIndex (0,2,5),true,(46617/200000)⟩,
   ⟨areaIndex (3,4,9),true,(282379/1000000)⟩, ⟨areaIndex (2,5,9),true,(45641/125000)⟩, ⟨areaIndex (2,4,5),true,(30267/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 41,[550, 52, 543, 20, 502],⟨areaIndex (1,4,5),true,(130331/1000000)⟩⟩, .regular ⟨.polynomial 63,[8, 62, 15, 522, 48],⟨areaIndex (1,5,8),true,(16047/125000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 63, 523, 54, 49],⟨areaIndex (4,5,8),true,(58423/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 66, 13, 55, 50],⟨areaIndex (4,5,9),true,(306827/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 519, 21, 522, 49],⟨areaIndex (4,5,7),true,(162613/1000000)⟩⟩, .regular ⟨.polynomial 65,[36, 38, 71, 533, 20],⟨areaIndex (0,4,8),true,(607/5000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 534, 38, 556, 542, 26, 32],⟨areaIndex (0,3,8),true,(38137/200000)⟩⟩, .regular ⟨.polynomial 54,[70, 51, 17, 50, 531, 5, 54],⟨areaIndex (1,8,9),true,(236451/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 18, 49, 16, 13, 529, 55],⟨areaIndex (0,8,9),true,(95783/500000)⟩⟩, .regular ⟨.polynomial 17,[21, 519, 19, 527, 533, 4, 33],⟨areaIndex (3,5,9),true,(30387/125000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 520, 20, 528, 534, 5, 58],⟨areaIndex (2,4,7),true,(11101/62500)⟩⟩, .regular ⟨.polynomial 18,[32, 519, 20, 45, 16, 8, 509],⟨areaIndex (3,5,8),true,(36339/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(36339/250000)⟩, ⟨areaIndex (2,4,7),true,(11101/62500)⟩, ⟨areaIndex (3,5,9),true,(30387/125000)⟩,
   ⟨areaIndex (0,8,9),true,(95783/500000)⟩, ⟨areaIndex (1,8,9),true,(236451/1000000)⟩, ⟨areaIndex (0,3,8),true,(38137/200000)⟩,
   ⟨areaIndex (0,4,8),true,(607/5000)⟩, ⟨areaIndex (4,5,7),true,(162613/1000000)⟩, ⟨areaIndex (4,5,9),true,(306827/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(58423/500000)⟩, ⟨areaIndex (1,5,8),true,(16047/125000)⟩, ⟨areaIndex (1,4,5),true,(130331/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 19,[563, 51, 32, 548, 562, 44, 514],⟨areaIndex (1,7,8),true,(15457/125000)⟩⟩, .regular ⟨.polynomial 58,[51, 6, 42],⟨areaIndex (0,2,3),false,(4153/6250)⟩⟩,
   .regular ⟨.polynomial 22,[8, 550, 53],⟨areaIndex (0,4,7),true,(355313/1000000)⟩⟩, .regular ⟨.polynomial 61,[51, 58, 44],⟨areaIndex (1,2,3),false,(563301/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[59, 14, 4],⟨areaIndex (1,3,5),true,(278131/500000)⟩⟩, .regular ⟨.polynomial 25,[18, 6, 535],⟨areaIndex (2,3,4),true,(439653/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[60, 539, 6],⟨areaIndex (2,3,5),true,(120063/250000)⟩⟩, .regular ⟨.polynomial 56,[541, 540, 16],⟨areaIndex (2,4,5),true,(151423/500000)⟩⟩,
   .regular ⟨.polynomial 26,[538, 535, 15],⟨areaIndex (3,4,5),true,(348613/1000000)⟩⟩, .regular ⟨.polynomial 59,[539, 21, 531],⟨areaIndex (3,4,9),true,(282463/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[43],⟨areaIndex (0,1,3),false,(291101/1000000)⟩⟩, .regular ⟨.polynomial 47,[19],⟨areaIndex (3,4,9),false,(71069/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(71069/125000)⟩, ⟨areaIndex (0,1,3),false,(291101/1000000)⟩, ⟨areaIndex (3,4,9),true,(282463/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(348613/1000000)⟩, ⟨areaIndex (2,4,5),true,(151423/500000)⟩, ⟨areaIndex (2,3,5),true,(120063/250000)⟩,
   ⟨areaIndex (2,3,4),true,(439653/1000000)⟩, ⟨areaIndex (1,3,5),true,(278131/500000)⟩, ⟨areaIndex (1,2,3),false,(563301/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(355313/1000000)⟩, ⟨areaIndex (0,2,3),false,(4153/6250)⟩, ⟨areaIndex (1,7,8),true,(15457/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (3,5,9),false,(263383/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,5),false,(651387/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(348577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[529, 545, 12, 31, 529],⟨areaIndex (0,3,7),false,(196293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[456, 67, 564, 22, 580, 44, 55],⟨areaIndex (1,2,8),true,(81197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[457, 68, 565, 23, 580, 49, 31],⟨areaIndex (1,3,8),true,(282797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[458, 69, 566, 24, 577, 12, 31],⟨areaIndex (2,3,8),true,(121441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[459, 70, 567, 25, 36, 9, 31],⟨areaIndex (3,8,9),true,(79181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[529, 540, 23, 66, 53, 11, 10],⟨areaIndex (3,4,8),true,(349477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[530, 541, 24, 67, 18, 28, 543],⟨areaIndex (4,7,8),true,(141317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[526, 1, 562, 4, 586, 20, 539],⟨areaIndex (0,2,8),false,(439853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[527, 2, 563, 5, 19, 530],⟨areaIndex (1,2,8),false,(430639/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(430639/1000000)⟩, ⟨areaIndex (0,2,8),false,(439853/1000000)⟩, ⟨areaIndex (4,7,8),true,(141317/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(349477/1000000)⟩, ⟨areaIndex (3,8,9),true,(79181/500000)⟩, ⟨areaIndex (2,3,8),true,(121441/500000)⟩,
   ⟨areaIndex (1,3,8),true,(282797/1000000)⟩, ⟨areaIndex (1,2,8),true,(81197/500000)⟩, ⟨areaIndex (0,3,7),false,(196293/500000)⟩,
   ⟨areaIndex (2,3,4),false,(348577/500000)⟩, ⟨areaIndex (2,3,5),false,(651387/1000000)⟩, ⟨areaIndex (3,5,9),false,(263383/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[527, 24, 34, 6, 569, 560, 46],⟨areaIndex (2,8,9),true,(44823/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[63, 3, 24, 565, 586, 580, 54],⟨areaIndex (0,5,8),true,(134861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[525, 546, 30, 36, 58, 17, 16],⟨areaIndex (3,4,8),true,(174923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[526, 547, 31, 37, 41, 554, 39],⟨areaIndex (3,7,8),true,(109189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 28, 561, 9, 592, 591, 589],⟨areaIndex (0,1,8),true,(102437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 29, 562, 10, 48, 24],⟨areaIndex (1,5,8),true,(128813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 30, 563, 11, 16],⟨areaIndex (2,3,8),false,(413031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 31, 564, 12, 23, 22],⟨areaIndex (4,5,8),true,(117351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[526, 39, 559, 562, 50, 60, 51],⟨areaIndex (1,2,7),true,(192331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[527, 40, 560, 563, 537, 44],⟨areaIndex (1,4,7),false,(266789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[528, 41, 561, 564, 28, 27],⟨areaIndex (2,3,7),true,(169383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[529, 42, 562, 565, 20, 27],⟨areaIndex (2,4,7),false,(76931/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(76931/200000)⟩, ⟨areaIndex (2,3,7),true,(169383/1000000)⟩, ⟨areaIndex (1,4,7),false,(266789/500000)⟩,
   ⟨areaIndex (1,2,7),true,(192331/1000000)⟩, ⟨areaIndex (4,5,8),true,(117351/1000000)⟩, ⟨areaIndex (2,3,8),false,(413031/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(128813/1000000)⟩, ⟨areaIndex (0,1,8),true,(102437/1000000)⟩, ⟨areaIndex (3,7,8),true,(109189/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(174923/500000)⟩, ⟨areaIndex (0,5,8),true,(134861/1000000)⟩, ⟨areaIndex (2,8,9),true,(44823/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[530, 43, 563, 566, 26, 38],⟨areaIndex (3,7,9),true,(96771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[25, 559, 0, 567, 37, 5, 557],⟨areaIndex (5,7,8),true,(26427/250000)⟩⟩,
   .regular ⟨.polynomial 32,[586, 10],⟨areaIndex (0,3,4),true,(709039/1000000)⟩⟩, .regular ⟨.polynomial 33,[38, 11],⟨areaIndex (1,3,4),true,(147939/200000)⟩⟩,
   .regular ⟨.polynomial 34,[45, 14, 40],⟨areaIndex (0,3,5),true,(235451/500000)⟩⟩, .regular ⟨.polynomial 48,[47, 589, 19],⟨areaIndex (0,4,7),true,(355717/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 590, 4],⟨areaIndex (0,5,7),true,(333569/1000000)⟩⟩, .regular ⟨.polynomial 36,[26, 583, 577],⟨areaIndex (1,2,4),true,(174197/500000)⟩⟩,
   .regular ⟨.polynomial 64,[548, 584, 17],⟨areaIndex (1,3,8),false,(439761/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 15, 45],⟨areaIndex (1,3,5),true,(278483/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 47, 576],⟨areaIndex (2,3,4),true,(439999/1000000)⟩⟩, .regular ⟨.polynomial 50,[28, 580, 47],⟨areaIndex (2,3,5),true,(240619/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(240619/500000)⟩, ⟨areaIndex (2,3,4),true,(439999/1000000)⟩, ⟨areaIndex (1,3,5),true,(278483/500000)⟩,
   ⟨areaIndex (1,3,8),false,(439761/1000000)⟩, ⟨areaIndex (1,2,4),true,(174197/500000)⟩, ⟨areaIndex (0,5,7),true,(333569/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(355717/1000000)⟩, ⟨areaIndex (0,3,5),true,(235451/500000)⟩, ⟨areaIndex (1,3,4),true,(147939/200000)⟩,
   ⟨areaIndex (0,3,4),true,(709039/1000000)⟩, ⟨areaIndex (5,7,8),true,(26427/250000)⟩, ⟨areaIndex (3,7,9),true,(96771/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 51,[582, 581, 16],⟨areaIndex (2,4,5),true,(303351/1000000)⟩⟩, .regular ⟨.polynomial 38,[582, 24, 569],⟨areaIndex (2,5,9),true,(91323/250000)⟩⟩,
   .regular ⟨.polynomial 60,[580, 13, 572],⟨areaIndex (3,4,9),true,(282771/1000000)⟩⟩, .regular ⟨.polynomial 39,[615, 10, 612, 610, 40],⟨areaIndex (0,2,5),true,(116729/500000)⟩⟩,
   .regular ⟨.polynomial 66,[616, 57, 23, 611, 41],⟨areaIndex (0,2,8),true,(152359/1000000)⟩⟩, .regular ⟨.polynomial 40,[617, 7, 614, 71, 42],⟨areaIndex (1,2,5),true,(222191/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 69, 599, 14, 554],⟨areaIndex (1,2,3),true,(138937/1000000)⟩⟩, .regular ⟨.polynomial 4,[614, 4, 16, 591, 40],⟨areaIndex (0,3,9),true,(99991/500000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 583, 15, 586, 550],⟨areaIndex (0,3,7),true,(13579/62500)⟩⟩, .regular ⟨.polynomial 7,[2, 6, 17, 593, 42],⟨areaIndex (1,3,9),true,(38757/250000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 585, 12, 588, 552],⟨areaIndex (1,3,7),true,(47751/200000)⟩⟩, .regular ⟨.polynomial 10,[12, 586, 11, 589, 553],⟨areaIndex (2,3,7),true,(42407/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(42407/250000)⟩, ⟨areaIndex (1,3,7),true,(47751/200000)⟩, ⟨areaIndex (1,3,9),true,(38757/250000)⟩,
   ⟨areaIndex (0,3,7),true,(13579/62500)⟩, ⟨areaIndex (0,3,9),true,(99991/500000)⟩, ⟨areaIndex (1,2,3),true,(138937/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(222191/1000000)⟩, ⟨areaIndex (0,2,8),true,(152359/1000000)⟩, ⟨areaIndex (0,2,5),true,(116729/500000)⟩,
   ⟨areaIndex (3,4,9),true,(282771/1000000)⟩, ⟨areaIndex (2,5,9),true,(91323/250000)⟩, ⟨areaIndex (2,4,5),true,(303351/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 57,[590, 62, 9, 587, 554],⟨areaIndex (3,7,9),true,(24207/250000)⟩⟩, .regular ⟨.polynomial 41,[623, 52, 616, 21, 575],⟨areaIndex (1,4,5),true,(5219/40000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 62, 16, 595, 48],⟨areaIndex (1,5,8),true,(1291/10000)⟩⟩, .regular ⟨.polynomial 53,[14, 63, 596, 54, 49],⟨areaIndex (4,5,8),true,(14683/125000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 66, 14, 55, 50],⟨areaIndex (4,5,9),true,(77177/250000)⟩⟩, .regular ⟨.polynomial 12,[23, 592, 22, 595, 49],⟨areaIndex (4,5,7),true,(32657/200000)⟩⟩,
   .regular ⟨.polynomial 65,[37, 39, 71, 606, 21],⟨areaIndex (0,4,8),true,(60909/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 607, 39, 629, 615, 27, 33],⟨areaIndex (0,3,8),true,(38163/200000)⟩⟩,
   .regular ⟨.polynomial 54,[70, 51, 18, 50, 604, 5, 54],⟨areaIndex (1,8,9),true,(118813/500000)⟩⟩, .regular ⟨.polynomial 45,[1, 19, 49, 17, 13, 602, 55],⟨areaIndex (0,8,9),true,(48079/250000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 592, 20, 600, 606, 4, 34],⟨areaIndex (3,5,9),true,(61037/250000)⟩⟩, .regular ⟨.polynomial 17,[23, 593, 21, 601, 607, 5, 58],⟨areaIndex (2,4,7),true,(178281/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(178281/1000000)⟩, ⟨areaIndex (3,5,9),true,(61037/250000)⟩, ⟨areaIndex (0,8,9),true,(48079/250000)⟩,
   ⟨areaIndex (1,8,9),true,(118813/500000)⟩, ⟨areaIndex (0,3,8),true,(38163/200000)⟩, ⟨areaIndex (0,4,8),true,(60909/500000)⟩,
   ⟨areaIndex (4,5,7),true,(32657/200000)⟩, ⟨areaIndex (4,5,9),true,(77177/250000)⟩, ⟨areaIndex (4,5,8),true,(14683/125000)⟩,
   ⟨areaIndex (1,5,8),true,(1291/10000)⟩, ⟨areaIndex (1,4,5),true,(5219/40000)⟩, ⟨areaIndex (3,7,9),true,(24207/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 18,[33, 592, 21, 46, 16, 8, 582],⟨areaIndex (3,5,8),true,(29133/200000)⟩⟩, .regular ⟨.polynomial 19,[636, 51, 33, 621, 635, 45, 587],⟨areaIndex (1,7,8),true,(30947/250000)⟩⟩,
   .regular ⟨.polynomial 58,[51, 6, 43],⟨areaIndex (0,2,3),false,(662069/1000000)⟩⟩, .regular ⟨.polynomial 67,[22, 8, 609],⟨areaIndex (0,2,4),true,(367177/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 624, 54],⟨areaIndex (0,4,7),true,(71227/200000)⟩⟩, .regular ⟨.polynomial 61,[53, 59, 46],⟨areaIndex (1,2,3),false,(560873/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[60, 15, 5],⟨areaIndex (1,3,5),true,(278781/500000)⟩⟩, .regular ⟨.polynomial 25,[19, 7, 609],⟨areaIndex (2,3,4),true,(440909/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[61, 613, 7],⟨areaIndex (2,3,5),true,(481547/1000000)⟩⟩, .regular ⟨.polynomial 56,[615, 614, 17],⟨areaIndex (2,4,5),true,(37933/125000)⟩⟩,
   .regular ⟨.polynomial 26,[612, 609, 16],⟨areaIndex (3,4,5),true,(69857/200000)⟩⟩, .regular ⟨.polynomial 59,[613, 22, 605],⟨areaIndex (3,4,9),true,(70707/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(70707/250000)⟩, ⟨areaIndex (3,4,5),true,(69857/200000)⟩, ⟨areaIndex (2,4,5),true,(37933/125000)⟩,
   ⟨areaIndex (2,3,5),true,(481547/1000000)⟩, ⟨areaIndex (2,3,4),true,(440909/1000000)⟩, ⟨areaIndex (1,3,5),true,(278781/500000)⟩,
   ⟨areaIndex (1,2,3),false,(560873/1000000)⟩, ⟨areaIndex (0,4,7),true,(71227/200000)⟩, ⟨areaIndex (0,2,4),true,(367177/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(662069/1000000)⟩, ⟨areaIndex (1,7,8),true,(30947/250000)⟩, ⟨areaIndex (3,5,8),true,(29133/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 27,[45],⟨areaIndex (0,1,3),false,(290961/1000000)⟩⟩, .regular ⟨.polynomial 68,[45],⟨areaIndex (0,1,4),false,(52061/200000)⟩⟩,
   .regular ⟨.polynomial 47,[21],⟨areaIndex (3,4,9),false,(566671/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (3,5,9),false,(263047/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,5),false,(130143/200000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(559091/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(87067/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[605, 621, 14, 34, 605],⟨areaIndex (0,3,7),false,(97941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[606, 65, 25, 24, 7, 6],⟨areaIndex (0,1,8),false,(81477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[533, 71, 641, 26, 657, 49, 60],⟨areaIndex (1,2,8),true,(10171/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[534, 72, 642, 27, 657, 54, 35],⟨areaIndex (1,3,8),true,(283003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[535, 73, 643, 28, 654, 15, 35],⟨areaIndex (2,3,8),true,(121751/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(121751/500000)⟩, ⟨areaIndex (1,3,8),true,(283003/1000000)⟩, ⟨areaIndex (1,2,8),true,(10171/62500)⟩,
   ⟨areaIndex (0,1,8),false,(81477/500000)⟩, ⟨areaIndex (0,3,7),false,(97941/250000)⟩, ⟨areaIndex (2,3,4),false,(87067/125000)⟩,
   ⟨areaIndex (2,4,5),false,(559091/1000000)⟩, ⟨areaIndex (2,3,5),false,(130143/200000)⟩, ⟨areaIndex (3,5,9),false,(263047/500000)⟩,
   ⟨areaIndex (3,4,9),false,(566671/1000000)⟩, ⟨areaIndex (0,1,4),false,(52061/200000)⟩, ⟨areaIndex (0,1,3),false,(290961/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[536, 74, 644, 29, 40, 12, 35],⟨areaIndex (3,8,9),true,(158829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[606, 617, 27, 71, 58, 14, 13],⟨areaIndex (3,4,8),true,(174977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[607, 618, 28, 72, 21, 32, 620],⟨areaIndex (4,7,8),true,(141647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[603, 1, 639, 4, 663, 24, 616],⟨areaIndex (0,2,8),false,(109777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[604, 2, 640, 5, 660, 612, 610],⟨areaIndex (0,8,9),false,(234841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[605, 3, 641, 6, 23, 608],⟨areaIndex (1,2,8),false,(429981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[605, 29, 39, 7, 647, 638, 52],⟨areaIndex (2,8,9),true,(179407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[69, 4, 29, 643, 664, 658, 60],⟨areaIndex (0,5,8),true,(134929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[603, 624, 35, 41, 64, 21, 20],⟨areaIndex (3,4,8),true,(350381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[604, 625, 36, 42, 46, 632, 44],⟨areaIndex (3,7,8),true,(27321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 33, 639, 10, 670, 669, 667],⟨areaIndex (0,1,8),true,(102447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[18, 34, 640, 11, 53, 28],⟨areaIndex (1,5,8),true,(8089/62500)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(8089/62500)⟩, ⟨areaIndex (0,1,8),true,(102447/1000000)⟩, ⟨areaIndex (3,7,8),true,(27321/250000)⟩,
   ⟨areaIndex (3,4,8),true,(350381/1000000)⟩, ⟨areaIndex (0,5,8),true,(134929/1000000)⟩, ⟨areaIndex (2,8,9),true,(179407/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(429981/1000000)⟩, ⟨areaIndex (0,8,9),false,(234841/500000)⟩, ⟨areaIndex (0,2,8),false,(109777/250000)⟩,
   ⟨areaIndex (4,7,8),true,(141647/1000000)⟩, ⟨areaIndex (3,4,8),true,(174977/500000)⟩, ⟨areaIndex (3,8,9),true,(158829/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[19, 35, 641, 12, 19],⟨areaIndex (2,3,8),false,(8241/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[20, 36, 642, 13, 29, 19],⟨areaIndex (2,4,8),false,(291017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 37, 643, 14, 28, 27],⟨areaIndex (4,5,8),true,(117851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[605, 45, 638, 641, 56, 67, 57],⟨areaIndex (1,2,7),true,(96417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[606, 46, 639, 642, 616, 50],⟨areaIndex (1,4,7),false,(33347/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[607, 47, 640, 643, 33, 32],⟨areaIndex (2,3,7),true,(169853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[608, 48, 641, 644, 23, 32],⟨areaIndex (2,4,7),false,(384151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[609, 49, 642, 645, 26, 25],⟨areaIndex (2,5,7),false,(128507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,8, false⟩,[610, 50, 643, 646, 7, 6, 649],⟨areaIndex (2,7,8),false,(296769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[611, 51, 644, 647, 33, 46],⟨areaIndex (3,7,9),true,(12129/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[31, 640, 0, 648, 45, 7, 638],⟨areaIndex (5,7,8),true,(52949/500000)⟩⟩, .regular ⟨.polynomial 32,[667, 13],⟨areaIndex (0,3,4),true,(354567/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(354567/500000)⟩, ⟨areaIndex (5,7,8),true,(52949/500000)⟩, ⟨areaIndex (3,7,9),true,(12129/125000)⟩,
   ⟨areaIndex (2,7,8),false,(296769/1000000)⟩, ⟨areaIndex (2,5,7),false,(128507/250000)⟩, ⟨areaIndex (2,4,7),false,(384151/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(169853/1000000)⟩, ⟨areaIndex (1,4,7),false,(33347/62500)⟩, ⟨areaIndex (1,2,7),true,(96417/500000)⟩,
   ⟨areaIndex (4,5,8),true,(117851/1000000)⟩, ⟨areaIndex (2,4,8),false,(291017/1000000)⟩, ⟨areaIndex (2,3,8),false,(8241/20000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 33,[46, 14],⟨areaIndex (1,3,4),true,(369961/500000)⟩⟩, .regular ⟨.polynomial 34,[53, 17, 48],⟨areaIndex (0,3,5),true,(471409/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[55, 670, 23],⟨areaIndex (0,4,7),true,(71293/200000)⟩⟩, .regular ⟨.polynomial 48,[563, 671, 24],⟨areaIndex (0,4,8),false,(8733/31250)⟩⟩,
   .regular ⟨.polynomial 35,[20, 672, 5],⟨areaIndex (0,5,7),true,(333827/1000000)⟩⟩, .regular ⟨.polynomial 35,[564, 673, 6],⟨areaIndex (0,5,8),false,(182291/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 666, 660],⟨areaIndex (1,2,4),true,(5449/15625)⟩⟩, .regular ⟨.polynomial 64,[631, 667, 22],⟨areaIndex (1,3,8),false,(219613/500000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 20, 55],⟨areaIndex (1,3,5),true,(139523/250000)⟩⟩, .regular ⟨.polynomial 37,[15, 57, 659],⟨areaIndex (2,3,4),true,(220567/500000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 663, 57],⟨areaIndex (2,3,5),true,(482167/1000000)⟩⟩, .regular ⟨.polynomial 51,[665, 664, 20],⟨areaIndex (2,4,5),true,(303851/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(303851/1000000)⟩, ⟨areaIndex (2,3,5),true,(482167/1000000)⟩, ⟨areaIndex (2,3,4),true,(220567/500000)⟩,
   ⟨areaIndex (1,3,5),true,(139523/250000)⟩, ⟨areaIndex (1,3,8),false,(219613/500000)⟩, ⟨areaIndex (1,2,4),true,(5449/15625)⟩,
   ⟨areaIndex (0,5,8),false,(182291/500000)⟩, ⟨areaIndex (0,5,7),true,(333827/1000000)⟩, ⟨areaIndex (0,4,8),false,(8733/31250)⟩,
   ⟨areaIndex (0,4,7),true,(71293/200000)⟩, ⟨areaIndex (0,3,5),true,(471409/1000000)⟩, ⟨areaIndex (1,3,4),true,(369961/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 38,[665, 29, 652],⟨areaIndex (2,5,9),true,(365407/1000000)⟩⟩, .regular ⟨.polynomial 60,[663, 15, 655],⟨areaIndex (3,4,9),true,(35379/125000)⟩⟩,
   .regular ⟨.polynomial 39,[698, 12, 695, 693, 49],⟨areaIndex (0,2,5),true,(58433/250000)⟩⟩, .regular ⟨.polynomial 66,[699, 67, 28, 694, 50],⟨areaIndex (0,2,8),true,(152483/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[700, 7, 697, 81, 51],⟨areaIndex (1,2,5),true,(222791/1000000)⟩⟩, .regular ⟨.polynomial 69,[52, 637, 699, 79, 16],⟨areaIndex (0,1,9),false,(161237/500000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 80, 683, 17, 638],⟨areaIndex (1,2,3),true,(6961/50000)⟩⟩, .regular ⟨.polynomial 70,[9, 6, 675, 7, 50],⟨areaIndex (2,4,9),true,(291143/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[699, 6, 20, 676, 49],⟨areaIndex (0,3,9),true,(20027/100000)⟩⟩, .regular ⟨.polynomial 5,[21, 668, 19, 671, 635],⟨areaIndex (0,3,7),true,(108687/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 8, 21, 678, 51],⟨areaIndex (1,3,9),true,(155363/1000000)⟩⟩, .regular ⟨.polynomial 8,[22, 670, 14, 673, 637],⟨areaIndex (1,3,7),true,(47801/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(47801/200000)⟩, ⟨areaIndex (1,3,9),true,(155363/1000000)⟩, ⟨areaIndex (0,3,7),true,(108687/500000)⟩,
   ⟨areaIndex (0,3,9),true,(20027/100000)⟩, ⟨areaIndex (2,4,9),true,(291143/1000000)⟩, ⟨areaIndex (1,2,3),true,(6961/50000)⟩,
   ⟨areaIndex (0,1,9),false,(161237/500000)⟩, ⟨areaIndex (1,2,5),true,(222791/1000000)⟩, ⟨areaIndex (0,2,8),true,(152483/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(58433/250000)⟩, ⟨areaIndex (3,4,9),true,(35379/125000)⟩, ⟨areaIndex (2,5,9),true,(365407/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 10,[14, 671, 13, 674, 638],⟨areaIndex (2,3,7),true,(21251/125000)⟩⟩, .regular ⟨.polynomial 57,[675, 74, 11, 672, 639],⟨areaIndex (3,7,9),true,(9707/100000)⟩⟩,
   .regular ⟨.polynomial 41,[708, 63, 701, 25, 660],⟨areaIndex (1,4,5),true,(65297/500000)⟩⟩, .regular ⟨.polynomial 63,[10, 74, 18, 680, 58],⟨areaIndex (1,5,8),true,(64817/500000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 75, 681, 65, 59],⟨areaIndex (4,5,8),true,(117937/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 78, 16, 66, 60],⟨areaIndex (4,5,9),true,(4846/15625)⟩⟩,
   .regular ⟨.polynomial 12,[27, 677, 25, 680, 58],⟨areaIndex (4,5,7),true,(81933/500000)⟩⟩, .regular ⟨.polynomial 65,[44, 46, 83, 691, 23],⟨areaIndex (0,4,8),true,(61063/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 692, 46, 714, 700, 31, 39],⟨areaIndex (0,3,8),true,(23863/125000)⟩⟩, .regular ⟨.polynomial 54,[82, 59, 20, 58, 689, 5, 64],⟨areaIndex (1,8,9),true,(47701/200000)⟩⟩,
   .regular ⟨.polynomial 71,[664, 65, 20, 19, 13, 22, 34],⟨areaIndex (2,5,9),false,(624503/1000000)⟩⟩, .regular ⟨.polynomial 71,[35, 22, 21, 20, 14, 23, 66],⟨areaIndex (0,4,9),true,(59339/100000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(59339/100000)⟩, ⟨areaIndex (2,5,9),false,(624503/1000000)⟩, ⟨areaIndex (1,8,9),true,(47701/200000)⟩,
   ⟨areaIndex (0,3,8),true,(23863/125000)⟩, ⟨areaIndex (0,4,8),true,(61063/500000)⟩, ⟨areaIndex (4,5,7),true,(81933/500000)⟩,
   ⟨areaIndex (4,5,9),true,(4846/15625)⟩, ⟨areaIndex (4,5,8),true,(117937/1000000)⟩, ⟨areaIndex (1,5,8),true,(64817/500000)⟩,
   ⟨areaIndex (1,4,5),true,(65297/500000)⟩, ⟨areaIndex (3,7,9),true,(9707/100000)⟩, ⟨areaIndex (2,3,7),true,(21251/125000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 45,[3, 23, 59, 21, 15, 689, 67],⟨areaIndex (0,8,9),true,(96437/500000)⟩⟩, .regular ⟨.polynomial 46,[36, 24, 23, 20, 14, 25, 68],⟨areaIndex (1,4,9),true,(584951/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[658, 49, 24, 64, 15, 692, 37],⟨areaIndex (2,8,9),false,(409733/1000000)⟩⟩, .regular ⟨.polynomial 17,[28, 681, 26, 689, 695, 8, 44],⟨areaIndex (3,5,9),true,(244861/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 682, 27, 690, 696, 9, 72],⟨areaIndex (2,4,7),true,(44699/250000)⟩⟩, .regular ⟨.polynomial 73,[1, 695, 28, 56, 697, 12, 72],⟨areaIndex (4,8,9),true,(124303/500000)⟩⟩,
   .regular ⟨.polynomial 74,[28, 37, 6, 689, 21, 11, 676],⟨areaIndex (5,7,9),true,(217013/1000000)⟩⟩, .regular ⟨.polynomial 18,[43, 683, 29, 59, 22, 14, 673],⟨areaIndex (3,5,8),true,(36471/250000)⟩⟩,
   .regular ⟨.polynomial 19,[727, 65, 43, 712, 726, 58, 678],⟨areaIndex (1,7,8),true,(123889/1000000)⟩⟩, .regular ⟨.polynomial 75,[724, 66, 35, 713, 89, 59, 679],⟨areaIndex (2,7,8),true,(140277/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[66, 13, 57],⟨areaIndex (0,2,3),false,(330127/500000)⟩⟩, .regular ⟨.polynomial 67,[31, 15, 701],⟨areaIndex (0,2,4),true,(367609/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(367609/1000000)⟩, ⟨areaIndex (0,2,3),false,(330127/500000)⟩, ⟨areaIndex (2,7,8),true,(140277/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(123889/1000000)⟩, ⟨areaIndex (3,5,8),true,(36471/250000)⟩, ⟨areaIndex (5,7,9),true,(217013/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(124303/500000)⟩, ⟨areaIndex (2,4,7),true,(44699/250000)⟩, ⟨areaIndex (3,5,9),true,(244861/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(409733/1000000)⟩, ⟨areaIndex (1,4,9),true,(584951/1000000)⟩, ⟨areaIndex (0,8,9),true,(96437/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 76,[68, 716, 51],⟨areaIndex (0,2,7),false,(642877/1000000)⟩⟩, .regular ⟨.polynomial 77,[16, 65, 5],⟨areaIndex (0,3,5),true,(471717/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 718, 71],⟨areaIndex (0,4,7),true,(356773/1000000)⟩⟩, .regular ⟨.polynomial 78,[67, 14, 691],⟨areaIndex (0,5,9),true,(420803/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[70, 77, 63],⟨areaIndex (1,2,3),false,(139757/250000)⟩⟩, .regular ⟨.polynomial 62,[78, 25, 9],⟨areaIndex (1,3,5),true,(558521/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[714, 9, 75],⟨areaIndex (1,4,7),true,(44817/125000)⟩⟩, .regular ⟨.polynomial 80,[27, 10, 56],⟨areaIndex (1,5,7),true,(359421/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[28, 22, 696],⟨areaIndex (1,5,9),true,(461139/1000000)⟩⟩, .regular ⟨.polynomial 25,[32, 16, 707],⟨areaIndex (2,3,4),true,(110451/250000)⟩⟩,
   .regular ⟨.polynomial 55,[82, 711, 14],⟨areaIndex (2,3,5),true,(241193/500000)⟩⟩, .regular ⟨.polynomial 56,[713, 712, 30],⟨areaIndex (2,4,5),true,(303937/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(303937/1000000)⟩, ⟨areaIndex (2,3,5),true,(241193/500000)⟩, ⟨areaIndex (2,3,4),true,(110451/250000)⟩,
   ⟨areaIndex (1,5,9),true,(461139/1000000)⟩, ⟨areaIndex (1,5,7),true,(359421/1000000)⟩, ⟨areaIndex (1,4,7),true,(44817/125000)⟩,
   ⟨areaIndex (1,3,5),true,(558521/1000000)⟩, ⟨areaIndex (1,2,3),false,(139757/250000)⟩, ⟨areaIndex (0,5,9),true,(420803/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(356773/1000000)⟩, ⟨areaIndex (0,3,5),true,(471717/1000000)⟩, ⟨areaIndex (0,2,7),false,(642877/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 26,[710, 707, 29],⟨areaIndex (3,4,5),true,(174933/500000)⟩⟩, .regular ⟨.polynomial 26,[675, 708, 30],⟨areaIndex (3,4,7),false,(248209/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[712, 36, 704],⟨areaIndex (3,4,9),true,(28307/100000)⟩⟩, .regular ⟨.polynomial 27,[63],⟨areaIndex (0,1,3),false,(145433/500000)⟩⟩,
   .regular ⟨.polynomial 68,[63],⟨areaIndex (0,1,4),false,(130039/500000)⟩⟩, .regular ⟨.polynomial 82,[5],⟨areaIndex (2,4,9),false,(696063/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[36],⟨areaIndex (3,4,9),false,(113047/200000)⟩⟩, .regular ⟨.polynomial 47,[4],⟨areaIndex (4,5,9),false,(592309/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (3,5,9),false,(525513/1000000)⟩⟩, .support 83 ⟨areaIndex (0,1,5), areaIndex (0,5,8), areaIndex (0,1,8), (1023/1000)⟩ [96, 63] ⟨areaIndex (0,1,5),false,(126593/500000)⟩,
   .support 84 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [87, 89] ⟨areaIndex (0,2,9),true,(97037/1000000)⟩, .support 85 ⟨areaIndex (2,5,9), areaIndex (2,5,7), areaIndex (2,7,9), (1023/1000)⟩ [58, 75] ⟨areaIndex (2,7,9),true,(909/5000)⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(909/5000)⟩, ⟨areaIndex (0,2,9),true,(97037/1000000)⟩, ⟨areaIndex (0,1,5),false,(126593/500000)⟩,
   ⟨areaIndex (3,5,9),false,(525513/1000000)⟩, ⟨areaIndex (4,5,9),false,(592309/1000000)⟩, ⟨areaIndex (3,4,9),false,(113047/200000)⟩,
   ⟨areaIndex (2,4,9),false,(696063/1000000)⟩, ⟨areaIndex (0,1,4),false,(130039/500000)⟩, ⟨areaIndex (0,1,3),false,(145433/500000)⟩,
   ⟨areaIndex (3,4,9),true,(28307/100000)⟩, ⟨areaIndex (3,4,7),false,(248209/1000000)⟩, ⟨areaIndex (3,4,5),true,(174933/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 30,[11],⟨areaIndex (2,3,5),false,(325067/500000)⟩⟩, .regular ⟨.polynomial 31,[15],⟨areaIndex (2,4,5),false,(139549/250000)⟩⟩,
   .regular ⟨.polynomial 31,[14],⟨areaIndex (2,3,4),false,(696063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[709, 725, 24, 53, 11, 10],⟨areaIndex (0,1,7),false,(250739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[710, 726, 25, 54, 710],⟨areaIndex (0,3,7),false,(195563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, true⟩,[711, 727, 26, 55, 30, 2],⟨areaIndex (2,3,7),false,(19839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[712, 728, 27, 56, 28, 692],⟨areaIndex (3,5,7),false,(36551/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[713, 94, 47, 46, 15, 14],⟨areaIndex (0,1,8),false,(4067/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,5, false⟩,[714, 95, 48, 47, 761, 703, 701],⟨areaIndex (1,5,8),false,(96619/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[641, 102, 749, 49, 765, 74, 89],⟨areaIndex (1,2,8),true,(162977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[642, 103, 750, 50, 765, 81, 58],⟨areaIndex (1,3,8),true,(283151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[643, 104, 751, 51, 762, 25, 58],⟨areaIndex (2,3,8),true,(30491/125000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(30491/125000)⟩, ⟨areaIndex (1,3,8),true,(283151/1000000)⟩, ⟨areaIndex (1,2,8),true,(162977/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(96619/250000)⟩, ⟨areaIndex (0,1,8),false,(4067/25000)⟩, ⟨areaIndex (3,5,7),false,(36551/200000)⟩,
   ⟨areaIndex (2,3,7),false,(19839/50000)⟩, ⟨areaIndex (0,3,7),false,(195563/500000)⟩, ⟨areaIndex (0,1,7),false,(250739/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(696063/1000000)⟩, ⟨areaIndex (2,4,5),false,(139549/250000)⟩, ⟨areaIndex (2,3,5),false,(325067/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,7, true⟩,[644, 105, 752, 52, 7, 734],⟨areaIndex (3,7,8),false,(210637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[645, 106, 753, 53, 64, 22, 59],⟨areaIndex (3,8,9),true,(3183/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,5, true⟩,[646, 107, 754, 54, 717, 695],⟨areaIndex (4,5,8),false,(297391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[716, 727, 50, 103, 36, 56, 729],⟨areaIndex (4,7,8),true,(141917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,9, true⟩,[712, 738, 33, 64, 768, 720, 718],⟨areaIndex (0,7,9),false,(344511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, true⟩,[713, 739, 34, 65, 36, 716],⟨areaIndex (1,2,7),false,(590733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[714, 740, 35, 66, 714],⟨areaIndex (1,3,7),false,(431071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, true⟩,[715, 741, 36, 67, 713, 711],⟨areaIndex (1,7,9),false,(335173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,9, false⟩,[716, 742, 37, 68, 714, 25],⟨areaIndex (3,7,9),false,(171653/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, true⟩,[717, 743, 38, 69, 55, 26],⟨areaIndex (4,7,9),false,(145489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[718, 109, 754, 11, 778, 47, 731],⟨areaIndex (0,2,8),false,(438477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[719, 110, 755, 12, 778, 729],⟨areaIndex (0,3,8),false,(355309/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(355309/1000000)⟩, ⟨areaIndex (0,2,8),false,(438477/1000000)⟩, ⟨areaIndex (4,7,9),false,(145489/500000)⟩,
   ⟨areaIndex (3,7,9),false,(171653/500000)⟩, ⟨areaIndex (1,7,9),false,(335173/500000)⟩, ⟨areaIndex (1,3,7),false,(431071/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(590733/1000000)⟩, ⟨areaIndex (0,7,9),false,(344511/500000)⟩, ⟨areaIndex (4,7,8),true,(141917/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(297391/1000000)⟩, ⟨areaIndex (3,8,9),true,(3183/20000)⟩, ⟨areaIndex (3,7,8),false,(210637/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[720, 111, 756, 13, 776, 728, 726],⟨areaIndex (0,8,9),false,(469213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[721, 112, 757, 14, 44, 724],⟨areaIndex (1,2,8),false,(429427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[722, 113, 758, 15, 722],⟨areaIndex (1,4,8),false,(9963/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[723, 114, 759, 16, 721, 719],⟨areaIndex (1,8,9),false,(125323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[724, 115, 760, 17, 724],⟨areaIndex (3,4,8),false,(63307/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[725, 116, 761, 18, 721, 38],⟨areaIndex (4,8,9),false,(47663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[725, 58, 74, 19, 767, 758, 89],⟨areaIndex (2,8,9),true,(5609/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[110, 15, 58, 763, 784, 778, 98],⟨areaIndex (0,5,8),true,(2109/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[723, 744, 70, 76, 103, 43, 41],⟨areaIndex (3,4,8),true,(350783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[724, 745, 71, 77, 81, 752, 79],⟨areaIndex (3,7,8),true,(2187/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, true⟩,[31, 756, 65, 81, 93, 37, 38],⟨areaIndex (5,7,9),false,(447193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[34, 63, 760, 23, 791, 790, 788],⟨areaIndex (0,1,8),true,(20491/200000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(20491/200000)⟩, ⟨areaIndex (5,7,9),false,(447193/1000000)⟩, ⟨areaIndex (3,7,8),true,(2187/20000)⟩,
   ⟨areaIndex (3,4,8),true,(350783/1000000)⟩, ⟨areaIndex (0,5,8),true,(2109/15625)⟩, ⟨areaIndex (2,8,9),true,(5609/31250)⟩,
   ⟨areaIndex (4,8,9),false,(47663/100000)⟩, ⟨areaIndex (3,4,8),false,(63307/125000)⟩, ⟨areaIndex (1,8,9),false,(125323/250000)⟩,
   ⟨areaIndex (1,4,8),false,(9963/40000)⟩, ⟨areaIndex (1,2,8),false,(429427/1000000)⟩, ⟨areaIndex (0,8,9),false,(469213/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[35, 64, 761, 24, 91, 54],⟨areaIndex (1,5,8),true,(129887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[36, 65, 762, 25, 36],⟨areaIndex (2,3,8),false,(329/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[37, 66, 763, 26, 52, 36],⟨areaIndex (2,4,8),false,(57979/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[38, 67, 764, 27, 38],⟨areaIndex (2,5,8),false,(130161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[39, 68, 765, 28, 39],⟨areaIndex (3,5,8),false,(156603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[40, 69, 766, 29, 729, 44],⟨areaIndex (3,8,9),false,(5173/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[41, 70, 767, 30, 54, 53],⟨areaIndex (4,5,8),true,(14781/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[42, 71, 768, 31, 120, 765, 724],⟨areaIndex (4,7,8),false,(7287/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[43, 72, 769, 32, 81, 76],⟨areaIndex (5,8,9),false,(33229/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[731, 86, 764, 767, 796, 69, 102],⟨areaIndex (0,2,7),true,(33357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[732, 87, 765, 768, 118, 68],⟨areaIndex (0,3,7),true,(217431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,8, false⟩,[733, 88, 766, 769, 23, 87, 15],⟨areaIndex (0,7,8),false,(88561/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(88561/500000)⟩, ⟨areaIndex (0,3,7),true,(217431/1000000)⟩, ⟨areaIndex (0,2,7),true,(33357/125000)⟩,
   ⟨areaIndex (5,8,9),false,(33229/125000)⟩, ⟨areaIndex (4,7,8),false,(7287/25000)⟩, ⟨areaIndex (4,5,8),true,(14781/125000)⟩,
   ⟨areaIndex (3,8,9),false,(5173/12500)⟩, ⟨areaIndex (3,5,8),false,(156603/500000)⟩, ⟨areaIndex (2,5,8),false,(130161/500000)⟩,
   ⟨areaIndex (2,4,8),false,(57979/200000)⟩, ⟨areaIndex (2,3,8),false,(329/800)⟩, ⟨areaIndex (1,5,8),true,(129887/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[734, 89, 767, 770, 99, 84, 68],⟨areaIndex (0,7,9),true,(156631/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[735, 90, 768, 771, 102, 114, 104],⟨areaIndex (1,2,7),true,(96593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[736, 91, 769, 772, 121, 68],⟨areaIndex (1,3,7),true,(59771/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[737, 92, 770, 773, 747, 96],⟨areaIndex (1,4,7),false,(53353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,8, false⟩,[738, 93, 771, 774, 116, 784, 15],⟨areaIndex (1,7,8),false,(47287/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[739, 94, 772, 775, 102, 87, 68],⟨areaIndex (1,7,9),true,(145383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[740, 95, 773, 776, 68, 67],⟨areaIndex (2,3,7),true,(42543/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[741, 96, 774, 777, 52, 67],⟨areaIndex (2,4,7),false,(76753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[742, 97, 775, 778, 55, 54],⟨areaIndex (2,5,7),false,(64187/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,8, false⟩,[743, 98, 776, 779, 19, 18, 782],⟨areaIndex (2,7,8),false,(296057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[744, 99, 777, 780, 67, 90],⟨areaIndex (3,7,9),true,(12151/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[745, 100, 778, 781, 45, 89, 771],⟨areaIndex (7,8,9),true,(143113/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(143113/1000000)⟩, ⟨areaIndex (3,7,9),true,(12151/125000)⟩, ⟨areaIndex (2,7,8),false,(296057/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(64187/125000)⟩, ⟨areaIndex (2,4,7),false,(76753/200000)⟩, ⟨areaIndex (2,3,7),true,(42543/250000)⟩,
   ⟨areaIndex (1,7,9),true,(145383/500000)⟩, ⟨areaIndex (1,7,8),false,(47287/200000)⟩, ⟨areaIndex (1,4,7),false,(53353/100000)⟩,
   ⟨areaIndex (1,3,7),true,(59771/250000)⟩, ⟨areaIndex (1,2,7),true,(96593/500000)⟩, ⟨areaIndex (0,7,9),true,(156631/500000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[31, 44, 26, 782, 815, 814, 24],⟨areaIndex (0,1,7),true,(121553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[32, 45, 27, 783, 20, 46],⟨areaIndex (5,7,8),false,(126139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[33, 46, 28, 784, 20, 32],⟨areaIndex (7,8,9),false,(371513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[68, 777, 4, 785, 76, 75, 122],⟨areaIndex (2,5,7),true,(343411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[69, 778, 5, 786, 92, 21, 776],⟨areaIndex (5,7,8),true,(106043/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(106043/1000000)⟩, ⟨areaIndex (2,5,7),true,(343411/1000000)⟩, ⟨areaIndex (7,8,9),false,(371513/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(126139/500000)⟩, ⟨areaIndex (0,1,7),true,(121553/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(52009842129/250000000000)⟩, ⟨areaIndex (0,1,3),true,(79550943341/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(145433/500000)⟩, ⟨areaIndex (0,1,4),true,(117393/1000000)⟩, ⟨areaIndex (0,1,4),false,(130039/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(126593/500000)⟩, ⟨areaIndex (0,1,7),true,(121553/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(250739/1000000)⟩, ⟨areaIndex (0,1,8),true,(20491/200000)⟩, ⟨areaIndex (0,1,8),false,(4067/25000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(161237/500000)⟩, ⟨areaIndex (0,2,3),true,(129924914463/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(330127/500000)⟩, ⟨areaIndex (0,2,4),true,(367609/1000000)⟩, ⟨areaIndex (0,2,4),false,(101936305357/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(58433/250000)⟩, ⟨areaIndex (0,2,5),false,(673081969431/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(33357/125000)⟩,
   ⟨areaIndex (0,2,7),false,(642877/1000000)⟩, ⟨areaIndex (0,2,8),true,(152483/1000000)⟩, ⟨areaIndex (0,2,8),false,(438477/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(97037/1000000)⟩, ⟨areaIndex (0,2,9),false,(507666734269/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(354567/500000)⟩,
   ⟨areaIndex (0,3,4),false,(420449056659/500000000000)⟩, ⟨areaIndex (0,3,5),true,(471717/1000000)⟩, ⟨areaIndex (0,3,5),false,(780891/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(217431/1000000)⟩, ⟨areaIndex (0,3,7),false,(195563/500000)⟩, ⟨areaIndex (0,3,8),true,(23863/125000)⟩,
   ⟨areaIndex (0,3,8),false,(355309/1000000)⟩, ⟨areaIndex (0,3,9),true,(20027/100000)⟩, ⟨areaIndex (0,3,9),false,(333683/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(76207933581/200000000000)⟩, ⟨areaIndex (0,4,7),true,(356773/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(514103/1000000)⟩, ⟨areaIndex (0,4,8),true,(61063/500000)⟩, ⟨areaIndex (0,4,8),false,(8733/31250)⟩,
   ⟨areaIndex (0,4,9),true,(59339/100000)⟩, ⟨areaIndex (0,4,9),false,(875747047119/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(333827/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(14087/25000)⟩, ⟨areaIndex (0,5,8),true,(2109/15625)⟩, ⟨areaIndex (0,5,8),false,(182291/500000)⟩,
   ⟨areaIndex (0,5,9),true,(420803/1000000)⟩, ⟨areaIndex (0,5,9),false,(780891/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(88561/500000)⟩, ⟨areaIndex (0,7,9),true,(156631/500000)⟩, ⟨areaIndex (0,7,9),false,(344511/500000)⟩,
   ⟨areaIndex (0,8,9),true,(96437/500000)⟩, ⟨areaIndex (0,8,9),false,(469213/1000000)⟩, ⟨areaIndex (1,2,3),true,(6961/50000)⟩,
   ⟨areaIndex (1,2,3),false,(139757/250000)⟩, ⟨areaIndex (1,2,4),true,(5449/15625)⟩, ⟨areaIndex (1,2,4),false,(186137/250000)⟩,
   ⟨areaIndex (1,2,5),true,(222791/1000000)⟩, ⟨areaIndex (1,2,5),false,(33694333603/50000000000)⟩, ⟨areaIndex (1,2,7),true,(96593/500000)⟩,
   ⟨areaIndex (1,2,7),false,(590733/1000000)⟩, ⟨areaIndex (1,2,8),true,(162977/1000000)⟩, ⟨areaIndex (1,2,8),false,(429427/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(50650297481/125000000000)⟩, ⟨areaIndex (1,3,4),true,(369961/500000)⟩,
   ⟨areaIndex (1,3,4),false,(882607/1000000)⟩, ⟨areaIndex (1,3,5),true,(558521/1000000)⟩, ⟨areaIndex (1,3,5),false,(222954228139/250000000000)⟩,
   ⟨areaIndex (1,3,7),true,(59771/250000)⟩, ⟨areaIndex (1,3,7),false,(431071/1000000)⟩, ⟨areaIndex (1,3,8),true,(283151/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(219613/500000)⟩, ⟨areaIndex (1,3,9),true,(155363/1000000)⟩, ⟨areaIndex (1,3,9),false,(294510951581/500000000000)⟩,
   ⟨areaIndex (1,4,5),true,(65297/500000)⟩, ⟨areaIndex (1,4,5),false,(94678232683/200000000000)⟩, ⟨areaIndex (1,4,7),true,(44817/125000)⟩,
   ⟨areaIndex (1,4,7),false,(53353/100000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(9963/40000)⟩,
   ⟨areaIndex (1,4,9),true,(584951/1000000)⟩, ⟨areaIndex (1,4,9),false,(882607/1000000)⟩, ⟨areaIndex (1,5,7),true,(359421/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(650561/1000000)⟩, ⟨areaIndex (1,5,8),true,(129887/1000000)⟩, ⟨areaIndex (1,5,8),false,(96619/250000)⟩,
   ⟨areaIndex (1,5,9),true,(461139/1000000)⟩, ⟨areaIndex (1,5,9),false,(862731505483/1000000000000)⟩, ⟨areaIndex (1,7,8),true,(123889/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(47287/200000)⟩, ⟨areaIndex (1,7,9),true,(145383/500000)⟩, ⟨areaIndex (1,7,9),false,(335173/500000)⟩,
   ⟨areaIndex (1,8,9),true,(47701/200000)⟩, ⟨areaIndex (1,8,9),false,(125323/250000)⟩, ⟨areaIndex (2,3,4),true,(110451/250000)⟩,
   ⟨areaIndex (2,3,4),false,(696063/1000000)⟩, ⟨areaIndex (2,3,5),true,(241193/500000)⟩, ⟨areaIndex (2,3,5),false,(325067/500000)⟩,
   ⟨areaIndex (2,3,7),true,(42543/250000)⟩, ⟨areaIndex (2,3,7),false,(19839/50000)⟩, ⟨areaIndex (2,3,8),true,(30491/125000)⟩,
   ⟨areaIndex (2,3,8),false,(329/800)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(181423780783/500000000000)⟩,
   ⟨areaIndex (2,4,5),true,(303937/1000000)⟩, ⟨areaIndex (2,4,5),false,(139549/250000)⟩, ⟨areaIndex (2,4,7),true,(44699/250000)⟩,
   ⟨areaIndex (2,4,7),false,(76753/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(57979/200000)⟩,
   ⟨areaIndex (2,4,9),true,(291143/1000000)⟩, ⟨areaIndex (2,4,9),false,(696063/1000000)⟩, ⟨areaIndex (2,5,7),true,(343411/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(64187/125000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(130161/500000)⟩,
   ⟨areaIndex (2,5,9),true,(365407/1000000)⟩, ⟨areaIndex (2,5,9),false,(624503/1000000)⟩, ⟨areaIndex (2,7,8),true,(140277/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(296057/1000000)⟩, ⟨areaIndex (2,7,9),true,(909/5000)⟩, ⟨areaIndex (2,7,9),false,(93726680721/200000000000)⟩,
   ⟨areaIndex (2,8,9),true,(5609/31250)⟩, ⟨areaIndex (2,8,9),false,(409733/1000000)⟩, ⟨areaIndex (3,4,5),true,(174933/500000)⟩,
   ⟨areaIndex (3,4,5),false,(1262685663/2500000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(248209/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(350783/1000000)⟩, ⟨areaIndex (3,4,8),false,(63307/125000)⟩, ⟨areaIndex (3,4,9),true,(28307/100000)⟩,
   ⟨areaIndex (3,4,9),false,(113047/200000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(36551/200000)⟩,
   ⟨areaIndex (3,5,8),true,(36471/250000)⟩, ⟨areaIndex (3,5,8),false,(156603/500000)⟩, ⟨areaIndex (3,5,9),true,(244861/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(525513/1000000)⟩, ⟨areaIndex (3,7,8),true,(2187/20000)⟩, ⟨areaIndex (3,7,8),false,(210637/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12151/125000)⟩, ⟨areaIndex (3,7,9),false,(171653/500000)⟩, ⟨areaIndex (3,8,9),true,(3183/20000)⟩,
   ⟨areaIndex (3,8,9),false,(5173/12500)⟩, ⟨areaIndex (4,5,7),true,(81933/500000)⟩, ⟨areaIndex (4,5,7),false,(12763/40000)⟩,
   ⟨areaIndex (4,5,8),true,(14781/125000)⟩, ⟨areaIndex (4,5,8),false,(297391/1000000)⟩, ⟨areaIndex (4,5,9),true,(4846/15625)⟩,
   ⟨areaIndex (4,5,9),false,(592309/1000000)⟩, ⟨areaIndex (4,7,8),true,(141917/1000000)⟩, ⟨areaIndex (4,7,8),false,(7287/25000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(145489/500000)⟩, ⟨areaIndex (4,8,9),true,(124303/500000)⟩,
   ⟨areaIndex (4,8,9),false,(47663/100000)⟩, ⟨areaIndex (5,7,8),true,(106043/1000000)⟩, ⟨areaIndex (5,7,8),false,(126139/500000)⟩,
   ⟨areaIndex (5,7,9),true,(217013/1000000)⟩, ⟨areaIndex (5,7,9),false,(447193/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(33229/125000)⟩, ⟨areaIndex (7,8,9),true,(143113/1000000)⟩, ⟨areaIndex (7,8,9),false,(371513/1000000)⟩]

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hsub : exported.all (state62.contains) = true := by decide +kernel
  intro e he
  exact hb63 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage1
