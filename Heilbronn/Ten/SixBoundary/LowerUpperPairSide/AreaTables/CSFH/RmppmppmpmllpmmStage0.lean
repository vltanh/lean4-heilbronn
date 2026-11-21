module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12087/100000),(207043/1000000)), ((13223/125000),(401789/1000000)), ((98677/125000),(175041/200000)), ((122473/200000),(906027/1000000)), ((98677/125000),(175041/200000)), ((913827/1000000),(1)), ((127039/1000000),(449029/1000000)), ((354739/1000000),(678173/1000000)), ((233743/500000),(156441/200000)), ((240559/1000000),(18069/31250)), ((53951/250000),(679461/2000000)), ((738661/1000000),(88673/100000)), ((116181/125000),(1)), ((32171/200000),(218603/500000))]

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (3,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(286882106517/500000000000)⟩, ⟨areaIndex (4,5,9),false,(37258892963/50000000000)⟩, ⟨areaIndex (4,5,6),false,(112947130701/200000000000)⟩,
   ⟨areaIndex (3,5,9),false,(93975247887/125000000000)⟩, ⟨areaIndex (2,5,9),false,(34732588231/62500000000)⟩, ⟨areaIndex (2,5,8),false,(578128196543/2000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(26323/125000)⟩, ⟨areaIndex (2,4,8),false,(659401/1000000)⟩, ⟨areaIndex (2,4,5),false,(175041/200000)⟩,
   ⟨areaIndex (2,3,9),false,(4903790639/31250000000)⟩, ⟨areaIndex (2,3,5),false,(115727026279/125000000000)⟩, ⟨areaIndex (1,5,9),false,(58779087469/62500000000)⟩,
   ⟨areaIndex (1,5,8),false,(4096854329/12500000000)⟩, ⟨areaIndex (1,4,9),false,(9803129683/12500000000)⟩, ⟨areaIndex (1,4,5),false,(175041/200000)⟩,
   ⟨areaIndex (1,3,9),false,(20823272661/31250000000)⟩, ⟨areaIndex (1,3,5),false,(123757395021/125000000000)⟩, ⟨areaIndex (1,2,4),false,(769421/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(37861553853/50000000000)⟩, ⟨areaIndex (0,5,9),false,(87913/100000)⟩,
   ⟨areaIndex (0,5,8),false,(59733454893/200000000000)⟩, ⟨areaIndex (0,4,9),false,(21189130031/25000000000)⟩, ⟨areaIndex (0,4,5),false,(15388379433/20000000000)⟩,
   ⟨areaIndex (0,3,9),false,(186293/250000)⟩, ⟨areaIndex (0,3,5),false,(87913/100000)⟩, ⟨areaIndex (0,2,9),false,(81696561683/200000000000)⟩,
   ⟨areaIndex (0,2,5),false,(15388379433/20000000000)⟩, ⟨areaIndex (0,2,4),false,(175041/200000)⟩, ⟨areaIndex (0,2,3),false,(20469932293/25000000000)⟩,
   ⟨areaIndex (0,1,5),false,(35322476357/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(268941725927/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(899371/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(98677/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(6721392667/16000000000)⟩, ⟨areaIndex (2,3,4),true,(24959/200000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(45656586229/62500000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(897121278441/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(396351442241/500000000000)⟩, ⟨areaIndex (1,3,4),true,(21160415221/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(354224018529/1000000000000)⟩, ⟨areaIndex (1,2,4),true,(387627/1000000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(535572489321/1000000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(22087/31250)⟩,
   ⟨areaIndex (0,2,9),true,(3597679463/25000000000)⟩, ⟨areaIndex (0,2,8),true,(23217423133/50000000000)⟩, ⟨areaIndex (0,2,5),true,(2179478899/3906250000)⟩,
   ⟨areaIndex (0,2,4),true,(98677/125000)⟩, ⟨areaIndex (0,1,9),true,(116572153/1000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1177591249/6250000000)⟩,
   ⟨areaIndex (0,1,3),true,(4321557677/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (286882106517/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (37258892963/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (112947130701/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (93975247887/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (34732588231/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (578128196543/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26323/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (659401/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (175041/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (4903790639/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (115727026279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (58779087469/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (4096854329/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (9803129683/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (175041/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (20823272661/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123757395021/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (769421/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (37861553853/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (87913/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (59733454893/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (21189130031/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (15388379433/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (186293/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (87913/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (81696561683/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (15388379433/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (175041/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (20469932293/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (35322476357/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (268941725927/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (899371/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (98677/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (6721392667/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (24959/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (45656586229/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (897121278441/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (396351442241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21160415221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (354224018529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (387627/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (535572489321/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (22087/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (3597679463/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (23217423133/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (2179478899/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (98677/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (116572153/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1177591249/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (4321557677/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (4,5,9) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 1 3 5 6

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 6 1 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 6 1 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 2 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 5 6 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 1 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 9 0 1 4 6

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 6 7 0 1 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 2 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 2 3 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 0 4 5 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 1 4 5 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,6,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,6,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (5,6,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,5,7) 6

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,5,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,6,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,3,5,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,4,6,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 4 1 5 6 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 4 5 6 7 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 9 0 4 6 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 6 7 0 2 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,1,2,5)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,4,6)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,2,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,3,5,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (3,6,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (4,5,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (4,6,7,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (0,4,5) 6

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨6,0,1,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 7 2 3 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 8 2 3 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 5 9 0 1 3 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,4,5,6)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,3,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 4 1 2 5 6

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 2 7 0 3 4 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,5,7,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,5,9) 6

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (1,5,9) 6

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,2,5,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (4,6,9) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨9,4,5,6,7⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,3,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,3,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (1,5,6,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 37, 33],⟨areaIndex (4,5,9),true,(454941/1000000)⟩⟩, .regular ⟨.polynomial 1,[73, 70, 72, 71, 24],⟨areaIndex (0,6,9),true,(74309/500000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 59, 62, 61, 18],⟨areaIndex (1,4,9),true,(324519/1000000)⟩⟩, .regular ⟨.polynomial 3,[81, 52, 79, 55, 10],⟨areaIndex (0,2,7),true,(176827/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 52, 58, 56, 10],⟨areaIndex (2,3,7),true,(12023/125000)⟩⟩, .regular ⟨.polynomial 5,[83, 51, 78, 61, 13],⟨areaIndex (0,3,4),true,(182841/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[88, 45, 79, 64, 20],⟨areaIndex (0,5,6),true,(103391/1000000)⟩⟩, .regular ⟨.polynomial 7,[81, 40, 76, 48, 10],⟨areaIndex (0,5,8),true,(1083/6250)⟩⟩,
   .regular ⟨.polynomial 7,[82, 41, 77, 49, 29],⟨areaIndex (3,5,9),true,(21809/50000)⟩⟩, .regular ⟨.polynomial 8,[72, 42, 66, 50, 12],⟨areaIndex (1,5,8),true,(183909/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[63, 43, 60, 48, 11],⟨areaIndex (2,5,8),true,(6667/50000)⟩⟩, .regular ⟨.polynomial 10,[62, 46, 60, 49, 16],⟨areaIndex (4,7,8),true,(174597/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(174597/1000000)⟩, ⟨areaIndex (2,5,8),true,(6667/50000)⟩, ⟨areaIndex (1,5,8),true,(183909/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(21809/50000)⟩, ⟨areaIndex (0,5,8),true,(1083/6250)⟩, ⟨areaIndex (0,5,6),true,(103391/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(182841/1000000)⟩, ⟨areaIndex (2,3,7),true,(12023/125000)⟩, ⟨areaIndex (0,2,7),true,(176827/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(324519/1000000)⟩, ⟨areaIndex (0,6,9),true,(74309/500000)⟩, ⟨areaIndex (4,5,9),true,(454941/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[81, 44, 10, 46, 12],⟨areaIndex (0,7,9),true,(136577/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 45, 53, 47, 13],⟨areaIndex (3,7,9),true,(115921/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[77, 86, 56, 97, 72, 8, 37],⟨areaIndex (1,3,6),true,(37247/200000)⟩⟩, .regular ⟨.polynomial 14,[79, 8, 61, 96, 78, 87, 29],⟨areaIndex (0,3,6),true,(114113/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 97, 73, 88, 13, 9, 30],⟨areaIndex (0,6,9),true,(160423/1000000)⟩⟩, .regular ⟨.polynomial 16,[52, 92, 66, 86, 6, 4, 36],⟨areaIndex (2,5,7),true,(63479/500000)⟩⟩,
   .regular ⟨.polynomial 17,[50, 81, 52, 3, 54, 80, 33],⟨areaIndex (5,6,7),true,(175567/1000000)⟩⟩, .regular ⟨.polynomial 18,[103, 71, 81, 97, 99, 75, 36],⟨areaIndex (0,3,7),true,(65697/500000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 2, 65, 97, 0, 73, 30],⟨areaIndex (0,4,7),true,(38631/200000)⟩⟩, .regular ⟨.polynomial 20,[85, 3, 66, 87, 83, 74, 31],⟨areaIndex (1,4,7),true,(69047/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 70, 55, 18, 91, 71, 41],⟨areaIndex (2,5,7),true,(16029/125000)⟩⟩, .regular ⟨.polynomial 22,[106, 59, 95, 80, 104, 22, 43],⟨areaIndex (1,4,6),true,(181337/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(181337/1000000)⟩, ⟨areaIndex (2,5,7),true,(16029/125000)⟩, ⟨areaIndex (1,4,7),true,(69047/500000)⟩,
   ⟨areaIndex (0,4,7),true,(38631/200000)⟩, ⟨areaIndex (0,3,7),true,(65697/500000)⟩, ⟨areaIndex (5,6,7),true,(175567/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(63479/500000)⟩, ⟨areaIndex (0,6,9),true,(160423/1000000)⟩, ⟨areaIndex (0,3,6),true,(114113/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(37247/200000)⟩, ⟨areaIndex (3,7,9),true,(115921/1000000)⟩, ⟨areaIndex (0,7,9),true,(136577/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[106, 56, 81, 92, 103, 5, 44],⟨areaIndex (1,6,7),true,(106533/1000000)⟩⟩, .regular ⟨.polynomial 24,[103, 60, 98, 74, 102, 13, 33],⟨areaIndex (0,7,8),true,(53787/200000)⟩⟩,
   .regular ⟨.polynomial 25,[82, 57, 69, 75, 80, 14, 32],⟨areaIndex (3,7,8),true,(173291/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 61, 73, 14, 100, 13, 52],⟨areaIndex (4,7,9),true,(1253/10000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 60, 21, 0, 100, 62, 30],⟨areaIndex (0,7,9),true,(152541/1000000)⟩⟩, .regular ⟨.polynomial 28,[88, 61, 87, 1, 5, 63, 31],⟨areaIndex (1,7,9),true,(34159/200000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 98, 11],⟨areaIndex (0,5,7),true,(185979/500000)⟩⟩, .regular ⟨.polynomial 30,[51, 2, 65],⟨areaIndex (0,5,7),false,(633589/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 2, 4],⟨areaIndex (1,4,9),true,(434189/1000000)⟩⟩, .regular ⟨.polynomial 32,[91, 8, 14],⟨areaIndex (1,5,7),true,(3751/10000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 82, 68],⟨areaIndex (2,5,9),true,(39279/125000)⟩⟩, .regular ⟨.polynomial 34,[76, 8, 70],⟨areaIndex (3,5,7),true,(359291/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(359291/1000000)⟩, ⟨areaIndex (2,5,9),true,(39279/125000)⟩, ⟨areaIndex (1,5,7),true,(3751/10000)⟩,
   ⟨areaIndex (1,4,9),true,(434189/1000000)⟩, ⟨areaIndex (0,5,7),false,(633589/1000000)⟩, ⟨areaIndex (0,5,7),true,(185979/500000)⟩,
   ⟨areaIndex (1,7,9),true,(34159/200000)⟩, ⟨areaIndex (0,7,9),true,(152541/1000000)⟩, ⟨areaIndex (4,7,9),true,(1253/10000)⟩,
   ⟨areaIndex (3,7,8),true,(173291/1000000)⟩, ⟨areaIndex (0,7,8),true,(53787/200000)⟩, ⟨areaIndex (1,6,7),true,(106533/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[74, 24, 71],⟨areaIndex (4,5,7),true,(360597/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 71, 69],⟨areaIndex (5,6,9),true,(361567/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[111],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 38,[85],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[63, 79, 33, 112, 118, 1],⟨areaIndex (0,2,6),true,(94981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[64, 80, 34, 113, 126, 108, 107],⟨areaIndex (1,2,6),true,(41041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[65, 81, 35, 114, 126, 106, 105],⟨areaIndex (1,3,6),true,(122967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[66, 82, 36, 115, 123, 21, 9],⟨areaIndex (1,6,7),true,(133157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,9, false⟩,[67, 83, 37, 116, 123, 11, 101],⟨areaIndex (1,6,9),true,(114523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[67, 17, 16, 24, 130, 112, 110],⟨areaIndex (1,2,7),true,(5841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,2,4, false⟩,[14, 27, 114, 39, 124, 99, 98],⟨areaIndex (2,4,6),true,(194099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[67, 9, 30, 40, 41, 93, 90],⟨areaIndex (3,4,6),true,(129949/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(129949/1000000)⟩, ⟨areaIndex (2,4,6),true,(194099/500000)⟩, ⟨areaIndex (1,2,7),true,(5841/40000)⟩,
   ⟨areaIndex (1,6,9),true,(114523/500000)⟩, ⟨areaIndex (1,6,7),true,(133157/1000000)⟩, ⟨areaIndex (1,3,6),true,(122967/500000)⟩,
   ⟨areaIndex (1,2,6),true,(41041/250000)⟩, ⟨areaIndex (0,2,6),true,(94981/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (5,6,9),true,(361567/1000000)⟩, ⟨areaIndex (4,5,7),true,(360597/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,3,5, false⟩,[68, 10, 31, 41, 122, 39],⟨areaIndex (3,5,6),true,(170991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[69, 11, 32, 42, 122, 48],⟨areaIndex (4,5,6),true,(33893/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[70, 84, 21, 19, 121, 49],⟨areaIndex (4,7,9),true,(67797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[70, 82, 22, 25, 45, 95, 94],⟨areaIndex (3,4,7),true,(104033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[70, 47, 114, 6, 135, 130, 46],⟨areaIndex (0,4,7),true,(132449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[71, 48, 115, 7, 134, 12, 37],⟨areaIndex (0,6,7),true,(22087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[72, 49, 116, 8, 30, 7, 6],⟨areaIndex (4,6,7),true,(171677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,4,9, false⟩,[71, 6, 113, 12, 68, 98, 56],⟨areaIndex (4,6,9),false,(346071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[72, 97, 46, 117, 141, 85, 83],⟨areaIndex (0,2,8),false,(355389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[71, 7, 115, 33, 139, 130],⟨areaIndex (0,5,6),true,(109759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[72, 8, 116, 34, 120, 6, 22],⟨areaIndex (3,6,7),true,(74673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[70, 21, 14, 117, 144, 86, 85],⟨areaIndex (0,2,6),false,(201083/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,6),false,(201083/500000)⟩, ⟨areaIndex (3,6,7),true,(74673/500000)⟩, ⟨areaIndex (0,5,6),true,(109759/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(355389/500000)⟩, ⟨areaIndex (4,6,9),false,(346071/500000)⟩, ⟨areaIndex (4,6,7),true,(171677/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(22087/200000)⟩, ⟨areaIndex (0,4,7),true,(132449/500000)⟩, ⟨areaIndex (3,4,7),true,(104033/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(67797/500000)⟩, ⟨areaIndex (4,5,6),true,(33893/100000)⟩, ⟨areaIndex (3,5,6),true,(170991/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[20, 101, 49, 115, 116, 68],⟨areaIndex (2,4,8),false,(638453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 102, 50, 116, 114, 107],⟨areaIndex (4,5,8),true,(18923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[70, 25, 39, 114, 116, 105, 53],⟨areaIndex (3,7,9),true,(64733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[71, 1, 52, 114, 117, 106, 54],⟨areaIndex (3,8,9),true,(269327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 52, 113, 116, 117, 53],⟨areaIndex (2,5,7),true,(33603/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[68, 98, 1, 106, 89, 85],⟨areaIndex (0,8,9),false,(753809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[67, 99, 103, 4, 119, 31],⟨areaIndex (2,5,8),true,(69209/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,1, false⟩,[11, 99, 16, 12, 150, 148, 146],⟨areaIndex (0,1,7),true,(111667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[68, 100, 102, 49, 29, 27, 143],⟨areaIndex (0,2,7),true,(48107/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[69, 101, 103, 50, 135, 27, 134],⟨areaIndex (1,2,7),true,(47/320)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[70, 102, 104, 51, 72, 71],⟨areaIndex (4,5,7),false,(595147/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 103],⟨areaIndex (0,5,9),true,(142057/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(142057/200000)⟩, ⟨areaIndex (4,5,7),false,(595147/1000000)⟩, ⟨areaIndex (1,2,7),true,(47/320)⟩,
   ⟨areaIndex (0,2,7),true,(48107/200000)⟩, ⟨areaIndex (0,1,7),true,(111667/1000000)⟩, ⟨areaIndex (2,5,8),true,(69209/500000)⟩,
   ⟨areaIndex (0,8,9),false,(753809/1000000)⟩, ⟨areaIndex (2,5,7),true,(33603/250000)⟩, ⟨areaIndex (3,8,9),true,(269327/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64733/500000)⟩, ⟨areaIndex (4,5,8),true,(18923/200000)⟩, ⟨areaIndex (2,4,8),false,(638453/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[28, 104],⟨areaIndex (1,5,9),true,(733007/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 44, 22],⟨areaIndex (0,4,9),true,(553033/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[52, 44, 23],⟨areaIndex (1,4,9),true,(444483/1000000)⟩⟩, .regular ⟨.polynomial 43,[133, 31, 56],⟨areaIndex (1,5,7),true,(100431/250000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 124, 110],⟨areaIndex (2,5,9),true,(80103/250000)⟩⟩, .regular ⟨.polynomial 45,[118, 13, 110],⟨areaIndex (3,5,9),true,(455327/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 15, 110],⟨areaIndex (3,6,9),true,(92953/250000)⟩⟩, .regular ⟨.polynomial 0,[17, 116, 112],⟨areaIndex (4,5,9),true,(114139/250000)⟩⟩,
   .regular ⟨.polynomial 47,[165, 152, 161, 158, 20],⟨areaIndex (0,1,4),true,(25507/125000)⟩⟩, .regular ⟨.polynomial 48,[159, 23, 42, 153, 104],⟨areaIndex (0,2,6),true,(39299/200000)⟩⟩,
   .regular ⟨.polynomial 49,[144, 72, 143, 6, 98],⟨areaIndex (1,7,8),true,(99641/500000)⟩⟩, .regular ⟨.polynomial 50,[168, 136, 44, 150, 111],⟨areaIndex (1,2,5),true,(78251/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(78251/200000)⟩, ⟨areaIndex (1,7,8),true,(99641/500000)⟩, ⟨areaIndex (0,2,6),true,(39299/200000)⟩,
   ⟨areaIndex (0,1,4),true,(25507/125000)⟩, ⟨areaIndex (4,5,9),true,(114139/250000)⟩, ⟨areaIndex (3,6,9),true,(92953/250000)⟩,
   ⟨areaIndex (3,5,9),true,(455327/1000000)⟩, ⟨areaIndex (2,5,9),true,(80103/250000)⟩, ⟨areaIndex (1,5,7),true,(100431/250000)⟩,
   ⟨areaIndex (1,4,9),true,(444483/1000000)⟩, ⟨areaIndex (0,4,9),true,(553033/1000000)⟩, ⟨areaIndex (1,5,9),true,(733007/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[45, 133, 15, 17, 27],⟨areaIndex (2,5,7),true,(68823/500000)⟩⟩, .regular ⟨.polynomial 52,[141, 8, 139, 138, 45],⟨areaIndex (2,4,9),true,(125029/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[47, 24, 159, 19, 94],⟨areaIndex (0,5,8),true,(36957/200000)⟩⟩, .regular ⟨.polynomial 53,[108, 95, 48, 25, 160],⟨areaIndex (2,5,8),false,(56407/200000)⟩⟩,
   .regular ⟨.polynomial 54,[49, 123, 1, 3, 56],⟨areaIndex (2,5,8),true,(142011/1000000)⟩⟩, .regular ⟨.polynomial 55,[162, 51, 31, 9, 109],⟨areaIndex (4,5,6),true,(342427/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[143, 131, 1, 136, 50],⟨areaIndex (4,5,8),true,(5969/62500)⟩⟩, .regular ⟨.polynomial 57,[144, 126, 6, 0, 20],⟨areaIndex (2,5,8),true,(29089/200000)⟩⟩,
   .regular ⟨.polynomial 58,[153, 127, 9, 133, 104],⟨areaIndex (3,7,8),true,(45957/250000)⟩⟩, .regular ⟨.polynomial 10,[144, 128, 142, 2, 5],⟨areaIndex (4,7,8),true,(89887/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 126, 15, 128, 94],⟨areaIndex (3,7,9),true,(33517/250000)⟩⟩, .regular ⟨.polynomial 59,[153, 21, 57, 14, 22, 167, 118],⟨areaIndex (1,6,9),true,(125667/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(125667/500000)⟩, ⟨areaIndex (3,7,9),true,(33517/250000)⟩, ⟨areaIndex (4,7,8),true,(89887/500000)⟩,
   ⟨areaIndex (3,7,8),true,(45957/250000)⟩, ⟨areaIndex (2,5,8),true,(29089/200000)⟩, ⟨areaIndex (4,5,8),true,(5969/62500)⟩,
   ⟨areaIndex (4,5,6),true,(342427/1000000)⟩, ⟨areaIndex (2,5,8),true,(142011/1000000)⟩, ⟨areaIndex (2,5,8),false,(56407/200000)⟩,
   ⟨areaIndex (0,5,8),true,(36957/200000)⟩, ⟨areaIndex (2,4,9),true,(125029/1000000)⟩, ⟨areaIndex (2,5,7),true,(68823/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[128, 169, 130, 168, 58, 43, 118],⟨areaIndex (5,6,7),true,(99679/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 178, 24, 169, 22, 39, 111],⟨areaIndex (0,6,9),true,(91073/500000)⟩⟩,
   .regular ⟨.polynomial 20,[162, 13, 46, 14, 160, 151, 58],⟨areaIndex (1,4,7),true,(15151/100000)⟩⟩, .regular ⟨.polynomial 21,[12, 147, 132, 30, 27, 148, 33],⟨areaIndex (2,5,7),true,(140103/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 62, 172, 27, 181, 20, 120],⟨areaIndex (1,4,6),true,(209763/1000000)⟩⟩, .regular ⟨.polynomial 61,[173, 135, 47, 21, 48, 63, 121],⟨areaIndex (4,6,7),true,(22017/125000)⟩⟩,
   .regular ⟨.polynomial 62,[63, 134, 25, 48, 177, 5, 122],⟨areaIndex (2,6,7),true,(73149/500000)⟩⟩, .regular ⟨.polynomial 24,[181, 138, 176, 152, 64, 9, 111],⟨areaIndex (0,7,8),true,(150091/500000)⟩⟩,
   .regular ⟨.polynomial 26,[98, 138, 150, 75, 177, 9, 129],⟨areaIndex (4,7,9),true,(70657/500000)⟩⟩, .regular ⟨.polynomial 27,[178, 137, 47, 0, 177, 139, 107],⟨areaIndex (0,7,9),true,(157067/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[165, 138, 164, 1, 5, 140, 108],⟨areaIndex (1,7,9),true,(178113/1000000)⟩⟩, .regular ⟨.polynomial 63,[192, 137, 68],⟨areaIndex (1,2,5),true,(17351/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(17351/40000)⟩, ⟨areaIndex (1,7,9),true,(178113/1000000)⟩, ⟨areaIndex (0,7,9),true,(157067/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(70657/500000)⟩, ⟨areaIndex (0,7,8),true,(150091/500000)⟩, ⟨areaIndex (2,6,7),true,(73149/500000)⟩,
   ⟨areaIndex (4,6,7),true,(22017/125000)⟩, ⟨areaIndex (1,4,6),true,(209763/1000000)⟩, ⟨areaIndex (2,5,7),true,(140103/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(15151/100000)⟩, ⟨areaIndex (0,6,9),true,(91073/500000)⟩, ⟨areaIndex (5,6,7),true,(99679/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 64,[186, 48, 180],⟨areaIndex (2,4,6),true,(1921/4000)⟩⟩, .regular ⟨.polynomial 29,[51, 55, 12],⟨areaIndex (0,5,7),true,(13111/31250)⟩⟩,
   .regular ⟨.polynomial 65,[40, 11, 162],⟨areaIndex (1,2,4),true,(78277/200000)⟩⟩, .regular ⟨.polynomial 32,[169, 67, 14],⟨areaIndex (1,5,7),true,(85103/200000)⟩⟩,
   .regular ⟨.polynomial 66,[72, 121, 35],⟨areaIndex (3,5,9),false,(74351/100000)⟩⟩, .regular ⟨.polynomial 33,[13, 161, 147],⟨areaIndex (2,5,9),true,(326103/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[155, 21, 149],⟨areaIndex (3,5,7),true,(92457/250000)⟩⟩, .regular ⟨.polynomial 67,[56, 20, 147],⟨areaIndex (3,6,9),true,(188207/500000)⟩⟩,
   .regular ⟨.polynomial 68,[25, 153, 149],⟨areaIndex (4,5,9),true,(91489/200000)⟩⟩, .regular ⟨.polynomial 69,[15, 12, 149],⟨areaIndex (4,6,9),true,(8209/20000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 152, 150],⟨areaIndex (5,6,9),true,(192679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[142, 29, 61, 191, 204, 8, 11],⟨areaIndex (1,2,6),true,(88377/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(88377/500000)⟩, ⟨areaIndex (5,6,9),true,(192679/500000)⟩, ⟨areaIndex (4,6,9),true,(8209/20000)⟩,
   ⟨areaIndex (4,5,9),true,(91489/200000)⟩, ⟨areaIndex (3,6,9),true,(188207/500000)⟩, ⟨areaIndex (3,5,7),true,(92457/250000)⟩,
   ⟨areaIndex (2,5,9),true,(326103/1000000)⟩, ⟨areaIndex (3,5,9),false,(74351/100000)⟩, ⟨areaIndex (1,5,7),true,(85103/200000)⟩,
   ⟨areaIndex (1,2,4),true,(78277/200000)⟩, ⟨areaIndex (0,5,7),true,(13111/31250)⟩, ⟨areaIndex (2,4,6),true,(1921/4000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[143, 30, 62, 192, 52, 21, 8],⟨areaIndex (1,6,7),true,(31057/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[141, 2, 23, 63, 115, 167, 164],⟨areaIndex (3,4,6),true,(6619/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[142, 3, 24, 64, 195, 5],⟨areaIndex (4,5,6),true,(361319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[143, 157, 17, 13, 208, 15, 188],⟨areaIndex (1,2,7),true,(153883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[58, 155, 18, 20, 118, 168, 167],⟨areaIndex (3,4,7),true,(104083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[143, 120, 187, 1, 44, 203, 119],⟨areaIndex (0,4,7),true,(53413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[144, 121, 188, 2, 25, 17, 4],⟨areaIndex (4,6,7),true,(189721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[144, 179, 28, 3, 208, 45, 199],⟨areaIndex (0,6,7),true,(113379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,0,5, true⟩,[142, 5, 186, 27, 210, 201],⟨areaIndex (0,5,6),true,(112139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[143, 6, 187, 28, 191, 4, 14],⟨areaIndex (3,6,7),true,(6421/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[144, 7, 188, 29, 141, 13],⟨areaIndex (5,6,9),false,(566519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[142, 12, 35, 189, 216, 158, 157],⟨areaIndex (0,2,6),false,(380349/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,6),false,(380349/1000000)⟩, ⟨areaIndex (5,6,9),false,(566519/1000000)⟩, ⟨areaIndex (3,6,7),true,(6421/40000)⟩,
   ⟨areaIndex (0,5,6),true,(112139/1000000)⟩, ⟨areaIndex (0,6,7),true,(113379/1000000)⟩, ⟨areaIndex (4,6,7),true,(189721/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(53413/200000)⟩, ⟨areaIndex (3,4,7),true,(104083/1000000)⟩, ⟨areaIndex (1,2,7),true,(153883/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(361319/1000000)⟩, ⟨areaIndex (3,4,6),true,(6619/50000)⟩, ⟨areaIndex (1,6,7),true,(31057/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[143, 13, 36, 190, 143],⟨areaIndex (1,6,9),false,(115527/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[144, 14, 37, 191, 150, 141, 47],⟨areaIndex (2,4,6),false,(14659/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[94, 175, 42, 189, 187, 180],⟨areaIndex (4,5,8),true,(5991/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[143, 0, 43, 186, 189, 178, 57],⟨areaIndex (3,8,9),true,(55833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 9, 33, 188, 221, 55, 217],⟨areaIndex (0,1,7),true,(57583/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[24, 170, 1, 178, 161, 157],⟨areaIndex (0,8,9),false,(752411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[25, 171, 2, 179, 201, 65],⟨areaIndex (1,5,8),true,(190839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[68, 174, 45, 4, 192, 39],⟨areaIndex (2,5,8),true,(72961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[9, 172, 174, 43, 101, 58, 215],⟨areaIndex (0,2,7),true,(242843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[10, 173, 175, 44, 33, 21, 206],⟨areaIndex (1,2,7),true,(16269/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[11, 174, 176, 45, 64, 26],⟨areaIndex (3,7,9),true,(68269/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[12, 175, 177, 46, 145, 144],⟨areaIndex (4,5,7),false,(148307/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(148307/250000)⟩, ⟨areaIndex (3,7,9),true,(68269/500000)⟩, ⟨areaIndex (1,2,7),true,(16269/100000)⟩,
   ⟨areaIndex (0,2,7),true,(242843/1000000)⟩, ⟨areaIndex (2,5,8),true,(72961/500000)⟩, ⟨areaIndex (1,5,8),true,(190839/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(752411/1000000)⟩, ⟨areaIndex (0,1,7),true,(57583/500000)⟩, ⟨areaIndex (3,8,9),true,(55833/200000)⟩,
   ⟨areaIndex (4,5,8),true,(5991/62500)⟩, ⟨areaIndex (2,4,6),false,(14659/20000)⟩, ⟨areaIndex (1,6,9),false,(115527/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[13, 176, 178, 47, 27, 26],⟨areaIndex (4,7,9),true,(71237/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 177],⟨areaIndex (0,5,9),true,(713229/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 178],⟨areaIndex (1,5,9),true,(151027/200000)⟩⟩, .regular ⟨.polynomial 70,[170, 219, 18],⟨areaIndex (4,5,6),false,(14107/25000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 42, 3],⟨areaIndex (0,4,9),true,(283303/500000)⟩⟩, .regular ⟨.polynomial 42,[50, 42, 4],⟨areaIndex (1,4,9),true,(472097/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[208, 29, 53],⟨areaIndex (1,5,7),true,(447643/1000000)⟩⟩, .regular ⟨.polynomial 45,[192, 15, 184],⟨areaIndex (3,5,9),true,(93033/200000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 9, 184],⟨areaIndex (3,6,9),true,(390063/1000000)⟩⟩, .regular ⟨.polynomial 0,[18, 190, 186],⟨areaIndex (4,5,9),true,(457797/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[239, 226, 235, 232, 22],⟨areaIndex (0,1,4),true,(215761/1000000)⟩⟩, .regular ⟨.polynomial 49,[217, 16, 216, 4, 171],⟨areaIndex (1,7,8),true,(220737/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(220737/1000000)⟩, ⟨areaIndex (0,1,4),true,(215761/1000000)⟩, ⟨areaIndex (4,5,9),true,(457797/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(390063/1000000)⟩, ⟨areaIndex (3,5,9),true,(93033/200000)⟩, ⟨areaIndex (1,5,7),true,(447643/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(472097/1000000)⟩, ⟨areaIndex (0,4,9),true,(283303/500000)⟩, ⟨areaIndex (4,5,6),false,(14107/25000)⟩,
   ⟨areaIndex (1,5,9),true,(151027/200000)⟩, ⟨areaIndex (0,5,9),true,(713229/1000000)⟩, ⟨areaIndex (4,7,9),true,(71237/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[117, 205, 15, 16, 99],⟨areaIndex (2,5,7),true,(7033/50000)⟩⟩, .regular ⟨.polynomial 52,[213, 43, 211, 210, 117],⟨areaIndex (2,4,9),true,(31453/250000)⟩⟩,
   .regular ⟨.polynomial 53,[119, 23, 231, 18, 166],⟨areaIndex (0,5,8),true,(191719/1000000)⟩⟩, .regular ⟨.polynomial 53,[180, 167, 120, 24, 232],⟨areaIndex (2,5,8),false,(140397/500000)⟩⟩,
   .regular ⟨.polynomial 55,[233, 41, 31, 6, 180],⟨areaIndex (4,5,6),true,(362603/1000000)⟩⟩, .regular ⟨.polynomial 56,[214, 202, 21, 207, 121],⟨areaIndex (4,5,8),true,(19181/200000)⟩⟩,
   .regular ⟨.polynomial 57,[215, 197, 5, 0, 18],⟨areaIndex (2,5,8),true,(2289/15625)⟩⟩, .regular ⟨.polynomial 71,[244, 44, 65, 221, 30],⟨areaIndex (0,5,6),true,(114211/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[225, 199, 8, 205, 176],⟨areaIndex (3,7,8),true,(47479/250000)⟩⟩, .regular ⟨.polynomial 10,[216, 200, 214, 3, 5],⟨areaIndex (4,7,8),true,(180701/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 198, 13, 200, 35],⟨areaIndex (3,7,9),true,(70197/500000)⟩⟩, .regular ⟨.polynomial 59,[225, 18, 48, 12, 20, 239, 190],⟨areaIndex (1,6,9),true,(267821/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(267821/1000000)⟩, ⟨areaIndex (3,7,9),true,(70197/500000)⟩, ⟨areaIndex (4,7,8),true,(180701/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(47479/250000)⟩, ⟨areaIndex (0,5,6),true,(114211/1000000)⟩, ⟨areaIndex (2,5,8),true,(2289/15625)⟩,
   ⟨areaIndex (4,5,8),true,(19181/200000)⟩, ⟨areaIndex (4,5,6),true,(362603/1000000)⟩, ⟨areaIndex (2,5,8),false,(140397/500000)⟩,
   ⟨areaIndex (0,5,8),true,(191719/1000000)⟩, ⟨areaIndex (2,4,9),true,(31453/250000)⟩, ⟨areaIndex (2,5,7),true,(7033/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 60,[200, 241, 202, 240, 49, 42, 190],⟨areaIndex (5,6,7),true,(207779/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 250, 22, 241, 19, 5, 183],⟨areaIndex (0,6,9),true,(95247/500000)⟩⟩,
   .regular ⟨.polynomial 72,[226, 19, 216, 28, 223, 232, 130],⟨areaIndex (1,4,7),true,(9951/62500)⟩⟩, .regular ⟨.polynomial 21,[12, 219, 204, 30, 25, 220, 33],⟨areaIndex (2,5,7),true,(14187/100000)⟩⟩,
   .regular ⟨.polynomial 73,[20, 223, 58, 216, 226, 10, 132],⟨areaIndex (4,8,9),true,(273897/1000000)⟩⟩, .regular ⟨.polynomial 74,[257, 207, 235, 27, 36, 21, 184],⟨areaIndex (0,3,7),true,(28917/200000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 55, 246, 27, 255, 20, 194],⟨areaIndex (1,4,6),true,(27861/125000)⟩⟩, .regular ⟨.polynomial 62,[136, 207, 61, 47, 250, 6, 195],⟨areaIndex (2,6,7),true,(37371/250000)⟩⟩,
   .regular ⟨.polynomial 24,[254, 211, 249, 225, 137, 10, 184],⟨areaIndex (0,7,8),true,(300917/1000000)⟩⟩, .regular ⟨.polynomial 26,[171, 211, 223, 71, 250, 10, 202],⟨areaIndex (4,7,9),true,(146787/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[251, 210, 14, 0, 250, 212, 30],⟨areaIndex (0,7,9),true,(19927/125000)⟩⟩, .regular ⟨.polynomial 28,[238, 211, 237, 1, 4, 213, 31],⟨areaIndex (1,7,9),true,(90661/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(90661/500000)⟩, ⟨areaIndex (0,7,9),true,(19927/125000)⟩, ⟨areaIndex (4,7,9),true,(146787/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(300917/1000000)⟩, ⟨areaIndex (2,6,7),true,(37371/250000)⟩, ⟨areaIndex (1,4,6),true,(27861/125000)⟩,
   ⟨areaIndex (0,3,7),true,(28917/200000)⟩, ⟨areaIndex (4,8,9),true,(273897/1000000)⟩, ⟨areaIndex (2,5,7),true,(14187/100000)⟩,
   ⟨areaIndex (1,4,7),true,(9951/62500)⟩, ⟨areaIndex (0,6,9),true,(95247/500000)⟩, ⟨areaIndex (5,6,7),true,(207779/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 64,[258, 48, 252],⟨areaIndex (2,4,6),true,(502067/1000000)⟩⟩, .regular ⟨.polynomial 65,[39, 10, 233],⟨areaIndex (1,2,4),true,(207453/500000)⟩⟩,
   .regular ⟨.polynomial 75,[196, 7, 240],⟨areaIndex (4,5,6),false,(559317/1000000)⟩⟩, .regular ⟨.polynomial 32,[241, 62, 14],⟨areaIndex (1,5,7),true,(7126/15625)⟩⟩,
   .regular ⟨.polynomial 66,[144, 193, 70],⟨areaIndex (3,5,9),false,(737819/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 233, 219],⟨areaIndex (2,5,9),true,(32787/100000)⟩⟩,
   .regular ⟨.polynomial 34,[227, 21, 221],⟨areaIndex (3,5,7),true,(93979/250000)⟩⟩, .regular ⟨.polynomial 67,[57, 20, 219],⟨areaIndex (3,6,9),true,(393919/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[26, 15, 221],⟨areaIndex (4,5,9),true,(231401/500000)⟩⟩, .regular ⟨.polynomial 69,[62, 11, 221],⟨areaIndex (4,6,9),true,(107377/250000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 224, 222],⟨areaIndex (5,6,9),true,(393779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[214, 30, 27, 263, 269, 152],⟨areaIndex (0,2,6),true,(201063/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(201063/1000000)⟩, ⟨areaIndex (5,6,9),true,(393779/1000000)⟩, ⟨areaIndex (4,6,9),true,(107377/250000)⟩,
   ⟨areaIndex (4,5,9),true,(231401/500000)⟩, ⟨areaIndex (3,6,9),true,(393919/1000000)⟩, ⟨areaIndex (3,5,7),true,(93979/250000)⟩,
   ⟨areaIndex (2,5,9),true,(32787/100000)⟩, ⟨areaIndex (3,5,9),false,(737819/1000000)⟩, ⟨areaIndex (1,5,7),true,(7126/15625)⟩,
   ⟨areaIndex (4,5,6),false,(559317/1000000)⟩, ⟨areaIndex (1,2,4),true,(207453/500000)⟩, ⟨areaIndex (2,4,6),true,(502067/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[215, 31, 28, 264, 277, 10, 84],⟨areaIndex (1,2,6),true,(45493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[216, 32, 29, 265, 56, 22, 9],⟨areaIndex (1,6,7),true,(162909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[214, 3, 24, 30, 188, 240, 237],⟨areaIndex (3,4,6),true,(133241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[215, 4, 25, 31, 268, 6],⟨areaIndex (4,5,6),true,(18549/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[58, 227, 17, 19, 190, 240, 239],⟨areaIndex (3,4,7),true,(13013/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[215, 192, 259, 55, 42, 275, 191],⟨areaIndex (0,4,7),true,(16793/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[216, 193, 260, 56, 23, 17, 3],⟨areaIndex (4,6,7),true,(19509/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[216, 251, 28, 57, 280, 7, 271],⟨areaIndex (0,6,7),true,(115361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[214, 4, 258, 25, 262, 3, 13],⟨areaIndex (3,6,7),true,(166229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[215, 5, 259, 26, 212, 12],⟨areaIndex (5,6,9),false,(275923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[213, 11, 34, 260, 287, 229, 228],⟨areaIndex (0,2,6),false,(372627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[214, 12, 35, 261, 214],⟨areaIndex (1,6,9),false,(453687/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,6,9),false,(453687/1000000)⟩, ⟨areaIndex (0,2,6),false,(372627/1000000)⟩, ⟨areaIndex (5,6,9),false,(275923/500000)⟩,
   ⟨areaIndex (3,6,7),true,(166229/1000000)⟩, ⟨areaIndex (0,6,7),true,(115361/1000000)⟩, ⟨areaIndex (4,6,7),true,(19509/100000)⟩,
   ⟨areaIndex (0,4,7),true,(16793/62500)⟩, ⟨areaIndex (3,4,7),true,(13013/125000)⟩, ⟨areaIndex (4,5,6),true,(18549/50000)⟩,
   ⟨areaIndex (3,4,6),true,(133241/1000000)⟩, ⟨areaIndex (1,6,7),true,(162909/1000000)⟩, ⟨areaIndex (1,2,6),true,(45493/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[215, 13, 36, 262, 221, 212, 46],⟨areaIndex (2,4,6),false,(29277/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[165, 246, 42, 260, 258, 251],⟨areaIndex (4,5,8),true,(23991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[214, 0, 43, 257, 260, 249, 54],⟨areaIndex (3,8,9),true,(14211/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 8, 31, 259, 292, 52, 288],⟨areaIndex (0,1,7),true,(118071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[23, 241, 1, 249, 232, 228],⟨areaIndex (0,8,9),false,(375717/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[24, 242, 2, 250, 272, 62],⟨areaIndex (1,5,8),true,(1951/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[66, 245, 44, 4, 263, 38],⟨areaIndex (2,5,8),true,(29341/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[9, 243, 245, 42, 172, 19, 286],⟨areaIndex (0,2,7),true,(246243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[10, 244, 246, 43, 104, 19, 277],⟨areaIndex (1,2,7),true,(165423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[11, 245, 247, 44, 61, 25],⟨areaIndex (3,7,9),true,(144777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[12, 246, 248, 45, 31, 215],⟨areaIndex (4,5,7),false,(23531/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[13, 247, 249, 46, 26, 25],⟨areaIndex (4,7,9),true,(18797/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(18797/125000)⟩, ⟨areaIndex (4,5,7),false,(23531/40000)⟩, ⟨areaIndex (3,7,9),true,(144777/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(165423/1000000)⟩, ⟨areaIndex (0,2,7),true,(246243/1000000)⟩, ⟨areaIndex (2,5,8),true,(29341/200000)⟩,
   ⟨areaIndex (1,5,8),true,(1951/10000)⟩, ⟨areaIndex (0,8,9),false,(375717/500000)⟩, ⟨areaIndex (0,1,7),true,(118071/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14211/50000)⟩, ⟨areaIndex (4,5,8),true,(23991/250000)⟩, ⟨areaIndex (2,4,6),false,(29277/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[16, 248],⟨areaIndex (0,5,9),true,(715211/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 249],⟨areaIndex (1,5,9),true,(762759/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[44, 39, 4],⟨areaIndex (0,3,9),true,(224389/500000)⟩⟩, .regular ⟨.polynomial 41,[21, 40, 3],⟨areaIndex (0,4,9),true,(7231/12500)⟩⟩,
   .regular ⟨.polynomial 42,[49, 40, 4],⟨areaIndex (1,4,9),true,(245457/500000)⟩⟩, .regular ⟨.polynomial 43,[279, 27, 52],⟨areaIndex (1,5,7),true,(57961/125000)⟩⟩,
   .regular ⟨.polynomial 45,[263, 15, 255],⟨areaIndex (3,5,9),true,(23511/50000)⟩⟩, .regular ⟨.polynomial 46,[22, 9, 255],⟨areaIndex (3,6,9),true,(202003/500000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 51, 257],⟨areaIndex (4,5,9),true,(462861/1000000)⟩⟩, .regular ⟨.polynomial 47,[310, 297, 306, 303, 22],⟨areaIndex (0,1,4),true,(27529/125000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 249, 187, 298, 304],⟨areaIndex (0,5,6),false,(281429/1000000)⟩⟩, .regular ⟨.polynomial 49,[289, 17, 288, 5, 243],⟨areaIndex (1,7,8),true,(228407/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(228407/1000000)⟩, ⟨areaIndex (0,5,6),false,(281429/1000000)⟩, ⟨areaIndex (0,1,4),true,(27529/125000)⟩,
   ⟨areaIndex (4,5,9),true,(462861/1000000)⟩, ⟨areaIndex (3,6,9),true,(202003/500000)⟩, ⟨areaIndex (3,5,9),true,(23511/50000)⟩,
   ⟨areaIndex (1,5,7),true,(57961/125000)⟩, ⟨areaIndex (1,4,9),true,(245457/500000)⟩, ⟨areaIndex (0,4,9),true,(7231/12500)⟩,
   ⟨areaIndex (0,3,9),true,(224389/500000)⟩, ⟨areaIndex (1,5,9),true,(762759/1000000)⟩, ⟨areaIndex (0,5,9),true,(715211/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[284, 42, 282, 281, 188],⟨areaIndex (2,4,9),true,(25211/200000)⟩⟩, .regular ⟨.polynomial 53,[190, 23, 302, 18, 237],⟨areaIndex (0,5,8),true,(96213/500000)⟩⟩,
   .regular ⟨.polynomial 53,[251, 238, 191, 24, 303],⟨areaIndex (2,5,8),false,(140343/500000)⟩⟩, .regular ⟨.polynomial 77,[192, 40, 4, 235, 251],⟨areaIndex (2,5,6),true,(132957/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[305, 41, 68, 7, 252],⟨areaIndex (4,5,6),true,(370987/1000000)⟩⟩, .regular ⟨.polynomial 56,[286, 274, 22, 279, 193],⟨areaIndex (4,5,8),true,(19197/200000)⟩⟩,
   .regular ⟨.polynomial 57,[287, 269, 62, 0, 19],⟨areaIndex (2,5,8),true,(73973/500000)⟩⟩, .regular ⟨.polynomial 71,[316, 44, 65, 293, 31],⟨areaIndex (0,5,6),true,(14971/125000)⟩⟩,
   .regular ⟨.polynomial 58,[297, 271, 8, 277, 248],⟨areaIndex (3,7,8),true,(48023/250000)⟩⟩, .regular ⟨.polynomial 10,[288, 272, 286, 3, 6],⟨areaIndex (4,7,8),true,(180797/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 270, 14, 272, 36],⟨areaIndex (3,7,9),true,(147329/1000000)⟩⟩, .regular ⟨.polynomial 78,[131, 311, 7, 13, 297, 317, 262],⟨areaIndex (1,2,6),true,(11619/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(11619/62500)⟩, ⟨areaIndex (3,7,9),true,(147329/1000000)⟩, ⟨areaIndex (4,7,8),true,(180797/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(48023/250000)⟩, ⟨areaIndex (0,5,6),true,(14971/125000)⟩, ⟨areaIndex (2,5,8),true,(73973/500000)⟩,
   ⟨areaIndex (4,5,8),true,(19197/200000)⟩, ⟨areaIndex (4,5,6),true,(370987/1000000)⟩, ⟨areaIndex (2,5,6),true,(132957/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(140343/500000)⟩, ⟨areaIndex (0,5,8),true,(96213/500000)⟩, ⟨areaIndex (2,4,9),true,(25211/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 59,[298, 20, 49, 14, 22, 312, 263],⟨areaIndex (1,6,9),true,(68707/250000)⟩⟩, .regular ⟨.polynomial 60,[273, 314, 275, 313, 50, 43, 263],⟨areaIndex (5,6,7),true,(105593/500000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 323, 24, 314, 21, 6, 256],⟨areaIndex (0,6,9),true,(98707/500000)⟩⟩, .regular ⟨.polynomial 72,[299, 21, 289, 30, 296, 305, 203],⟨areaIndex (1,4,7),true,(20213/125000)⟩⟩,
   .regular ⟨.polynomial 79,[238, 292, 287, 32, 25, 296, 266],⟨areaIndex (2,3,7),true,(24081/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 293, 278, 33, 28, 294, 36],⟨areaIndex (2,5,7),true,(17851/125000)⟩⟩,
   .regular ⟨.polynomial 73,[23, 297, 60, 290, 300, 12, 206],⟨areaIndex (4,8,9),true,(17287/62500)⟩⟩, .regular ⟨.polynomial 74,[331, 281, 309, 30, 39, 24, 258],⟨areaIndex (0,3,7),true,(36713/250000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 57, 320, 30, 329, 23, 268],⟨areaIndex (1,4,6),true,(2283/10000)⟩⟩, .regular ⟨.polynomial 62,[210, 281, 63, 49, 324, 7, 269],⟨areaIndex (2,6,7),true,(151009/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[328, 285, 323, 299, 211, 12, 258],⟨areaIndex (0,7,8),true,(300993/1000000)⟩⟩, .regular ⟨.polynomial 26,[245, 285, 297, 72, 324, 12, 276],⟨areaIndex (4,7,9),true,(15251/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(15251/100000)⟩, ⟨areaIndex (0,7,8),true,(300993/1000000)⟩, ⟨areaIndex (2,6,7),true,(151009/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(2283/10000)⟩, ⟨areaIndex (0,3,7),true,(36713/250000)⟩, ⟨areaIndex (4,8,9),true,(17287/62500)⟩,
   ⟨areaIndex (2,5,7),true,(17851/125000)⟩, ⟨areaIndex (2,3,7),true,(24081/250000)⟩, ⟨areaIndex (1,4,7),true,(20213/125000)⟩,
   ⟨areaIndex (0,6,9),true,(98707/500000)⟩, ⟨areaIndex (5,6,7),true,(105593/500000)⟩, ⟨areaIndex (1,6,9),true,(68707/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[325, 284, 16, 0, 324, 286, 69],⟨areaIndex (0,7,9),true,(32703/200000)⟩⟩, .regular ⟨.polynomial 28,[312, 285, 311, 1, 4, 287, 70],⟨areaIndex (1,7,9),true,(184783/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[268, 5, 312],⟨areaIndex (4,5,6),false,(110781/200000)⟩⟩, .regular ⟨.polynomial 32,[313, 61, 13],⟨areaIndex (1,5,7),true,(93419/200000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 268, 291],⟨areaIndex (1,7,8),true,(116173/500000)⟩⟩, .regular ⟨.polynomial 66,[217, 266, 71],⟨areaIndex (3,5,9),false,(184013/250000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 306, 292],⟨areaIndex (2,5,9),true,(41101/125000)⟩⟩, .regular ⟨.polynomial 34,[300, 22, 294],⟨areaIndex (3,5,7),true,(94523/250000)⟩⟩,
   .regular ⟨.polynomial 67,[59, 21, 292],⟨areaIndex (3,6,9),true,(203279/500000)⟩⟩, .regular ⟨.polynomial 68,[27, 14, 294],⟨areaIndex (4,5,9),true,(465577/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[63, 10, 294],⟨areaIndex (4,6,9),true,(2203/5000)⟩⟩, .regular ⟨.polynomial 36,[21, 297, 295],⟨areaIndex (5,6,9),true,(198593/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(198593/500000)⟩, ⟨areaIndex (4,6,9),true,(2203/5000)⟩, ⟨areaIndex (4,5,9),true,(465577/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(203279/500000)⟩, ⟨areaIndex (3,5,7),true,(94523/250000)⟩, ⟨areaIndex (2,5,9),true,(41101/125000)⟩,
   ⟨areaIndex (3,5,9),false,(184013/250000)⟩, ⟨areaIndex (1,7,8),true,(116173/500000)⟩, ⟨areaIndex (1,5,7),true,(93419/200000)⟩,
   ⟨areaIndex (4,5,6),false,(110781/200000)⟩, ⟨areaIndex (1,7,9),true,(184783/1000000)⟩, ⟨areaIndex (0,7,9),true,(32703/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[287, 31, 28, 336, 342, 225],⟨areaIndex (0,2,6),true,(51691/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[288, 32, 29, 337, 57, 21, 9],⟨areaIndex (1,6,7),true,(167049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[286, 2, 23, 30, 260, 312, 309],⟨areaIndex (3,4,6),true,(133589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[287, 3, 24, 31, 340, 5],⟨areaIndex (4,5,6),true,(376973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[59, 299, 15, 17, 262, 312, 311],⟨areaIndex (3,4,7),true,(104119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[287, 24, 331, 56, 43, 347, 263],⟨areaIndex (0,4,7),true,(53863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[287, 322, 26, 57, 351, 5, 342],⟨areaIndex (0,6,7),true,(116909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[286, 32, 17, 333, 22, 4, 8],⟨areaIndex (4,6,7),true,(98689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[286, 4, 330, 23, 334, 3, 12],⟨areaIndex (3,6,7),true,(42137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[287, 5, 331, 24, 284, 11],⟨areaIndex (5,6,9),false,(109147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[285, 10, 33, 332, 359, 301, 300],⟨areaIndex (0,2,6),false,(369503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[286, 11, 34, 333, 286],⟨areaIndex (1,6,9),false,(11257/25000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,6,9),false,(11257/25000)⟩, ⟨areaIndex (0,2,6),false,(369503/1000000)⟩, ⟨areaIndex (5,6,9),false,(109147/200000)⟩,
   ⟨areaIndex (3,6,7),true,(42137/250000)⟩, ⟨areaIndex (4,6,7),true,(98689/500000)⟩, ⟨areaIndex (0,6,7),true,(116909/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(53863/200000)⟩, ⟨areaIndex (3,4,7),true,(104119/1000000)⟩, ⟨areaIndex (4,5,6),true,(376973/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(133589/1000000)⟩, ⟨areaIndex (1,6,7),true,(167049/1000000)⟩, ⟨areaIndex (0,2,6),true,(51691/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[287, 12, 35, 334, 293, 284, 47],⟨areaIndex (2,4,6),false,(365759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[237, 318, 42, 332, 330, 323],⟨areaIndex (4,5,8),true,(96113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[286, 0, 43, 329, 332, 321, 55],⟨areaIndex (3,8,9),true,(286817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 7, 29, 331, 364, 53, 360],⟨areaIndex (0,1,7),true,(3727/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[22, 313, 1, 321, 304, 300],⟨areaIndex (0,8,9),false,(751127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[66, 316, 43, 3, 334, 35],⟨areaIndex (2,5,8),true,(14813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[8, 314, 316, 40, 243, 17, 357],⟨areaIndex (0,2,7),true,(248361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[9, 315, 317, 41, 175, 43, 348],⟨areaIndex (1,2,7),true,(20863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[10, 316, 318, 42, 61, 23],⟨areaIndex (3,7,9),true,(149413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[11, 317, 319, 43, 30, 286],⟨areaIndex (4,5,7),false,(146399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[12, 318, 320, 44, 24, 23],⟨areaIndex (4,7,9),true,(154423/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 319],⟨areaIndex (0,5,9),true,(716759/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(716759/1000000)⟩, ⟨areaIndex (4,7,9),true,(154423/1000000)⟩, ⟨areaIndex (4,5,7),false,(146399/250000)⟩,
   ⟨areaIndex (3,7,9),true,(149413/1000000)⟩, ⟨areaIndex (1,2,7),true,(20863/125000)⟩, ⟨areaIndex (0,2,7),true,(248361/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(14813/100000)⟩, ⟨areaIndex (0,8,9),false,(751127/1000000)⟩, ⟨areaIndex (0,1,7),true,(3727/31250)⟩,
   ⟨areaIndex (3,8,9),true,(286817/1000000)⟩, ⟨areaIndex (4,5,8),true,(96113/1000000)⟩, ⟨areaIndex (2,4,6),false,(365759/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[22, 320],⟨areaIndex (1,5,9),true,(766899/1000000)⟩⟩, .regular ⟨.polynomial 76,[41, 36, 4],⟨areaIndex (0,3,9),true,(22989/50000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 37, 3],⟨areaIndex (0,4,9),true,(587253/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 37, 4],⟨areaIndex (1,4,9),true,(50091/100000)⟩⟩,
   .regular ⟨.polynomial 43,[350, 26, 50],⟨areaIndex (1,5,7),true,(94247/200000)⟩⟩, .regular ⟨.polynomial 45,[334, 14, 326],⟨areaIndex (3,5,9),true,(472817/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 9, 326],⟨areaIndex (3,6,9),true,(410961/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 48, 328],⟨areaIndex (4,5,9),true,(93141/200000)⟩⟩,
   .regular ⟨.polynomial 47,[381, 368, 377, 374, 21],⟨areaIndex (0,1,4),true,(111047/500000)⟩⟩, .regular ⟨.polynomial 48,[22, 320, 258, 369, 375],⟨areaIndex (0,5,6),false,(17399/62500)⟩⟩,
   .regular ⟨.polynomial 52,[354, 39, 352, 351, 258],⟨areaIndex (2,4,9),true,(15773/125000)⟩⟩, .regular ⟨.polynomial 53,[260, 21, 372, 17, 307],⟨areaIndex (0,5,8),true,(96837/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(96837/500000)⟩, ⟨areaIndex (2,4,9),true,(15773/125000)⟩, ⟨areaIndex (0,5,6),false,(17399/62500)⟩,
   ⟨areaIndex (0,1,4),true,(111047/500000)⟩, ⟨areaIndex (4,5,9),true,(93141/200000)⟩, ⟨areaIndex (3,6,9),true,(410961/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(472817/1000000)⟩, ⟨areaIndex (1,5,7),true,(94247/200000)⟩, ⟨areaIndex (1,4,9),true,(50091/100000)⟩,
   ⟨areaIndex (0,4,9),true,(587253/1000000)⟩, ⟨areaIndex (0,3,9),true,(22989/50000)⟩, ⟨areaIndex (1,5,9),true,(766899/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[321, 308, 261, 22, 373],⟨areaIndex (2,5,8),false,(280537/1000000)⟩⟩, .regular ⟨.polynomial 77,[262, 37, 3, 305, 321],⟨areaIndex (2,5,6),true,(137571/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[375, 38, 66, 6, 322],⟨areaIndex (4,5,6),true,(37699/100000)⟩⟩, .regular ⟨.polynomial 56,[356, 344, 21, 349, 263],⟨areaIndex (4,5,8),true,(24033/250000)⟩⟩,
   .regular ⟨.polynomial 57,[357, 339, 58, 0, 18],⟨areaIndex (2,5,8),true,(37203/250000)⟩⟩, .regular ⟨.polynomial 71,[386, 41, 62, 363, 29],⟨areaIndex (0,5,6),true,(122807/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[367, 341, 49, 347, 318],⟨areaIndex (3,7,8),true,(19321/100000)⟩⟩, .regular ⟨.polynomial 10,[358, 342, 356, 3, 6],⟨areaIndex (4,7,8),true,(90471/500000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 340, 13, 342, 34],⟨areaIndex (3,7,9),true,(75303/500000)⟩⟩, .regular ⟨.polynomial 78,[201, 381, 7, 12, 367, 387, 332],⟨areaIndex (1,2,6),true,(187557/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[368, 19, 46, 13, 21, 382, 333],⟨areaIndex (1,6,9),true,(11133/40000)⟩⟩, .regular ⟨.polynomial 60,[343, 384, 345, 383, 47, 41, 333],⟨areaIndex (5,6,7),true,(2657/12500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(2657/12500)⟩, ⟨areaIndex (1,6,9),true,(11133/40000)⟩, ⟨areaIndex (1,2,6),true,(187557/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(75303/500000)⟩, ⟨areaIndex (4,7,8),true,(90471/500000)⟩, ⟨areaIndex (3,7,8),true,(19321/100000)⟩,
   ⟨areaIndex (0,5,6),true,(122807/1000000)⟩, ⟨areaIndex (2,5,8),true,(37203/250000)⟩, ⟨areaIndex (4,5,8),true,(24033/250000)⟩,
   ⟨areaIndex (4,5,6),true,(37699/100000)⟩, ⟨areaIndex (2,5,6),true,(137571/1000000)⟩, ⟨areaIndex (2,5,8),false,(280537/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 15,[16, 393, 23, 384, 20, 6, 326],⟨areaIndex (0,6,9),true,(12579/62500)⟩⟩, .regular ⟨.polynomial 72,[369, 20, 359, 29, 366, 375, 273],⟨areaIndex (1,4,7),true,(81447/500000)⟩⟩,
   .regular ⟨.polynomial 79,[308, 362, 357, 31, 24, 366, 336],⟨areaIndex (2,3,7),true,(97763/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 363, 348, 32, 27, 364, 34],⟨areaIndex (2,5,7),true,(71737/500000)⟩⟩,
   .regular ⟨.polynomial 73,[22, 367, 57, 360, 370, 12, 276],⟨areaIndex (4,8,9),true,(277991/1000000)⟩⟩, .regular ⟨.polynomial 74,[401, 351, 379, 29, 37, 23, 328],⟨areaIndex (0,3,7),true,(147931/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 54, 390, 29, 399, 22, 338],⟨areaIndex (1,4,6),true,(230733/1000000)⟩⟩, .regular ⟨.polynomial 62,[280, 351, 60, 48, 394, 7, 339],⟨areaIndex (2,6,7),true,(2374/15625)⟩⟩,
   .regular ⟨.polynomial 24,[398, 355, 393, 369, 281, 12, 328],⟨areaIndex (0,7,8),true,(75277/250000)⟩⟩, .regular ⟨.polynomial 26,[315, 355, 367, 68, 394, 12, 346],⟨areaIndex (4,7,9),true,(15553/100000)⟩⟩,
   .regular ⟨.polynomial 27,[395, 354, 16, 0, 394, 356, 67],⟨areaIndex (0,7,9),true,(166619/1000000)⟩⟩, .regular ⟨.polynomial 28,[382, 355, 381, 1, 4, 357, 68],⟨areaIndex (1,7,9),true,(11719/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(11719/62500)⟩, ⟨areaIndex (0,7,9),true,(166619/1000000)⟩, ⟨areaIndex (4,7,9),true,(15553/100000)⟩,
   ⟨areaIndex (0,7,8),true,(75277/250000)⟩, ⟨areaIndex (2,6,7),true,(2374/15625)⟩, ⟨areaIndex (1,4,6),true,(230733/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(147931/1000000)⟩, ⟨areaIndex (4,8,9),true,(277991/1000000)⟩, ⟨areaIndex (2,5,7),true,(71737/500000)⟩,
   ⟨areaIndex (2,3,7),true,(97763/1000000)⟩, ⟨areaIndex (1,4,7),true,(81447/500000)⟩, ⟨areaIndex (0,6,9),true,(12579/62500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[344, 1, 358],⟨areaIndex (0,5,7),false,(619511/1000000)⟩⟩, .regular ⟨.polynomial 75,[339, 6, 383],⟨areaIndex (4,5,6),false,(34467/62500)⟩⟩,
   .regular ⟨.polynomial 32,[384, 60, 14],⟨areaIndex (1,5,7),true,(472609/1000000)⟩⟩, .regular ⟨.polynomial 80,[0, 339, 362],⟨areaIndex (1,7,8),true,(11893/50000)⟩⟩,
   .regular ⟨.polynomial 66,[288, 337, 69],⟨areaIndex (3,5,9),false,(367557/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 377, 363],⟨areaIndex (2,5,9),true,(164737/500000)⟩⟩,
   .regular ⟨.polynomial 34,[371, 23, 365],⟨areaIndex (3,5,7),true,(37921/100000)⟩⟩, .regular ⟨.polynomial 67,[58, 22, 363],⟨areaIndex (3,6,9),true,(206077/500000)⟩⟩,
   .regular ⟨.polynomial 68,[28, 15, 365],⟨areaIndex (4,5,9),true,(467123/1000000)⟩⟩, .regular ⟨.polynomial 69,[61, 11, 365],⟨areaIndex (4,6,9),true,(111477/250000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 368, 366],⟨areaIndex (5,6,9),true,(2491/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[358, 32, 29, 407, 413, 296],⟨areaIndex (0,2,6),true,(104941/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(104941/500000)⟩, ⟨areaIndex (5,6,9),true,(2491/6250)⟩, ⟨areaIndex (4,6,9),true,(111477/250000)⟩,
   ⟨areaIndex (4,5,9),true,(467123/1000000)⟩, ⟨areaIndex (3,6,9),true,(206077/500000)⟩, ⟨areaIndex (3,5,7),true,(37921/100000)⟩,
   ⟨areaIndex (2,5,9),true,(164737/500000)⟩, ⟨areaIndex (3,5,9),false,(367557/500000)⟩, ⟨areaIndex (1,7,8),true,(11893/50000)⟩,
   ⟨areaIndex (1,5,7),true,(472609/1000000)⟩, ⟨areaIndex (4,5,6),false,(34467/62500)⟩, ⟨areaIndex (0,5,7),false,(619511/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[359, 33, 30, 408, 56, 22, 9],⟨areaIndex (1,6,7),true,(21117/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[357, 2, 24, 31, 331, 383, 380],⟨areaIndex (3,4,6),true,(13373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[358, 3, 25, 32, 411, 5],⟨areaIndex (4,5,6),true,(379883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[58, 370, 16, 18, 333, 383, 382],⟨areaIndex (3,4,7),true,(104123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[358, 25, 402, 56, 43, 418, 334],⟨areaIndex (0,4,7),true,(53931/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[358, 393, 27, 57, 422, 5, 413],⟨areaIndex (0,6,7),true,(23549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[357, 33, 18, 404, 23, 4, 8],⟨areaIndex (4,6,7),true,(24903/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[357, 4, 401, 24, 405, 3, 12],⟨areaIndex (3,6,7),true,(42409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[358, 5, 402, 25, 355, 11],⟨areaIndex (5,6,9),false,(542957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[356, 10, 34, 403, 430, 372, 371],⟨areaIndex (0,2,6),false,(368243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[357, 11, 35, 404, 357],⟨areaIndex (1,6,9),false,(224453/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[358, 12, 36, 405, 364, 355, 48],⟨areaIndex (2,4,6),false,(731351/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(731351/1000000)⟩, ⟨areaIndex (1,6,9),false,(224453/500000)⟩, ⟨areaIndex (0,2,6),false,(368243/1000000)⟩,
   ⟨areaIndex (5,6,9),false,(542957/1000000)⟩, ⟨areaIndex (3,6,7),true,(42409/250000)⟩, ⟨areaIndex (4,6,7),true,(24903/125000)⟩,
   ⟨areaIndex (0,6,7),true,(23549/200000)⟩, ⟨areaIndex (0,4,7),true,(53931/200000)⟩, ⟨areaIndex (3,4,7),true,(104123/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(379883/1000000)⟩, ⟨areaIndex (3,4,6),true,(13373/100000)⟩, ⟨areaIndex (1,6,7),true,(21117/125000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[308, 389, 43, 403, 401, 394],⟨areaIndex (4,5,8),true,(96201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[357, 0, 44, 400, 403, 392, 55],⟨areaIndex (3,8,9),true,(36019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 7, 30, 402, 435, 53, 431],⟨areaIndex (0,1,7),true,(59909/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[22, 384, 1, 392, 375, 371],⟨areaIndex (0,8,9),false,(187741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[66, 387, 44, 3, 405, 36],⟨areaIndex (2,5,8),true,(74469/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[8, 385, 387, 41, 314, 17, 428],⟨areaIndex (0,2,7),true,(249429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[9, 386, 388, 42, 246, 44, 419],⟨areaIndex (1,2,7),true,(33513/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[10, 387, 389, 43, 61, 23],⟨areaIndex (3,7,9),true,(151581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[11, 388, 390, 44, 30, 357],⟨areaIndex (4,5,7),false,(292181/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[12, 389, 391, 45, 24, 23],⟨areaIndex (4,7,9),true,(156387/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[40, 35, 2],⟨areaIndex (0,3,9),true,(466131/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 36, 1],⟨areaIndex (0,4,9),true,(592661/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(592661/1000000)⟩, ⟨areaIndex (0,3,9),true,(466131/1000000)⟩, ⟨areaIndex (4,7,9),true,(156387/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(292181/500000)⟩, ⟨areaIndex (3,7,9),true,(151581/1000000)⟩, ⟨areaIndex (1,2,7),true,(33513/200000)⟩,
   ⟨areaIndex (0,2,7),true,(249429/1000000)⟩, ⟨areaIndex (2,5,8),true,(74469/500000)⟩, ⟨areaIndex (0,8,9),false,(187741/250000)⟩,
   ⟨areaIndex (0,1,7),true,(59909/500000)⟩, ⟨areaIndex (3,8,9),true,(36019/125000)⟩, ⟨areaIndex (4,5,8),true,(96201/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 81,[54, 47, 25],⟨areaIndex (0,5,9),true,(722631/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 37, 3],⟨areaIndex (1,4,9),true,(101357/200000)⟩⟩,
   .regular ⟨.polynomial 43,[420, 25, 50],⟨areaIndex (1,5,7),true,(7414/15625)⟩⟩, .regular ⟨.polynomial 82,[421, 52, 28],⟨areaIndex (1,5,9),true,(153977/200000)⟩⟩,
   .regular ⟨.polynomial 45,[405, 14, 397],⟨areaIndex (3,5,9),true,(59269/125000)⟩⟩, .regular ⟨.polynomial 46,[21, 9, 397],⟨areaIndex (3,6,9),true,(414217/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 49, 399],⟨areaIndex (4,5,9),true,(58399/125000)⟩⟩, .regular ⟨.polynomial 47,[452, 439, 448, 445, 21],⟨areaIndex (0,1,4),true,(111427/500000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 391, 329, 440, 446],⟨areaIndex (0,5,6),false,(69289/250000)⟩⟩, .regular ⟨.polynomial 52,[425, 39, 423, 422, 329],⟨areaIndex (2,4,9),true,(31569/250000)⟩⟩,
   .regular ⟨.polynomial 53,[331, 21, 443, 17, 378],⟨areaIndex (0,5,8),true,(12149/62500)⟩⟩, .regular ⟨.polynomial 53,[392, 379, 332, 22, 444],⟨areaIndex (2,5,8),false,(280449/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(280449/1000000)⟩, ⟨areaIndex (0,5,8),true,(12149/62500)⟩, ⟨areaIndex (2,4,9),true,(31569/250000)⟩,
   ⟨areaIndex (0,5,6),false,(69289/250000)⟩, ⟨areaIndex (0,1,4),true,(111427/500000)⟩, ⟨areaIndex (4,5,9),true,(58399/125000)⟩,
   ⟨areaIndex (3,6,9),true,(414217/1000000)⟩, ⟨areaIndex (3,5,9),true,(59269/125000)⟩, ⟨areaIndex (1,5,9),true,(153977/200000)⟩,
   ⟨areaIndex (1,5,7),true,(7414/15625)⟩, ⟨areaIndex (1,4,9),true,(101357/200000)⟩, ⟨areaIndex (0,5,9),true,(722631/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 77,[333, 37, 3, 376, 392],⟨areaIndex (2,5,6),true,(17429/125000)⟩⟩, .regular ⟨.polynomial 54,[334, 408, 2, 57, 48],⟨areaIndex (2,5,8),true,(373/2500)⟩⟩,
   .regular ⟨.polynomial 55,[447, 39, 68, 7, 394],⟨areaIndex (4,5,6),true,(94973/250000)⟩⟩, .regular ⟨.polynomial 56,[428, 416, 1, 421, 335],⟨areaIndex (4,5,8),true,(96241/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[429, 411, 60, 0, 19],⟨areaIndex (2,5,8),true,(149263/1000000)⟩⟩, .regular ⟨.polynomial 71,[458, 42, 64, 435, 30],⟨areaIndex (0,5,6),true,(24853/200000)⟩⟩,
   .regular ⟨.polynomial 58,[439, 413, 50, 419, 390],⟨areaIndex (3,7,8),true,(97387/500000)⟩⟩, .regular ⟨.polynomial 10,[430, 414, 428, 3, 7],⟨areaIndex (4,7,8),true,(36207/200000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 412, 14, 414, 35],⟨areaIndex (3,7,9),true,(152163/1000000)⟩⟩, .regular ⟨.polynomial 78,[273, 453, 8, 13, 439, 459, 404],⟨areaIndex (1,2,6),true,(23529/125000)⟩⟩,
   .regular ⟨.polynomial 59,[440, 22, 47, 14, 18, 454, 405],⟨areaIndex (1,6,9),true,(28013/100000)⟩⟩, .regular ⟨.polynomial 60,[415, 456, 417, 455, 48, 42, 405],⟨areaIndex (5,6,7),true,(213157/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(213157/1000000)⟩, ⟨areaIndex (1,6,9),true,(28013/100000)⟩, ⟨areaIndex (1,2,6),true,(23529/125000)⟩,
   ⟨areaIndex (3,7,9),true,(152163/1000000)⟩, ⟨areaIndex (4,7,8),true,(36207/200000)⟩, ⟨areaIndex (3,7,8),true,(97387/500000)⟩,
   ⟨areaIndex (0,5,6),true,(24853/200000)⟩, ⟨areaIndex (2,5,8),true,(149263/1000000)⟩, ⟨areaIndex (4,5,8),true,(96241/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(94973/250000)⟩, ⟨areaIndex (2,5,8),true,(373/2500)⟩, ⟨areaIndex (2,5,6),true,(17429/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 15,[17, 465, 20, 456, 22, 6, 398],⟨areaIndex (0,6,9),true,(12713/62500)⟩⟩, .regular ⟨.polynomial 72,[441, 22, 431, 30, 438, 447, 345],⟨areaIndex (1,4,7),true,(163411/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[380, 434, 429, 32, 27, 438, 408],⟨areaIndex (2,3,7),true,(49289/500000)⟩⟩, .regular ⟨.polynomial 21,[16, 435, 420, 33, 26, 436, 35],⟨areaIndex (2,5,7),true,(144453/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[23, 439, 58, 432, 442, 12, 348],⟨areaIndex (4,8,9),true,(69683/250000)⟩⟩, .regular ⟨.polynomial 74,[473, 423, 451, 28, 38, 24, 400],⟨areaIndex (0,3,7),true,(148961/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 55, 462, 26, 471, 23, 410],⟨areaIndex (1,4,6),true,(115949/500000)⟩⟩, .regular ⟨.polynomial 62,[352, 423, 61, 49, 466, 7, 411],⟨areaIndex (2,6,7),true,(30487/200000)⟩⟩,
   .regular ⟨.polynomial 24,[470, 427, 465, 441, 353, 12, 400],⟨areaIndex (0,7,8),true,(301181/1000000)⟩⟩, .regular ⟨.polynomial 26,[387, 427, 439, 70, 466, 12, 418],⟨areaIndex (4,7,9),true,(4909/31250)⟩⟩,
   .regular ⟨.polynomial 27,[467, 426, 16, 0, 466, 428, 68],⟨areaIndex (0,7,9),true,(42029/250000)⟩⟩, .regular ⟨.polynomial 28,[454, 427, 453, 1, 4, 429, 69],⟨areaIndex (1,7,9),true,(18879/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(18879/100000)⟩, ⟨areaIndex (0,7,9),true,(42029/250000)⟩, ⟨areaIndex (4,7,9),true,(4909/31250)⟩,
   ⟨areaIndex (0,7,8),true,(301181/1000000)⟩, ⟨areaIndex (2,6,7),true,(30487/200000)⟩, ⟨areaIndex (1,4,6),true,(115949/500000)⟩,
   ⟨areaIndex (0,3,7),true,(148961/1000000)⟩, ⟨areaIndex (4,8,9),true,(69683/250000)⟩, ⟨areaIndex (2,5,7),true,(144453/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(49289/500000)⟩, ⟨areaIndex (1,4,7),true,(163411/1000000)⟩, ⟨areaIndex (0,6,9),true,(12713/62500)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 83,[357, 416, 66],⟨areaIndex (0,2,9),true,(18043/125000)⟩⟩, .regular ⟨.polynomial 30,[417, 2, 431],⟨areaIndex (0,5,7),false,(309007/500000)⟩⟩,
   .regular ⟨.polynomial 75,[412, 7, 456],⟨areaIndex (4,5,6),false,(550307/1000000)⟩⟩, .regular ⟨.polynomial 32,[457, 62, 15],⟨areaIndex (1,5,7),true,(475093/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 412, 435],⟨areaIndex (1,7,8),true,(30043/125000)⟩⟩, .regular ⟨.polynomial 66,[361, 410, 71],⟨areaIndex (3,5,9),false,(45903/62500)⟩⟩,
   .regular ⟨.polynomial 33,[14, 450, 436],⟨areaIndex (2,5,9),true,(330453/1000000)⟩⟩, .regular ⟨.polynomial 34,[444, 24, 438],⟨areaIndex (3,5,7),true,(190387/500000)⟩⟩,
   .regular ⟨.polynomial 67,[60, 23, 436],⟨areaIndex (3,6,9),true,(414799/1000000)⟩⟩, .regular ⟨.polynomial 68,[29, 16, 438],⟨areaIndex (4,5,9),true,(467973/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[63, 12, 438],⟨areaIndex (4,6,9),true,(14041/31250)⟩⟩, .regular ⟨.polynomial 36,[23, 441, 439],⟨areaIndex (5,6,9),true,(399157/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(399157/1000000)⟩, ⟨areaIndex (4,6,9),true,(14041/31250)⟩, ⟨areaIndex (4,5,9),true,(467973/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(414799/1000000)⟩, ⟨areaIndex (3,5,7),true,(190387/500000)⟩, ⟨areaIndex (2,5,9),true,(330453/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(45903/62500)⟩, ⟨areaIndex (1,7,8),true,(30043/125000)⟩, ⟨areaIndex (1,5,7),true,(475093/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(550307/1000000)⟩, ⟨areaIndex (0,5,7),false,(309007/500000)⟩, ⟨areaIndex (0,2,9),true,(18043/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[431, 33, 30, 480, 486, 369],⟨areaIndex (0,2,6),true,(105689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[432, 34, 31, 481, 58, 23, 9],⟨areaIndex (1,6,7),true,(849/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,2,5, false⟩,[430, 2, 25, 32, 371, 414],⟨areaIndex (2,5,6),true,(140277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[431, 3, 26, 33, 405, 457, 454],⟨areaIndex (3,4,6),true,(133791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[432, 4, 27, 34, 485, 6],⟨areaIndex (4,5,6),true,(381249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[61, 444, 18, 20, 407, 457, 456],⟨areaIndex (3,4,7),true,(833/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[432, 27, 476, 59, 46, 492, 408],⟨areaIndex (0,4,7),true,(269809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[432, 467, 29, 60, 496, 6, 487],⟨areaIndex (0,6,7),true,(118141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[431, 35, 20, 478, 25, 4, 9],⟨areaIndex (4,6,7),true,(20023/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[431, 4, 475, 26, 479, 3, 13],⟨areaIndex (3,6,7),true,(170431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[432, 5, 476, 27, 429, 12],⟨areaIndex (5,6,9),false,(270807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[430, 11, 36, 477, 504, 446, 445],⟨areaIndex (0,2,6),false,(73539/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,6),false,(73539/200000)⟩, ⟨areaIndex (5,6,9),false,(270807/500000)⟩, ⟨areaIndex (3,6,7),true,(170431/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(20023/100000)⟩, ⟨areaIndex (0,6,7),true,(118141/1000000)⟩, ⟨areaIndex (0,4,7),true,(269809/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(833/8000)⟩, ⟨areaIndex (4,5,6),true,(381249/1000000)⟩, ⟨areaIndex (3,4,6),true,(133791/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(140277/1000000)⟩, ⟨areaIndex (1,6,7),true,(849/5000)⟩, ⟨areaIndex (0,2,6),true,(105689/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[431, 12, 37, 478, 431],⟨areaIndex (1,6,9),false,(448309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[432, 13, 38, 479, 438, 429, 51],⟨areaIndex (2,4,6),false,(365637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[382, 463, 45, 477, 475, 468],⟨areaIndex (4,5,8),true,(12031/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[431, 0, 46, 474, 477, 466, 58],⟨areaIndex (3,8,9),true,(144419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 7, 32, 476, 509, 56, 505],⟨areaIndex (0,1,7),true,(30017/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[23, 458, 1, 466, 449, 445],⟨areaIndex (0,8,9),false,(11732/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[69, 461, 46, 3, 479, 38],⟨areaIndex (2,5,8),true,(74713/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[8, 459, 461, 43, 388, 18, 30],⟨areaIndex (0,2,7),true,(50047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[9, 460, 462, 44, 320, 46, 493],⟨areaIndex (1,2,7),true,(83933/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[10, 461, 463, 45, 64, 24],⟨areaIndex (3,7,9),true,(477/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[11, 462, 464, 46, 24, 23],⟨areaIndex (4,7,9),true,(78753/500000)⟩⟩, .regular ⟨.polynomial 76,[41, 36, 1],⟨areaIndex (0,3,9),true,(469717/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(469717/1000000)⟩, ⟨areaIndex (4,7,9),true,(78753/500000)⟩, ⟨areaIndex (3,7,9),true,(477/3125)⟩,
   ⟨areaIndex (1,2,7),true,(83933/500000)⟩, ⟨areaIndex (0,2,7),true,(50047/200000)⟩, ⟨areaIndex (2,5,8),true,(74713/500000)⟩,
   ⟨areaIndex (0,8,9),false,(11732/15625)⟩, ⟨areaIndex (0,1,7),true,(30017/250000)⟩, ⟨areaIndex (3,8,9),true,(144419/500000)⟩,
   ⟨areaIndex (4,5,8),true,(12031/125000)⟩, ⟨areaIndex (2,4,6),false,(365637/500000)⟩, ⟨areaIndex (1,6,9),false,(448309/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[17, 37, 1],⟨areaIndex (0,4,9),true,(595431/1000000)⟩⟩, .regular ⟨.polynomial 81,[55, 48, 25],⟨areaIndex (0,5,9),true,(72683/100000)⟩⟩,
   .regular ⟨.polynomial 42,[48, 38, 3],⟨areaIndex (1,4,9),true,(509707/1000000)⟩⟩, .regular ⟨.polynomial 43,[493, 25, 51],⟨areaIndex (1,5,7),true,(475957/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[494, 53, 28],⟨areaIndex (1,5,9),true,(772287/1000000)⟩⟩, .regular ⟨.polynomial 45,[478, 13, 470],⟨areaIndex (3,5,9),true,(237419/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 8, 470],⟨areaIndex (3,6,9),true,(416071/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 50, 472],⟨areaIndex (4,5,9),true,(23399/50000)⟩⟩,
   .regular ⟨.polynomial 47,[525, 512, 521, 518, 20],⟨areaIndex (0,1,4),true,(111593/500000)⟩⟩, .regular ⟨.polynomial 52,[497, 38, 495, 494, 401],⟨areaIndex (2,4,9),true,(12641/100000)⟩⟩,
   .regular ⟨.polynomial 53,[403, 19, 515, 15, 450],⟨areaIndex (0,5,8),true,(24351/125000)⟩⟩, .regular ⟨.polynomial 53,[464, 451, 404, 20, 516],⟨areaIndex (2,5,8),false,(140201/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(140201/500000)⟩, ⟨areaIndex (0,5,8),true,(24351/125000)⟩, ⟨areaIndex (2,4,9),true,(12641/100000)⟩,
   ⟨areaIndex (0,1,4),true,(111593/500000)⟩, ⟨areaIndex (4,5,9),true,(23399/50000)⟩, ⟨areaIndex (3,6,9),true,(416071/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(237419/500000)⟩, ⟨areaIndex (1,5,9),true,(772287/1000000)⟩, ⟨areaIndex (1,5,7),true,(475957/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(509707/1000000)⟩, ⟨areaIndex (0,5,9),true,(72683/100000)⟩, ⟨areaIndex (0,4,9),true,(595431/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 54,[405, 479, 1, 56, 46],⟨areaIndex (2,5,8),true,(9373/62500)⟩⟩, .regular ⟨.polynomial 55,[518, 37, 67, 5, 465],⟨areaIndex (4,5,6),true,(61/160)⟩⟩,
   .regular ⟨.polynomial 56,[499, 487, 1, 492, 406],⟨areaIndex (4,5,8),true,(301/3125)⟩⟩, .regular ⟨.polynomial 71,[528, 39, 62, 505, 26],⟨areaIndex (0,5,6),true,(124999/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[509, 483, 47, 489, 460],⟨areaIndex (3,7,8),true,(195479/1000000)⟩⟩, .regular ⟨.polynomial 10,[500, 484, 498, 2, 5],⟨areaIndex (4,7,8),true,(181091/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 482, 11, 484, 31],⟨areaIndex (3,7,9),true,(152977/1000000)⟩⟩, .regular ⟨.polynomial 78,[343, 523, 40, 10, 509, 529, 474],⟨areaIndex (1,2,6),true,(188537/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[510, 19, 44, 11, 15, 524, 475],⟨areaIndex (1,6,9),true,(2811/10000)⟩⟩, .regular ⟨.polynomial 60,[485, 526, 487, 525, 45, 38, 475],⟨areaIndex (5,6,7),true,(213419/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 535, 17, 526, 19, 6, 468],⟨areaIndex (0,6,9),true,(204589/1000000)⟩⟩, .regular ⟨.polynomial 72,[511, 19, 501, 26, 508, 517, 415],⟨areaIndex (1,4,7),true,(163643/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(163643/1000000)⟩, ⟨areaIndex (0,6,9),true,(204589/1000000)⟩, ⟨areaIndex (5,6,7),true,(213419/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(2811/10000)⟩, ⟨areaIndex (1,2,6),true,(188537/1000000)⟩, ⟨areaIndex (3,7,9),true,(152977/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(181091/1000000)⟩, ⟨areaIndex (3,7,8),true,(195479/1000000)⟩, ⟨areaIndex (0,5,6),true,(124999/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(301/3125)⟩, ⟨areaIndex (4,5,6),true,(61/160)⟩, ⟨areaIndex (2,5,8),true,(9373/62500)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 79,[450, 504, 499, 28, 24, 508, 478],⟨areaIndex (2,3,7),true,(99059/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 505, 490, 29, 23, 506, 31],⟨areaIndex (2,5,7),true,(36287/250000)⟩⟩,
   .regular ⟨.polynomial 73,[20, 509, 55, 502, 512, 11, 418],⟨areaIndex (4,8,9),true,(279181/1000000)⟩⟩, .regular ⟨.polynomial 74,[543, 493, 521, 25, 34, 21, 470],⟨areaIndex (0,3,7),true,(14959/100000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 52, 532, 23, 541, 20, 480],⟨areaIndex (1,4,6),true,(232537/1000000)⟩⟩, .regular ⟨.polynomial 62,[422, 493, 58, 45, 64, 7, 481],⟨areaIndex (2,6,7),true,(4777/31250)⟩⟩,
   .regular ⟨.polynomial 24,[540, 497, 535, 511, 423, 12, 470],⟨areaIndex (0,7,8),true,(150613/500000)⟩⟩, .regular ⟨.polynomial 26,[457, 497, 509, 68, 536, 12, 488],⟨areaIndex (4,7,9),true,(157889/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[537, 496, 16, 0, 536, 498, 65],⟨areaIndex (0,7,9),true,(168863/1000000)⟩⟩, .regular ⟨.polynomial 28,[524, 497, 523, 1, 4, 499, 66],⟨areaIndex (1,7,9),true,(189433/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[427, 486, 63],⟨areaIndex (0,2,9),true,(145323/1000000)⟩⟩, .regular ⟨.polynomial 30,[487, 2, 501],⟨areaIndex (0,5,7),false,(617267/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(617267/1000000)⟩, ⟨areaIndex (0,2,9),true,(145323/1000000)⟩, ⟨areaIndex (1,7,9),true,(189433/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(168863/1000000)⟩, ⟨areaIndex (4,7,9),true,(157889/1000000)⟩, ⟨areaIndex (0,7,8),true,(150613/500000)⟩,
   ⟨areaIndex (2,6,7),true,(4777/31250)⟩, ⟨areaIndex (1,4,6),true,(232537/1000000)⟩, ⟨areaIndex (0,3,7),true,(14959/100000)⟩,
   ⟨areaIndex (4,8,9),true,(279181/1000000)⟩, ⟨areaIndex (2,5,7),true,(36287/250000)⟩, ⟨areaIndex (2,3,7),true,(99059/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 75,[482, 7, 526],⟨areaIndex (4,5,6),false,(137417/250000)⟩⟩, .regular ⟨.polynomial 32,[527, 59, 15],⟨areaIndex (1,5,7),true,(476219/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 482, 505],⟨areaIndex (1,7,8),true,(24147/100000)⟩⟩, .regular ⟨.polynomial 66,[431, 480, 68],⟨areaIndex (3,5,9),false,(733469/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 520, 506],⟨areaIndex (2,5,9),true,(82787/250000)⟩⟩, .regular ⟨.polynomial 34,[514, 24, 508],⟨areaIndex (3,5,7),true,(381479/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[56, 23, 506],⟨areaIndex (3,6,9),true,(52051/125000)⟩⟩, .regular ⟨.polynomial 68,[28, 16, 508],⟨areaIndex (4,5,9),true,(468501/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[59, 12, 508],⟨areaIndex (4,6,9),true,(451119/1000000)⟩⟩, .regular ⟨.polynomial 36,[23, 511, 509],⟨areaIndex (5,6,9),true,(399419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[501, 32, 30, 550, 556, 439],⟨areaIndex (0,2,6),true,(212131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[502, 33, 31, 551, 54, 23, 9],⟨areaIndex (1,6,7),true,(34039/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(34039/200000)⟩, ⟨areaIndex (0,2,6),true,(212131/1000000)⟩, ⟨areaIndex (5,6,9),true,(399419/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(451119/1000000)⟩, ⟨areaIndex (4,5,9),true,(468501/1000000)⟩, ⟨areaIndex (3,6,9),true,(52051/125000)⟩,
   ⟨areaIndex (3,5,7),true,(381479/1000000)⟩, ⟨areaIndex (2,5,9),true,(82787/250000)⟩, ⟨areaIndex (3,5,9),false,(733469/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24147/100000)⟩, ⟨areaIndex (1,5,7),true,(476219/1000000)⟩, ⟨areaIndex (4,5,6),false,(137417/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,2,5, false⟩,[500, 2, 25, 32, 441, 484],⟨areaIndex (2,5,6),true,(35349/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[501, 3, 26, 33, 475, 527, 524],⟨areaIndex (3,4,6),true,(133817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[502, 4, 27, 34, 555, 6],⟨areaIndex (4,5,6),true,(381921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[57, 514, 18, 20, 477, 527, 526],⟨areaIndex (3,4,7),true,(104127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[502, 27, 546, 55, 43, 562, 478],⟨areaIndex (0,4,7),true,(67471/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[502, 537, 29, 56, 566, 6, 557],⟨areaIndex (0,6,7),true,(118337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[501, 35, 20, 548, 25, 4, 9],⟨areaIndex (4,6,7),true,(40153/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[501, 4, 545, 26, 549, 3, 13],⟨areaIndex (3,6,7),true,(170829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[502, 5, 546, 27, 499, 12],⟨areaIndex (5,6,9),false,(67609/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[500, 11, 36, 547, 574, 516, 515],⟨areaIndex (0,2,6),false,(73491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[501, 12, 37, 548, 501],⟨areaIndex (1,6,9),false,(448047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[502, 13, 38, 549, 508, 499, 49],⟨areaIndex (2,4,6),false,(22851/31250)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(22851/31250)⟩, ⟨areaIndex (1,6,9),false,(448047/1000000)⟩, ⟨areaIndex (0,2,6),false,(73491/200000)⟩,
   ⟨areaIndex (5,6,9),false,(67609/125000)⟩, ⟨areaIndex (3,6,7),true,(170829/1000000)⟩, ⟨areaIndex (4,6,7),true,(40153/200000)⟩,
   ⟨areaIndex (0,6,7),true,(118337/1000000)⟩, ⟨areaIndex (0,4,7),true,(67471/250000)⟩, ⟨areaIndex (3,4,7),true,(104127/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(381921/1000000)⟩, ⟨areaIndex (3,4,6),true,(133817/1000000)⟩, ⟨areaIndex (2,5,6),true,(35349/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[500, 45, 47, 543, 453, 565],⟨areaIndex (0,5,8),true,(39059/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[501, 46, 48, 544, 547, 536, 55],⟨areaIndex (3,8,9),true,(28919/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 7, 32, 546, 579, 53, 575],⟨areaIndex (0,1,7),true,(24043/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[23, 528, 1, 536, 519, 515],⟨areaIndex (0,8,9),false,(187669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[7, 528, 530, 42, 457, 17, 29],⟨areaIndex (0,2,7),true,(15697/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[8, 529, 531, 43, 389, 45, 562],⟨areaIndex (1,2,7),true,(168021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[9, 530, 532, 44, 60, 23],⟨areaIndex (3,7,9),true,(38311/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[10, 531, 533, 45, 23, 22],⟨areaIndex (4,7,9),true,(158123/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[40, 35, 1],⟨areaIndex (0,3,9),true,(471697/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 36, 1],⟨areaIndex (0,4,9),true,(59687/100000)⟩⟩,
   .regular ⟨.polynomial 81,[54, 47, 24],⟨areaIndex (0,5,9),true,(729007/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 37, 3],⟨areaIndex (1,4,9),true,(511199/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(511199/1000000)⟩, ⟨areaIndex (0,5,9),true,(729007/1000000)⟩, ⟨areaIndex (0,4,9),true,(59687/100000)⟩,
   ⟨areaIndex (0,3,9),true,(471697/1000000)⟩, ⟨areaIndex (4,7,9),true,(158123/1000000)⟩, ⟨areaIndex (3,7,9),true,(38311/250000)⟩,
   ⟨areaIndex (1,2,7),true,(168021/1000000)⟩, ⟨areaIndex (0,2,7),true,(15697/62500)⟩, ⟨areaIndex (0,8,9),false,(187669/250000)⟩,
   ⟨areaIndex (0,1,7),true,(24043/200000)⟩, ⟨areaIndex (3,8,9),true,(28919/100000)⟩, ⟨areaIndex (0,5,8),true,(39059/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 43,[562, 24, 50],⟨areaIndex (1,5,7),true,(238307/500000)⟩⟩, .regular ⟨.polynomial 82,[563, 52, 27],⟨areaIndex (1,5,9),true,(773519/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[547, 12, 539],⟨areaIndex (3,5,9),true,(47519/100000)⟩⟩, .regular ⟨.polynomial 46,[19, 8, 539],⟨areaIndex (3,6,9),true,(417073/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[593, 580, 589, 586, 18],⟨areaIndex (0,1,4),true,(55833/250000)⟩⟩, .regular ⟨.polynomial 52,[565, 36, 563, 562, 469],⟨areaIndex (2,4,9),true,(63253/500000)⟩⟩,
   .regular ⟨.polynomial 53,[531, 518, 471, 63, 583],⟨areaIndex (2,5,8),false,(28033/100000)⟩⟩, .regular ⟨.polynomial 54,[472, 546, 18, 53, 43],⟨areaIndex (2,5,8),true,(150483/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[565, 553, 0, 558, 472],⟨areaIndex (4,5,8),true,(96373/1000000)⟩⟩, .regular ⟨.polynomial 71,[594, 35, 58, 571, 22],⟨areaIndex (0,5,6),true,(31343/250000)⟩⟩,
   .regular ⟨.polynomial 58,[575, 549, 43, 555, 526],⟨areaIndex (3,7,8),true,(195799/1000000)⟩⟩, .regular ⟨.polynomial 10,[566, 550, 564, 2, 4],⟨areaIndex (4,7,8),true,(36231/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(36231/200000)⟩, ⟨areaIndex (3,7,8),true,(195799/1000000)⟩, ⟨areaIndex (0,5,6),true,(31343/250000)⟩,
   ⟨areaIndex (4,5,8),true,(96373/1000000)⟩, ⟨areaIndex (2,5,8),true,(150483/1000000)⟩, ⟨areaIndex (2,5,8),false,(28033/100000)⟩,
   ⟨areaIndex (2,4,9),true,(63253/500000)⟩, ⟨areaIndex (0,1,4),true,(55833/250000)⟩, ⟨areaIndex (3,6,9),true,(417073/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(47519/100000)⟩, ⟨areaIndex (1,5,9),true,(773519/1000000)⟩, ⟨areaIndex (1,5,7),true,(238307/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 12,[9, 548, 8, 550, 27],⟨areaIndex (3,7,9),true,(153419/1000000)⟩⟩, .regular ⟨.polynomial 78,[409, 589, 36, 8, 575, 595, 540],⟨areaIndex (1,2,6),true,(188889/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[576, 16, 40, 9, 12, 590, 541],⟨areaIndex (1,6,9),true,(11263/40000)⟩⟩, .regular ⟨.polynomial 60,[551, 592, 553, 591, 41, 34, 541],⟨areaIndex (5,6,7),true,(106769/500000)⟩⟩,
   .regular ⟨.polynomial 15,[44, 601, 14, 592, 16, 6, 534],⟨areaIndex (0,6,9),true,(102603/500000)⟩⟩, .regular ⟨.polynomial 72,[577, 16, 567, 23, 574, 583, 481],⟨areaIndex (1,4,7),true,(163749/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[516, 570, 565, 25, 21, 574, 544],⟨areaIndex (2,3,7),true,(99377/1000000)⟩⟩, .regular ⟨.polynomial 21,[30, 571, 556, 26, 20, 572, 27],⟨areaIndex (2,5,7),true,(233/1600)⟩⟩,
   .regular ⟨.polynomial 73,[17, 575, 51, 568, 578, 11, 484],⟨areaIndex (4,8,9),true,(34929/125000)⟩⟩, .regular ⟨.polynomial 74,[609, 559, 587, 22, 30, 18, 536],⟨areaIndex (0,3,7),true,(37481/250000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 48, 598, 20, 607, 50, 546],⟨areaIndex (1,4,6),true,(29107/125000)⟩⟩, .regular ⟨.polynomial 62,[488, 559, 54, 41, 60, 7, 547],⟨areaIndex (2,6,7),true,(153289/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(153289/1000000)⟩, ⟨areaIndex (1,4,6),true,(29107/125000)⟩, ⟨areaIndex (0,3,7),true,(37481/250000)⟩,
   ⟨areaIndex (4,8,9),true,(34929/125000)⟩, ⟨areaIndex (2,5,7),true,(233/1600)⟩, ⟨areaIndex (2,3,7),true,(99377/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(163749/1000000)⟩, ⟨areaIndex (0,6,9),true,(102603/500000)⟩, ⟨areaIndex (5,6,7),true,(106769/500000)⟩,
   ⟨areaIndex (1,6,9),true,(11263/40000)⟩, ⟨areaIndex (1,2,6),true,(188889/1000000)⟩, ⟨areaIndex (3,7,9),true,(153419/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 24,[606, 563, 601, 577, 489, 12, 536],⟨areaIndex (0,7,8),true,(301277/1000000)⟩⟩, .regular ⟨.polynomial 26,[523, 563, 575, 64, 602, 12, 554],⟨areaIndex (4,7,9),true,(158317/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[603, 562, 16, 0, 602, 564, 61],⟨areaIndex (0,7,9),true,(10579/62500)⟩⟩, .regular ⟨.polynomial 28,[590, 563, 589, 1, 4, 565, 62],⟨areaIndex (1,7,9),true,(9489/50000)⟩⟩,
   .regular ⟨.polynomial 83,[493, 552, 59],⟨areaIndex (0,2,9),true,(73009/500000)⟩⟩, .regular ⟨.polynomial 30,[553, 2, 567],⟨areaIndex (0,5,7),false,(308433/500000)⟩⟩,
   .regular ⟨.polynomial 75,[548, 7, 592],⟨areaIndex (4,5,6),false,(549349/1000000)⟩⟩, .regular ⟨.polynomial 32,[593, 55, 15],⟨areaIndex (1,5,7),true,(476733/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 548, 571],⟨areaIndex (1,7,8),true,(3781/15625)⟩⟩, .regular ⟨.polynomial 66,[497, 546, 64],⟨areaIndex (3,5,9),false,(366387/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 586, 572],⟨areaIndex (2,5,9),true,(2653/8000)⟩⟩, .regular ⟨.polynomial 34,[580, 24, 574],⟨areaIndex (3,5,7),true,(381799/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(381799/1000000)⟩, ⟨areaIndex (2,5,9),true,(2653/8000)⟩, ⟨areaIndex (3,5,9),false,(366387/500000)⟩,
   ⟨areaIndex (1,7,8),true,(3781/15625)⟩, ⟨areaIndex (1,5,7),true,(476733/1000000)⟩, ⟨areaIndex (4,5,6),false,(549349/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(308433/500000)⟩, ⟨areaIndex (0,2,9),true,(73009/500000)⟩, ⟨areaIndex (1,7,9),true,(9489/50000)⟩,
   ⟨areaIndex (0,7,9),true,(10579/62500)⟩, ⟨areaIndex (4,7,9),true,(158317/1000000)⟩, ⟨areaIndex (0,7,8),true,(301277/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 67,[52, 23, 572],⟨areaIndex (3,6,9),true,(13039/31250)⟩⟩, .regular ⟨.polynomial 68,[28, 16, 574],⟨areaIndex (4,5,9),true,(93761/200000)⟩⟩,
   .regular ⟨.polynomial 69,[55, 12, 574],⟨areaIndex (4,6,9),true,(226041/500000)⟩⟩, .regular ⟨.polynomial 36,[23, 577, 575],⟨areaIndex (5,6,9),true,(199769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[567, 61, 30, 616, 622, 505],⟨areaIndex (0,2,6),true,(106257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[568, 62, 31, 617, 50, 23, 9],⟨areaIndex (1,6,7),true,(170401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[566, 2, 25, 32, 540, 592, 589],⟨areaIndex (3,4,6),true,(13383/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[567, 3, 26, 33, 620, 5],⟨areaIndex (4,5,6),true,(382257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[52, 579, 17, 19, 542, 592, 591],⟨areaIndex (3,4,7),true,(10413/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[567, 26, 611, 51, 40, 627, 543],⟨areaIndex (0,4,7),true,(269923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[567, 602, 28, 52, 631, 5, 622],⟨areaIndex (0,6,7),true,(23687/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[566, 34, 19, 613, 24, 4, 8],⟨areaIndex (4,6,7),true,(201047/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(201047/1000000)⟩, ⟨areaIndex (0,6,7),true,(23687/200000)⟩, ⟨areaIndex (0,4,7),true,(269923/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(10413/100000)⟩, ⟨areaIndex (4,5,6),true,(382257/1000000)⟩, ⟨areaIndex (3,4,6),true,(13383/100000)⟩,
   ⟨areaIndex (1,6,7),true,(170401/1000000)⟩, ⟨areaIndex (0,2,6),true,(106257/500000)⟩, ⟨areaIndex (5,6,9),true,(199769/500000)⟩,
   ⟨areaIndex (4,6,9),true,(226041/500000)⟩, ⟨areaIndex (4,5,9),true,(93761/200000)⟩, ⟨areaIndex (3,6,9),true,(13039/31250)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[566, 4, 610, 25, 614, 3, 12],⟨areaIndex (3,6,7),true,(8551/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[567, 5, 611, 26, 564, 11],⟨areaIndex (5,6,9),false,(540497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[565, 10, 35, 612, 639, 581, 580],⟨areaIndex (0,2,6),false,(183673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[566, 11, 36, 613, 566],⟨areaIndex (1,6,9),false,(55991/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[567, 12, 37, 614, 573, 564, 46],⟨areaIndex (2,4,6),false,(731209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[565, 44, 45, 608, 518, 630],⟨areaIndex (0,5,8),true,(97873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[566, 45, 46, 609, 612, 601, 51],⟨areaIndex (3,8,9),true,(289371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 7, 31, 611, 644, 50, 640],⟨areaIndex (0,1,7),true,(60161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[22, 593, 1, 601, 584, 580],⟨areaIndex (0,8,9),false,(375277/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[7, 593, 595, 41, 522, 16, 28],⟨areaIndex (0,2,7),true,(251747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,1,2, false⟩,[8, 594, 596, 42, 454, 44, 627],⟨areaIndex (1,2,7),true,(84067/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[9, 595, 597, 43, 56, 22],⟨areaIndex (3,7,9),true,(38389/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(38389/250000)⟩, ⟨areaIndex (1,2,7),true,(84067/500000)⟩, ⟨areaIndex (0,2,7),true,(251747/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(375277/500000)⟩, ⟨areaIndex (0,1,7),true,(60161/500000)⟩, ⟨areaIndex (3,8,9),true,(289371/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(97873/500000)⟩, ⟨areaIndex (2,4,6),false,(731209/1000000)⟩, ⟨areaIndex (1,6,9),false,(55991/125000)⟩,
   ⟨areaIndex (0,2,6),false,(183673/500000)⟩, ⟨areaIndex (5,6,9),false,(540497/1000000)⟩, ⟨areaIndex (3,6,7),true,(8551/50000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[10, 596, 598, 44, 22, 21],⟨areaIndex (4,7,9),true,(158451/1000000)⟩⟩, .regular ⟨.polynomial 76,[39, 34, 1],⟨areaIndex (0,3,9),true,(59093/125000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 35, 1],⟨areaIndex (0,4,9),true,(298819/500000)⟩⟩, .regular ⟨.polynomial 81,[53, 46, 23],⟨areaIndex (0,5,9),true,(182529/250000)⟩⟩,
   .regular ⟨.polynomial 42,[46, 36, 3],⟨areaIndex (1,4,9),true,(25599/50000)⟩⟩, .regular ⟨.polynomial 43,[627, 23, 49],⟨areaIndex (1,5,7),true,(476939/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[628, 51, 26],⟨areaIndex (1,5,9),true,(774113/1000000)⟩⟩, .regular ⟨.polynomial 45,[612, 12, 604],⟨areaIndex (3,5,9),true,(475371/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 8, 604],⟨areaIndex (3,6,9),true,(52197/125000)⟩⟩, .regular ⟨.polynomial 47,[658, 645, 654, 651, 18],⟨areaIndex (0,1,4),true,(111699/500000)⟩⟩,
   .regular ⟨.polynomial 52,[630, 35, 628, 627, 534],⟨areaIndex (2,4,9),true,(31643/250000)⟩⟩, .regular ⟨.polynomial 53,[596, 583, 536, 62, 648],⟨areaIndex (2,5,8),false,(280277/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(280277/1000000)⟩, ⟨areaIndex (2,4,9),true,(31643/250000)⟩, ⟨areaIndex (0,1,4),true,(111699/500000)⟩,
   ⟨areaIndex (3,6,9),true,(52197/125000)⟩, ⟨areaIndex (3,5,9),true,(475371/1000000)⟩, ⟨areaIndex (1,5,9),true,(774113/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(476939/1000000)⟩, ⟨areaIndex (1,4,9),true,(25599/50000)⟩, ⟨areaIndex (0,5,9),true,(182529/250000)⟩,
   ⟨areaIndex (0,4,9),true,(298819/500000)⟩, ⟨areaIndex (0,3,9),true,(59093/125000)⟩, ⟨areaIndex (4,7,9),true,(158451/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 54,[537, 611, 18, 52, 42],⟨areaIndex (2,5,8),true,(150839/1000000)⟩⟩, .regular ⟨.polynomial 56,[630, 618, 0, 623, 537],⟨areaIndex (4,5,8),true,(96409/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[659, 34, 57, 636, 22],⟨areaIndex (0,5,6),true,(62779/500000)⟩⟩, .regular ⟨.polynomial 58,[640, 614, 42, 620, 591],⟨areaIndex (3,7,8),true,(39189/200000)⟩⟩,
   .regular ⟨.polynomial 10,[631, 615, 629, 2, 4],⟨areaIndex (4,7,8),true,(90601/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 613, 8, 615, 27],⟨areaIndex (3,7,9),true,(153643/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[640, 15, 38, 8, 11, 654, 605],⟨areaIndex (1,6,9),true,(17613/62500)⟩⟩, .regular ⟨.polynomial 60,[615, 656, 617, 655, 39, 33, 605],⟨areaIndex (5,6,7),true,(106797/500000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 665, 13, 656, 15, 5, 598],⟨areaIndex (0,6,9),true,(102761/500000)⟩⟩, .regular ⟨.polynomial 72,[641, 15, 631, 22, 638, 647, 545],⟨areaIndex (1,4,7),true,(32761/200000)⟩⟩,
   .regular ⟨.polynomial 79,[580, 634, 629, 24, 20, 638, 608],⟨areaIndex (2,3,7),true,(99557/1000000)⟩⟩, .regular ⟨.polynomial 21,[29, 635, 620, 25, 19, 636, 26],⟨areaIndex (2,5,7),true,(29183/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(29183/200000)⟩, ⟨areaIndex (2,3,7),true,(99557/1000000)⟩, ⟨areaIndex (1,4,7),true,(32761/200000)⟩,
   ⟨areaIndex (0,6,9),true,(102761/500000)⟩, ⟨areaIndex (5,6,7),true,(106797/500000)⟩, ⟨areaIndex (1,6,9),true,(17613/62500)⟩,
   ⟨areaIndex (3,7,9),true,(153643/1000000)⟩, ⟨areaIndex (4,7,8),true,(90601/500000)⟩, ⟨areaIndex (3,7,8),true,(39189/200000)⟩,
   ⟨areaIndex (0,5,6),true,(62779/500000)⟩, ⟨areaIndex (4,5,8),true,(96409/1000000)⟩, ⟨areaIndex (2,5,8),true,(150839/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 73,[16, 639, 49, 632, 642, 10, 548],⟨areaIndex (4,8,9),true,(11183/40000)⟩⟩, .regular ⟨.polynomial 22,[15, 45, 661, 18, 670, 47, 609],⟨areaIndex (1,4,6),true,(233011/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[551, 622, 51, 39, 57, 6, 610],⟨areaIndex (2,6,7),true,(4799/31250)⟩⟩, .regular ⟨.polynomial 24,[669, 626, 664, 640, 552, 10, 599],⟨areaIndex (0,7,8),true,(150657/500000)⟩⟩,
   .regular ⟨.polynomial 26,[586, 626, 638, 61, 665, 10, 617],⟨areaIndex (4,7,9),true,(19817/125000)⟩⟩, .regular ⟨.polynomial 27,[666, 625, 14, 0, 665, 627, 58],⟨areaIndex (0,7,9),true,(84733/500000)⟩⟩,
   .regular ⟨.polynomial 28,[653, 626, 652, 1, 4, 628, 59],⟨areaIndex (1,7,9),true,(189953/1000000)⟩⟩, .regular ⟨.polynomial 30,[615, 1, 629],⟨areaIndex (0,5,7),false,(77083/125000)⟩⟩,
   .regular ⟨.polynomial 75,[610, 6, 654],⟨areaIndex (4,5,6),false,(274597/500000)⟩⟩, .regular ⟨.polynomial 32,[655, 51, 13],⟨areaIndex (1,5,7),true,(95399/200000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 610, 633],⟨areaIndex (1,7,8),true,(121123/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 647, 633],⟨areaIndex (2,5,9),true,(66383/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(66383/200000)⟩, ⟨areaIndex (1,7,8),true,(121123/500000)⟩, ⟨areaIndex (1,5,7),true,(95399/200000)⟩,
   ⟨areaIndex (4,5,6),false,(274597/500000)⟩, ⟨areaIndex (0,5,7),false,(77083/125000)⟩, ⟨areaIndex (1,7,9),true,(189953/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(84733/500000)⟩, ⟨areaIndex (4,7,9),true,(19817/125000)⟩, ⟨areaIndex (0,7,8),true,(150657/500000)⟩,
   ⟨areaIndex (2,6,7),true,(4799/31250)⟩, ⟨areaIndex (1,4,6),true,(233011/1000000)⟩, ⟨areaIndex (4,8,9),true,(11183/40000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 34,[641, 20, 635],⟨areaIndex (3,5,7),true,(76389/200000)⟩⟩, .regular ⟨.polynomial 67,[48, 19, 633],⟨areaIndex (3,6,9),true,(417663/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 13, 635],⟨areaIndex (4,5,9),true,(58623/125000)⟩⟩, .regular ⟨.polynomial 69,[51, 10, 635],⟨areaIndex (4,6,9),true,(452583/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 638, 636],⟨areaIndex (5,6,9),true,(199797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[628, 57, 26, 677, 683, 566],⟨areaIndex (0,2,6),true,(42541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[629, 58, 27, 678, 46, 20, 8],⟨areaIndex (1,6,7),true,(170529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[627, 2, 22, 28, 601, 653, 650],⟨areaIndex (3,4,6),true,(26767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[628, 3, 23, 29, 681, 5],⟨areaIndex (4,5,6),true,(191213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[48, 640, 15, 17, 603, 653, 652],⟨areaIndex (3,4,7),true,(26033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[628, 23, 672, 47, 36, 688, 604],⟨areaIndex (0,4,7),true,(269943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,6, true⟩,[628, 663, 25, 48, 692, 5, 683],⟨areaIndex (0,6,7),true,(29621/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(29621/250000)⟩, ⟨areaIndex (0,4,7),true,(269943/1000000)⟩, ⟨areaIndex (3,4,7),true,(26033/250000)⟩,
   ⟨areaIndex (4,5,6),true,(191213/500000)⟩, ⟨areaIndex (3,4,6),true,(26767/200000)⟩, ⟨areaIndex (1,6,7),true,(170529/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(42541/200000)⟩, ⟨areaIndex (5,6,9),true,(199797/500000)⟩, ⟨areaIndex (4,6,9),true,(452583/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(58623/125000)⟩, ⟨areaIndex (3,6,9),true,(417663/1000000)⟩, ⟨areaIndex (3,5,7),true,(76389/200000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[627, 30, 17, 674, 22, 4, 8],⟨areaIndex (4,6,7),true,(201189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[627, 4, 671, 23, 675, 3, 12],⟨areaIndex (3,6,7),true,(17111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[628, 5, 672, 24, 625, 11],⟨areaIndex (5,6,9),false,(540311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,0,2, true⟩,[626, 10, 32, 673, 700, 642, 641],⟨areaIndex (0,2,6),false,(73459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,1,9, true⟩,[627, 11, 33, 674, 627],⟨areaIndex (1,6,9),false,(6998/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[628, 12, 34, 675, 634, 625, 42],⟨areaIndex (2,4,6),false,(182799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[626, 40, 41, 669, 579, 691],⟨areaIndex (0,5,8),true,(196057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[627, 41, 42, 670, 673, 662, 47],⟨areaIndex (3,8,9),true,(36183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,0,1, false⟩,[2, 7, 29, 672, 705, 46, 701],⟨areaIndex (0,1,7),true,(60193/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[6, 653, 655, 37, 49, 19],⟨areaIndex (3,7,9),true,(153711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[7, 654, 656, 38, 19, 18],⟨areaIndex (4,7,9),true,(79311/500000)⟩⟩, .regular ⟨.polynomial 41,[12, 29, 0],⟨areaIndex (0,4,9),true,(598031/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(598031/1000000)⟩, ⟨areaIndex (4,7,9),true,(79311/500000)⟩, ⟨areaIndex (3,7,9),true,(153711/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(60193/500000)⟩, ⟨areaIndex (3,8,9),true,(36183/125000)⟩, ⟨areaIndex (0,5,8),true,(196057/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(182799/250000)⟩, ⟨areaIndex (1,6,9),false,(6998/15625)⟩, ⟨areaIndex (0,2,6),false,(73459/200000)⟩,
   ⟨areaIndex (5,6,9),false,(540311/1000000)⟩, ⟨areaIndex (3,6,7),true,(17111/100000)⟩, ⟨areaIndex (4,6,7),true,(201189/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 81,[45, 39, 19],⟨areaIndex (0,5,9),true,(365337/500000)⟩⟩, .regular ⟨.polynomial 42,[39, 30, 2],⟨areaIndex (1,4,9),true,(25619/50000)⟩⟩,
   .regular ⟨.polynomial 82,[684, 43, 21],⟨areaIndex (1,5,9),true,(387201/500000)⟩⟩, .regular ⟨.polynomial 45,[668, 7, 660],⟨areaIndex (3,5,9),true,(59433/125000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 6, 660],⟨areaIndex (3,6,9),true,(417821/1000000)⟩⟩, .regular ⟨.polynomial 84,[16, 6, 661],⟨areaIndex (4,6,9),true,(452811/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[715, 702, 711, 708, 14],⟨areaIndex (0,1,4),true,(223429/1000000)⟩⟩, .regular ⟨.polynomial 53,[652, 639, 592, 53, 704],⟨areaIndex (2,5,8),false,(280241/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[593, 667, 13, 44, 36],⟨areaIndex (2,5,8),true,(75527/500000)⟩⟩, .regular ⟨.polynomial 56,[686, 674, 0, 679, 593],⟨areaIndex (4,5,8),true,(96431/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[715, 29, 49, 692, 17],⟨areaIndex (0,5,6),true,(125651/1000000)⟩⟩, .regular ⟨.polynomial 58,[696, 670, 36, 676, 647],⟨areaIndex (3,7,8),true,(196019/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(196019/1000000)⟩, ⟨areaIndex (0,5,6),true,(125651/1000000)⟩, ⟨areaIndex (4,5,8),true,(96431/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(75527/500000)⟩, ⟨areaIndex (2,5,8),false,(280241/1000000)⟩, ⟨areaIndex (0,1,4),true,(223429/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(452811/1000000)⟩, ⟨areaIndex (3,6,9),true,(417821/1000000)⟩, ⟨areaIndex (3,5,9),true,(59433/125000)⟩,
   ⟨areaIndex (1,5,9),true,(387201/500000)⟩, ⟨areaIndex (1,4,9),true,(25619/50000)⟩, ⟨areaIndex (0,5,9),true,(365337/500000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 10,[687, 671, 685, 2, 4],⟨areaIndex (4,7,8),true,(11327/62500)⟩⟩, .regular ⟨.polynomial 12,[9, 669, 8, 671, 22],⟨areaIndex (3,7,9),true,(76877/500000)⟩⟩,
   .regular ⟨.polynomial 85,[35, 670, 8, 672, 23],⟨areaIndex (4,7,9),true,(79331/500000)⟩⟩, .regular ⟨.polynomial 59,[697, 15, 34, 8, 12, 711, 662],⟨areaIndex (1,6,9),true,(281923/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[672, 713, 674, 712, 35, 29, 662],⟨areaIndex (5,6,7),true,(106811/500000)⟩⟩, .regular ⟨.polynomial 15,[38, 722, 14, 713, 15, 6, 655],⟨areaIndex (0,6,9),true,(51421/250000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 693, 42, 686, 696, 8, 602],⟨areaIndex (4,8,9),true,(279653/1000000)⟩⟩, .regular ⟨.polynomial 74,[727, 677, 705, 18, 22, 15, 654],⟨areaIndex (0,3,7),true,(15021/100000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 39, 716, 17, 725, 41, 664],⟨areaIndex (1,4,6),true,(233089/1000000)⟩⟩, .regular ⟨.polynomial 27,[718, 677, 10, 6, 717, 679, 48],⟨areaIndex (0,7,9),true,(16957/100000)⟩⟩,
   .regular ⟨.polynomial 28,[705, 678, 704, 7, 1, 680, 49],⟨areaIndex (1,7,9),true,(190041/1000000)⟩⟩, .regular ⟨.polynomial 83,[608, 667, 47],⟨areaIndex (0,2,9),true,(29357/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(29357/200000)⟩, ⟨areaIndex (1,7,9),true,(190041/1000000)⟩, ⟨areaIndex (0,7,9),true,(16957/100000)⟩,
   ⟨areaIndex (1,4,6),true,(233089/1000000)⟩, ⟨areaIndex (0,3,7),true,(15021/100000)⟩, ⟨areaIndex (4,8,9),true,(279653/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(51421/250000)⟩, ⟨areaIndex (5,6,7),true,(106811/500000)⟩, ⟨areaIndex (1,6,9),true,(281923/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(79331/500000)⟩, ⟨areaIndex (3,7,9),true,(76877/500000)⟩, ⟨areaIndex (4,7,8),true,(11327/62500)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 86,[4, 2, 10],⟨areaIndex (0,3,9),true,(236767/500000)⟩⟩, .regular ⟨.polynomial 29,[14, 37, 8],⟨areaIndex (0,5,7),true,(457757/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[712, 3, 12],⟨areaIndex (1,3,9),true,(87359/200000)⟩⟩, .regular ⟨.polynomial 32,[709, 44, 10],⟨areaIndex (1,5,7),true,(477151/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[710, 12, 47],⟨areaIndex (1,5,9),true,(774517/1000000)⟩⟩, .regular ⟨.polynomial 34,[694, 17, 688],⟨areaIndex (3,5,7),true,(382019/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[40, 16, 686],⟨areaIndex (3,6,9),true,(52233/125000)⟩⟩, .regular ⟨.polynomial 35,[21, 18, 690],⟨areaIndex (4,5,7),true,(370663/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 13, 689],⟨areaIndex (4,5,9),true,(117271/250000)⟩⟩, .regular ⟨.polynomial 36,[16, 691, 689],⟨areaIndex (5,6,9),true,(199811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[681, 49, 23, 730, 736, 619],⟨areaIndex (0,2,6),true,(133/625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,5, false⟩,[679, 1, 17, 24, 679],⟨areaIndex (0,5,6),false,(8557/31250)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(8557/31250)⟩, ⟨areaIndex (0,2,6),true,(133/625)⟩, ⟨areaIndex (5,6,9),true,(199811/500000)⟩,
   ⟨areaIndex (4,5,9),true,(117271/250000)⟩, ⟨areaIndex (4,5,7),true,(370663/1000000)⟩, ⟨areaIndex (3,6,9),true,(52233/125000)⟩,
   ⟨areaIndex (3,5,7),true,(382019/1000000)⟩, ⟨areaIndex (1,5,9),true,(774517/1000000)⟩, ⟨areaIndex (1,5,7),true,(477151/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(87359/200000)⟩, ⟨areaIndex (0,5,7),true,(457757/1000000)⟩, ⟨areaIndex (0,3,9),true,(236767/500000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[680, 2, 18, 25, 733, 3],⟨areaIndex (4,5,6),true,(23907/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,5,9, false⟩,[675, 0, 719, 16, 672, 4],⟨areaIndex (5,6,9),false,(540217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[670, 28, 29, 713, 623, 735],⟨areaIndex (0,5,8),true,(49061/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,2, false⟩,[1, 695, 697, 22, 624, 4, 15],⟨areaIndex (0,2,7),true,(126177/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(126177/500000)⟩, ⟨areaIndex (0,5,8),true,(49061/250000)⟩, ⟨areaIndex (5,6,9),false,(540217/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(23907/62500)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(126177/500000)⟩, ⟨areaIndex (0,3,9),true,(236767/500000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(125651/1000000)⟩, ⟨areaIndex (0,5,6),false,(8557/31250)⟩,
   ⟨areaIndex (0,5,7),true,(457757/1000000)⟩, ⟨areaIndex (0,5,8),true,(49061/250000)⟩, ⟨areaIndex (0,7,9),true,(16957/100000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(87359/200000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(477151/1000000)⟩, ⟨areaIndex (1,5,9),true,(774517/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(382019/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(52233/125000)⟩, ⟨areaIndex (4,5,6),true,(23907/62500)⟩,
   ⟨areaIndex (4,5,7),true,(370663/1000000)⟩, ⟨areaIndex (5,6,9),true,(199811/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmmStage0
