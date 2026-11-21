module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHHLpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1499/12500),(937383/4000000)), ((26521/250000),(16637/62500)), ((1388479/2000000),(881577/1000000)), ((10314/15625),(907/1000)), ((26521/250000),(16637/62500)), ((824241/1000000),(498283/500000)), ((49771/250000),(84723/200000)), ((16023/50000),(20211/40000)), ((63759/125000),(17711/25000)), ((61241/200000),(7924/15625)), ((272291/500000),(352143/500000)), ((616853/1000000),(425173/500000)), ((420369/500000),(1)), ((1499/12500),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,3,6) true,
   Bracket.fact (6,7,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (1,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(272733987539/500000000000)⟩, ⟨areaIndex (4,6,9),false,(108928183/195312500)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,6),false,(7485033483/12500000000)⟩, ⟨areaIndex (2,6,8),false,(261770259359/500000000000)⟩, ⟨areaIndex (2,4,9),false,(2023805126451/4000000000000)⟩,
   ⟨areaIndex (2,4,8),false,(510182176803/1000000000000)⟩, ⟨areaIndex (2,3,6),false,(27154293293/40000000000)⟩, ⟨areaIndex (2,3,5),false,(934385744943/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(1678435077/2000000000)⟩, ⟨areaIndex (1,5,9),false,(463477078289/500000000000)⟩, ⟨areaIndex (1,4,9),false,(223479/250000)⟩,
   ⟨areaIndex (1,4,8),false,(299101/500000)⟩, ⟨areaIndex (1,4,7),false,(150589/250000)⟩, ⟨areaIndex (1,3,9),false,(4397396283/6250000000)⟩,
   ⟨areaIndex (1,3,4),false,(223479/250000)⟩, ⟨areaIndex (1,2,8),false,(329718685289/500000000000)⟩, ⟨areaIndex (1,2,4),false,(775493/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(438323/500000)⟩, ⟨areaIndex (0,5,7),false,(7763138653/12500000000)⟩,
   ⟨areaIndex (0,4,9),false,(11001/12500)⟩, ⟨areaIndex (0,4,8),false,(141777845627/250000000000)⟩, ⟨areaIndex (0,4,7),false,(30186100863/50000000000)⟩,
   ⟨areaIndex (0,3,5),false,(438323/500000)⟩, ⟨areaIndex (0,3,4),false,(12855874519/15625000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,8,9),true,(279/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(639451/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(19345278463/62500000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(358994212413/2000000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(26521/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(9756836427/12500000000)⟩, ⟨areaIndex (1,3,4),true,(45863/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(10485622779/80000000000)⟩, ⟨areaIndex (1,2,4),true,(171219/400000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(642492670071/2000000000000)⟩,
   ⟨areaIndex (0,5,6),true,(117438705951/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(3145376953703/8000000000000)⟩, ⟨areaIndex (0,2,5),true,(3276228667299/8000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(4451262065887/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(61866439519/125000000000)⟩, ⟨areaIndex (0,1,9),true,(630133131/6250000000)⟩,
   ⟨areaIndex (0,1,8),true,(29505728453/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(26521/250000)⟩, ⟨areaIndex (0,1,3),true,(2769125481/15625000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (272733987539/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (108928183/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (7485033483/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,8) false false
      [((-1),[6, 11]), ((1),[2, 11]), ((1),[7, 10]), ((-1),[2, 7])] (261770259359/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (2023805126451/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (510182176803/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (27154293293/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934385744943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1678435077/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (463477078289/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (223479/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (299101/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (150589/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (4397396283/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (223479/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (329718685289/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (775493/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (438323/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (7763138653/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (11001/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (141777845627/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (30186100863/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (438323/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12855874519/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (639451/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (19345278463/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (358994212413/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (9756836427/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (45863/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (10485622779/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (171219/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (642492670071/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (117438705951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (3145376953703/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3276228667299/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4451262065887/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61866439519/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (630133131/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (29505728453/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (26521/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2769125481/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,8) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,6,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 1 4 5 6

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 2 4 5 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 4 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 4 5 6 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 6 1 2 3 4

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 9 1 3 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 3 4 6 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 3 5 6 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 0 3 6 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 4 0 5 6 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 4 0 6 7 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 4 3 5 6 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 3 4 5 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 7 0 3 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 5 0 2 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 3 5 2 4 6 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 9 0 1 3 6

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 9 0 1 4 6

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 6 7 0 1 4 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 6 7 0 2 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 0 3 4 6

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 1 3 4 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,4,6,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,6,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,4,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,4,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,6,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,4,6,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,4,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,6,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (4,6,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (5,6,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (0,2,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,5) 6

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,8,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (3,4,6) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (3,6,9) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨3,5,6,8,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 5 6 0 4 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,5,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def terms70 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms71 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation72 : Relation := .fan (1,2,4) 6

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (2,3,6) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,5,6) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (3,5,9) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 6 0 4 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 8 2 3 5 6

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,4,6,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,4,8) 6

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   clause70_holds S hs,
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 65, 57],⟨areaIndex (1,2,3),true,(31707/100000)⟩⟩, .regular ⟨.polynomial 1,[70, 60, 50],⟨areaIndex (1,2,8),true,(31707/100000)⟩⟩,
   .regular ⟨.polynomial 2,[77, 73, 75, 74, 22],⟨areaIndex (0,6,9),true,(121509/1000000)⟩⟩, .regular ⟨.polynomial 3,[87, 52, 85, 57, 9],⟨areaIndex (0,2,7),true,(21637/125000)⟩⟩,
   .regular ⟨.polynomial 4,[74, 53, 2, 58, 10],⟨areaIndex (1,2,7),true,(5433/40000)⟩⟩, .regular ⟨.polynomial 5,[63, 54, 61, 59, 11],⟨areaIndex (2,3,7),true,(159227/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[98, 52, 85, 73, 31],⟨areaIndex (1,3,6),true,(74807/500000)⟩⟩, .regular ⟨.polynomial 7,[99, 52, 88, 72, 22],⟨areaIndex (0,3,7),true,(63757/500000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 49, 87, 52, 11],⟨areaIndex (0,3,8),true,(30557/250000)⟩⟩, .regular ⟨.polynomial 9,[76, 50, 2, 53, 12],⟨areaIndex (1,3,8),true,(34301/250000)⟩⟩,
   .regular ⟨.polynomial 10,[101, 56, 91, 73, 25],⟨areaIndex (0,4,6),true,(108933/1000000)⟩⟩, .regular ⟨.polynomial 11,[95, 58, 88, 69, 36],⟨areaIndex (2,4,5),true,(17667/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(17667/125000)⟩, ⟨areaIndex (0,4,6),true,(108933/1000000)⟩, ⟨areaIndex (1,3,8),true,(34301/250000)⟩,
   ⟨areaIndex (0,3,8),true,(30557/250000)⟩, ⟨areaIndex (0,3,7),true,(63757/500000)⟩, ⟨areaIndex (1,3,6),true,(74807/500000)⟩,
   ⟨areaIndex (2,3,7),true,(159227/1000000)⟩, ⟨areaIndex (1,2,7),true,(5433/40000)⟩, ⟨areaIndex (0,2,7),true,(21637/125000)⟩,
   ⟨areaIndex (0,6,9),true,(121509/1000000)⟩, ⟨areaIndex (1,2,8),true,(31707/100000)⟩, ⟨areaIndex (1,2,3),true,(31707/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[96, 56, 93, 65, 21],⟨areaIndex (0,4,8),true,(292381/1000000)⟩⟩, .regular ⟨.polynomial 13,[90, 45, 89, 48, 35],⟨areaIndex (4,5,9),true,(129059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[100, 66, 90, 82, 25],⟨areaIndex (0,2,9),true,(25917/250000)⟩⟩, .regular ⟨.polynomial 15,[88, 43, 12, 45, 15],⟨areaIndex (0,7,9),true,(869/6250)⟩⟩,
   .regular ⟨.polynomial 16,[58, 44, 56, 46, 16],⟨areaIndex (3,7,9),true,(319/3125)⟩⟩, .regular ⟨.polynomial 17,[81, 96, 54, 109, 80, 97, 42],⟨areaIndex (1,5,6),true,(110467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 97, 55, 103, 69, 99, 42],⟨areaIndex (2,4,6),true,(70561/500000)⟩⟩, .regular ⟨.polynomial 19,[54, 97, 51, 99, 5, 10, 44],⟨areaIndex (5,8,9),true,(2018/15625)⟩⟩,
   .regular ⟨.polynomial 20,[47, 97, 0, 9, 51, 7, 41],⟨areaIndex (5,6,8),true,(69079/500000)⟩⟩, .regular ⟨.polynomial 21,[20, 10, 79, 110, 91, 100, 36],⟨areaIndex (0,2,6),true,(38843/250000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 6, 67, 108, 87, 98, 35],⟨areaIndex (0,3,9),true,(32323/100000)⟩⟩, .regular ⟨.polynomial 23,[77, 13, 72, 90, 76, 88, 41],⟨areaIndex (4,7,8),true,(38527/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(38527/250000)⟩, ⟨areaIndex (0,3,9),true,(32323/100000)⟩, ⟨areaIndex (0,2,6),true,(38843/250000)⟩,
   ⟨areaIndex (5,6,8),true,(69079/500000)⟩, ⟨areaIndex (5,8,9),true,(2018/15625)⟩, ⟨areaIndex (2,4,6),true,(70561/500000)⟩,
   ⟨areaIndex (1,5,6),true,(110467/1000000)⟩, ⟨areaIndex (3,7,9),true,(319/3125)⟩, ⟨areaIndex (0,7,9),true,(869/6250)⟩,
   ⟨areaIndex (0,2,9),true,(25917/250000)⟩, ⟨areaIndex (4,5,9),true,(129059/1000000)⟩, ⟨areaIndex (0,4,8),true,(292381/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 91, 57, 17, 58, 89, 38],⟨areaIndex (4,6,7),true,(153649/1000000)⟩⟩, .regular ⟨.polynomial 25,[53, 91, 55, 18, 56, 90, 39],⟨areaIndex (5,6,7),true,(159827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[105, 88, 66, 117, 3, 89, 41],⟨areaIndex (0,6,9),true,(138939/1000000)⟩⟩, .regular ⟨.polynomial 27,[58, 118, 0, 91, 100, 90, 38],⟨areaIndex (0,5,6),true,(121799/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[100, 90, 56, 119, 12, 91, 41],⟨areaIndex (0,6,9),true,(72497/500000)⟩⟩, .regular ⟨.polynomial 29,[60, 96, 69, 93, 71, 92, 40],⟨areaIndex (3,5,6),true,(295401/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[66, 85, 60, 88, 16, 24, 38],⟨areaIndex (4,7,9),true,(100323/1000000)⟩⟩, .regular ⟨.polynomial 31,[112, 80, 75, 27, 22, 85, 53],⟨areaIndex (2,3,7),true,(81119/500000)⟩⟩,
   .regular ⟨.polynomial 32,[116, 75, 85, 112, 114, 79, 40],⟨areaIndex (0,4,8),true,(60347/200000)⟩⟩, .regular ⟨.polynomial 33,[14, 76, 83, 80, 86, 3, 41],⟨areaIndex (4,6,8),true,(130019/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[126, 65, 113, 95, 123, 76, 53],⟨areaIndex (1,3,6),true,(32789/200000)⟩⟩, .regular ⟨.polynomial 35,[126, 66, 98, 108, 124, 21, 45],⟨areaIndex (0,4,6),true,(57253/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(57253/500000)⟩, ⟨areaIndex (1,3,6),true,(32789/200000)⟩, ⟨areaIndex (4,6,8),true,(130019/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(60347/200000)⟩, ⟨areaIndex (2,3,7),true,(81119/500000)⟩, ⟨areaIndex (4,7,9),true,(100323/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(295401/1000000)⟩, ⟨areaIndex (0,6,9),true,(72497/500000)⟩, ⟨areaIndex (0,5,6),true,(121799/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(138939/1000000)⟩, ⟨areaIndex (5,6,7),true,(159827/1000000)⟩, ⟨areaIndex (4,6,7),true,(153649/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[127, 64, 98, 108, 122, 11, 57],⟨areaIndex (1,6,7),true,(25537/250000)⟩⟩, .regular ⟨.polynomial 37,[121, 65, 89, 109, 22, 12, 58],⟨areaIndex (2,6,7),true,(53189/500000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 66, 2, 21, 117, 7, 41],⟨areaIndex (0,7,9),true,(71443/500000)⟩⟩, .regular ⟨.polynomial 39,[106, 67, 102, 22, 4, 8, 42],⟨areaIndex (1,7,9),true,(19661/125000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 112, 15],⟨areaIndex (0,4,7),true,(72231/200000)⟩⟩, .regular ⟨.polynomial 41,[36, 106, 9],⟨areaIndex (1,2,3),true,(391063/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[107, 2, 25],⟨areaIndex (1,3,9),true,(22023/62500)⟩⟩, .regular ⟨.polynomial 43,[106, 103, 9],⟨areaIndex (1,4,8),true,(316019/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 7, 18],⟨areaIndex (1,5,7),true,(186221/500000)⟩⟩, .regular ⟨.polynomial 45,[103, 100, 50],⟨areaIndex (3,4,9),true,(35131/125000)⟩⟩,
   .regular ⟨.polynomial 46,[100, 95, 22],⟨areaIndex (2,4,8),true,(85027/250000)⟩⟩, .regular ⟨.polynomial 47,[101, 95, 16],⟨areaIndex (2,4,9),true,(286323/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(286323/1000000)⟩, ⟨areaIndex (2,4,8),true,(85027/250000)⟩, ⟨areaIndex (3,4,9),true,(35131/125000)⟩,
   ⟨areaIndex (1,5,7),true,(186221/500000)⟩, ⟨areaIndex (1,4,8),true,(316019/1000000)⟩, ⟨areaIndex (1,3,9),true,(22023/62500)⟩,
   ⟨areaIndex (1,2,3),true,(391063/1000000)⟩, ⟨areaIndex (0,4,7),true,(72231/200000)⟩, ⟨areaIndex (1,7,9),true,(19661/125000)⟩,
   ⟨areaIndex (0,7,9),true,(71443/500000)⟩, ⟨areaIndex (2,6,7),true,(53189/500000)⟩, ⟨areaIndex (1,6,7),true,(25537/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[10, 97, 77],⟨areaIndex (2,6,8),true,(146189/500000)⟩⟩, .regular ⟨.polynomial 49,[93, 90, 15],⟨areaIndex (3,4,6),true,(316019/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[94, 89, 26],⟨areaIndex (3,4,7),true,(85027/250000)⟩⟩, .regular ⟨.polynomial 51,[94, 92, 30],⟨areaIndex (3,5,6),true,(162079/500000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 21, 80],⟨areaIndex (4,6,9),true,(86743/250000)⟩⟩, .regular ⟨.polynomial 53,[27, 83, 81],⟨areaIndex (5,6,9),true,(345827/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[101],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,2, false⟩,[80, 5, 19, 134, 148, 13, 125],⟨areaIndex (1,2,6),true,(2693/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[80, 4, 28, 135, 144, 121, 11],⟨areaIndex (1,6,7),true,(30661/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[81, 100, 131, 48, 145, 122, 12],⟨areaIndex (1,7,8),true,(131961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[81, 33, 130, 22, 144, 120, 18],⟨areaIndex (1,6,9),true,(202907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[80, 28, 20, 18, 152, 129, 127],⟨areaIndex (1,2,7),true,(36849/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(36849/250000)⟩, ⟨areaIndex (1,6,9),true,(202907/1000000)⟩, ⟨areaIndex (1,7,8),true,(131961/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(30661/250000)⟩, ⟨areaIndex (1,2,6),true,(2693/15625)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (5,6,9),true,(345827/1000000)⟩, ⟨areaIndex (4,6,9),true,(86743/250000)⟩, ⟨areaIndex (3,5,6),true,(162079/500000)⟩,
   ⟨areaIndex (3,4,7),true,(85027/250000)⟩, ⟨areaIndex (3,4,6),true,(316019/1000000)⟩, ⟨areaIndex (2,6,8),true,(146189/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[79, 6, 31, 32, 141, 107, 14],⟨areaIndex (3,4,6),true,(178107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[80, 7, 32, 33, 28, 96, 93],⟨areaIndex (4,6,8),true,(175343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[80, 30, 127, 2, 151, 40, 141],⟨areaIndex (0,6,7),true,(50679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[81, 31, 128, 3, 150, 145, 54],⟨areaIndex (0,7,8),true,(155787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[82, 32, 129, 4, 124, 15, 105],⟨areaIndex (6,7,8),true,(119717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[81, 114, 7, 5, 22, 120, 103],⟨areaIndex (3,7,9),true,(64789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[82, 115, 8, 6, 130, 54, 101],⟨areaIndex (4,5,7),true,(104517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[82, 6, 130, 32, 157, 147, 144],⟨areaIndex (0,5,6),true,(77763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[80, 6, 128, 131, 133, 17, 107],⟨areaIndex (3,6,7),true,(16427/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[80, 16, 10, 132, 83, 71],⟨areaIndex (3,6,9),false,(62821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[80, 16, 11, 52, 26, 105, 102],⟨areaIndex (4,6,8),true,(176203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[80, 115, 24, 127, 164, 163, 162],⟨areaIndex (0,1,8),true,(129931/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(129931/1000000)⟩, ⟨areaIndex (4,6,8),true,(176203/1000000)⟩, ⟨areaIndex (3,6,9),false,(62821/100000)⟩,
   ⟨areaIndex (3,6,7),true,(16427/125000)⟩, ⟨areaIndex (0,5,6),true,(77763/500000)⟩, ⟨areaIndex (4,5,7),true,(104517/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64789/500000)⟩, ⟨areaIndex (6,7,8),true,(119717/1000000)⟩, ⟨areaIndex (0,7,8),true,(155787/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(50679/500000)⟩, ⟨areaIndex (4,6,8),true,(175343/1000000)⟩, ⟨areaIndex (3,4,6),true,(178107/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[81, 116, 25, 128, 155, 152, 149],⟨areaIndex (0,5,8),true,(185821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[82, 117, 26, 129, 91, 90],⟨areaIndex (1,2,8),false,(656529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,4, false⟩,[80, 50, 123, 128, 91, 86],⟨areaIndex (1,4,7),false,(601813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[5, 103, 9, 6, 167, 164, 161],⟨areaIndex (0,1,7),true,(3347/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[77, 104, 45, 51, 160, 54, 61],⟨areaIndex (0,2,7),true,(11779/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[78, 105, 46, 52, 147, 21, 145],⟨areaIndex (1,2,7),true,(20393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,9, false⟩,[78, 106, 108, 52, 151, 49],⟨areaIndex (0,7,9),true,(35761/250000)⟩⟩, .regular ⟨.polynomial 55,[16, 107],⟨areaIndex (0,4,9),true,(87651/125000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 108],⟨areaIndex (0,5,9),true,(87651/125000)⟩⟩, .regular ⟨.polynomial 57,[24, 109],⟨areaIndex (1,4,9),true,(361247/500000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 110],⟨areaIndex (1,5,9),true,(361247/500000)⟩⟩, .regular ⟨.polynomial 59,[6, 19, 132],⟨areaIndex (0,2,8),true,(437251/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(437251/1000000)⟩, ⟨areaIndex (1,5,9),true,(361247/500000)⟩, ⟨areaIndex (1,4,9),true,(361247/500000)⟩,
   ⟨areaIndex (0,5,9),true,(87651/125000)⟩, ⟨areaIndex (0,4,9),true,(87651/125000)⟩, ⟨areaIndex (0,7,9),true,(35761/250000)⟩,
   ⟨areaIndex (1,2,7),true,(20393/125000)⟩, ⟨areaIndex (0,2,7),true,(11779/62500)⟩, ⟨areaIndex (0,1,7),true,(3347/31250)⟩,
   ⟨areaIndex (1,4,7),false,(601813/1000000)⟩, ⟨areaIndex (1,2,8),false,(656529/1000000)⟩, ⟨areaIndex (0,5,8),true,(185821/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[108, 163, 16],⟨areaIndex (3,5,6),false,(15703/25000)⟩⟩, .regular ⟨.polynomial 61,[77, 6, 19],⟨areaIndex (0,3,9),true,(50017/125000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 7, 112],⟨areaIndex (0,8,9),true,(391831/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 152, 55],⟨areaIndex (1,2,3),true,(209191/500000)⟩⟩,
   .regular ⟨.polynomial 63,[132, 129, 17],⟨areaIndex (3,4,6),true,(362203/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 23, 117],⟨areaIndex (3,6,9),true,(176997/500000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 11, 9, 27, 110],⟨areaIndex (0,6,9),true,(150261/1000000)⟩⟩, .regular ⟨.polynomial 7,[183, 40, 172, 156, 106],⟨areaIndex (0,3,7),true,(139629/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[158, 133, 57, 135, 7],⟨areaIndex (1,3,8),true,(69921/500000)⟩⟩, .regular ⟨.polynomial 66,[136, 3, 135, 134, 8],⟨areaIndex (3,8,9),true,(99751/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[185, 5, 175, 157, 109],⟨areaIndex (0,4,6),true,(23037/200000)⟩⟩, .regular ⟨.polynomial 67,[179, 130, 172, 48, 117],⟨areaIndex (2,4,5),true,(73509/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(73509/500000)⟩, ⟨areaIndex (0,4,6),true,(23037/200000)⟩, ⟨areaIndex (3,8,9),true,(99751/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(69921/500000)⟩, ⟨areaIndex (0,3,7),true,(139629/1000000)⟩, ⟨areaIndex (0,6,9),true,(150261/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(176997/500000)⟩, ⟨areaIndex (3,4,6),true,(362203/1000000)⟩, ⟨areaIndex (1,2,3),true,(209191/500000)⟩,
   ⟨areaIndex (0,8,9),true,(391831/1000000)⟩, ⟨areaIndex (0,3,9),true,(50017/125000)⟩, ⟨areaIndex (3,5,6),false,(15703/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[173, 128, 16, 131, 118],⟨areaIndex (4,5,9),true,(130241/1000000)⟩⟩, .regular ⟨.polynomial 14,[183, 49, 17, 165, 108],⟨areaIndex (0,2,9),true,(26311/250000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 126, 7, 128, 98],⟨areaIndex (0,7,9),true,(145171/1000000)⟩⟩, .regular ⟨.polynomial 19,[134, 13, 131, 179, 2, 90, 124],⟨areaIndex (5,8,9),true,(7151/50000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 5, 158, 189, 170, 179, 115],⟨areaIndex (0,2,6),true,(42661/250000)⟩⟩, .regular ⟨.polynomial 23,[155, 8, 150, 168, 54, 166, 119],⟨areaIndex (4,7,8),true,(3253/20000)⟩⟩,
   .regular ⟨.polynomial 24,[130, 169, 71, 67, 49, 167, 116],⟨areaIndex (4,6,7),true,(83117/500000)⟩⟩, .regular ⟨.polynomial 25,[131, 169, 133, 68, 49, 168, 117],⟨areaIndex (5,6,7),true,(85277/500000)⟩⟩,
   .regular ⟨.polynomial 28,[41, 22, 132, 195, 5, 167, 29],⟨areaIndex (0,6,9),true,(16051/100000)⟩⟩, .regular ⟨.polynomial 30,[38, 160, 135, 163, 8, 73, 50],⟨areaIndex (4,7,9),true,(105173/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[187, 155, 150, 29, 97, 160, 128],⟨areaIndex (2,3,7),true,(82379/500000)⟩⟩, .regular ⟨.polynomial 32,[191, 150, 60, 187, 23, 154, 52],⟨areaIndex (0,4,8),true,(181061/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(181061/500000)⟩, ⟨areaIndex (2,3,7),true,(82379/500000)⟩, ⟨areaIndex (4,7,9),true,(105173/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(16051/100000)⟩, ⟨areaIndex (5,6,7),true,(85277/500000)⟩, ⟨areaIndex (4,6,7),true,(83117/500000)⟩,
   ⟨areaIndex (4,7,8),true,(3253/20000)⟩, ⟨areaIndex (0,2,6),true,(42661/250000)⟩, ⟨areaIndex (5,8,9),true,(7151/50000)⟩,
   ⟨areaIndex (0,7,9),true,(145171/1000000)⟩, ⟨areaIndex (0,2,9),true,(26311/250000)⟩, ⟨areaIndex (4,5,9),true,(130241/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 68,[0, 54, 140, 40, 21, 145, 129],⟨areaIndex (5,6,8),true,(25017/125000)⟩⟩, .regular ⟨.polynomial 34,[201, 55, 188, 26, 198, 151, 128],⟨areaIndex (1,3,6),true,(180477/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[201, 56, 173, 29, 199, 13, 120],⟨areaIndex (0,4,6),true,(24599/200000)⟩⟩, .regular ⟨.polynomial 37,[195, 139, 63, 48, 13, 8, 132],⟨areaIndex (2,6,7),true,(111651/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[193, 140, 1, 46, 191, 6, 115],⟨areaIndex (0,7,9),true,(30147/200000)⟩⟩, .regular ⟨.polynomial 39,[180, 141, 176, 47, 3, 7, 116],⟨areaIndex (1,7,9),true,(165791/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 179, 7],⟨areaIndex (1,2,3),true,(210451/500000)⟩⟩, .regular ⟨.polynomial 44,[97, 58, 11],⟨areaIndex (1,5,7),true,(80733/200000)⟩⟩,
   .regular ⟨.polynomial 46,[170, 165, 14],⟨areaIndex (2,4,8),true,(6973/20000)⟩⟩, .regular ⟨.polynomial 47,[171, 165, 11],⟨areaIndex (2,4,9),true,(291173/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 167, 53],⟨areaIndex (2,6,8),true,(20273/62500)⟩⟩, .regular ⟨.polynomial 50,[163, 158, 17],⟨areaIndex (3,4,7),true,(6973/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6973/20000)⟩, ⟨areaIndex (2,6,8),true,(20273/62500)⟩, ⟨areaIndex (2,4,9),true,(291173/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(6973/20000)⟩, ⟨areaIndex (1,5,7),true,(80733/200000)⟩, ⟨areaIndex (1,2,3),true,(210451/500000)⟩,
   ⟨areaIndex (1,7,9),true,(165791/1000000)⟩, ⟨areaIndex (0,7,9),true,(30147/200000)⟩, ⟨areaIndex (2,6,7),true,(111651/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(24599/200000)⟩, ⟨areaIndex (1,3,6),true,(180477/1000000)⟩, ⟨areaIndex (5,6,8),true,(25017/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[163, 161, 11],⟨areaIndex (3,5,6),true,(48267/125000)⟩⟩, .regular ⟨.polynomial 69,[164, 27, 21],⟨areaIndex (3,5,9),true,(335771/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 16, 150],⟨areaIndex (4,6,9),true,(364407/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 153, 151],⟨areaIndex (5,6,9),true,(178277/500000)⟩⟩,
   .support 70 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [5, 130] ⟨areaIndex (2,4,6),true,(162601/1000000)⟩, .regular ⟨.polynomial 71,[10],⟨areaIndex (1,2,5),true,(210451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[150, 5, 58, 205, 219, 11, 0],⟨areaIndex (1,2,6),true,(185959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,7, false⟩,[151, 6, 59, 206, 51, 192, 11],⟨areaIndex (1,6,7),true,(132169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[152, 171, 55, 119, 52, 193, 12],⟨areaIndex (1,7,8),true,(137811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[149, 25, 66, 61, 215, 46, 15],⟨areaIndex (1,6,9),true,(4371/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[149, 6, 25, 62, 22, 165, 162],⟨areaIndex (4,6,8),true,(101229/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[149, 24, 196, 53, 220, 30, 210],⟨areaIndex (0,6,7),true,(25851/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(25851/250000)⟩, ⟨areaIndex (4,6,8),true,(101229/500000)⟩, ⟨areaIndex (1,6,9),true,(4371/20000)⟩,
   ⟨areaIndex (1,7,8),true,(137811/1000000)⟩, ⟨areaIndex (1,6,7),true,(132169/1000000)⟩, ⟨areaIndex (1,2,6),true,(185959/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(210451/500000)⟩, ⟨areaIndex (2,4,6),true,(162601/1000000)⟩, ⟨areaIndex (5,6,9),true,(178277/500000)⟩,
   ⟨areaIndex (4,6,9),true,(364407/1000000)⟩, ⟨areaIndex (3,5,9),true,(335771/1000000)⟩, ⟨areaIndex (3,5,6),true,(48267/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[150, 25, 197, 54, 60, 48, 123],⟨areaIndex (0,7,8),true,(166271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[151, 26, 198, 55, 193, 14, 174],⟨areaIndex (6,7,8),true,(31001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[60, 183, 5, 56, 198, 38, 169],⟨areaIndex (4,5,7),true,(6637/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[147, 4, 195, 198, 200, 15, 174],⟨areaIndex (3,6,7),true,(16593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[147, 13, 6, 199, 226, 213, 55],⟨areaIndex (0,5,6),true,(6251/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[148, 14, 7, 200, 151, 139],⟨areaIndex (3,6,9),false,(314021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[147, 182, 21, 194, 156, 155],⟨areaIndex (1,2,8),false,(655699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[148, 183, 22, 195, 190, 18, 176],⟨areaIndex (5,6,8),true,(107391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[144, 6, 189, 28, 195, 50, 46],⟨areaIndex (3,7,9),true,(140801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[56, 1, 182, 184, 206, 25, 13],⟨areaIndex (1,7,8),true,(36199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[57, 2, 183, 185, 20, 52],⟨areaIndex (3,8,9),true,(102127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[5, 171, 2, 7, 235, 232, 229],⟨areaIndex (0,1,7),true,(26781/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(26781/250000)⟩, ⟨areaIndex (3,8,9),true,(102127/1000000)⟩, ⟨areaIndex (1,7,8),true,(36199/250000)⟩,
   ⟨areaIndex (3,7,9),true,(140801/1000000)⟩, ⟨areaIndex (5,6,8),true,(107391/500000)⟩, ⟨areaIndex (1,2,8),false,(655699/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(314021/500000)⟩, ⟨areaIndex (0,5,6),true,(6251/40000)⟩, ⟨areaIndex (3,6,7),true,(16593/125000)⟩,
   ⟨areaIndex (4,5,7),true,(6637/62500)⟩, ⟨areaIndex (6,7,8),true,(31001/250000)⟩, ⟨areaIndex (0,7,8),true,(166271/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[145, 172, 38, 41, 228, 43, 46],⟨areaIndex (0,2,7),true,(192809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[146, 173, 39, 42, 215, 18, 213],⟨areaIndex (1,2,7),true,(104/625)⟩⟩,
   .regular ⟨.polynomial 55,[14, 174],⟨areaIndex (0,4,9),true,(351627/500000)⟩⟩, .regular ⟨.polynomial 56,[15, 175],⟨areaIndex (0,5,9),true,(351627/500000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 176],⟨areaIndex (1,4,9),true,(732019/1000000)⟩⟩, .regular ⟨.polynomial 58,[21, 177],⟨areaIndex (1,5,9),true,(732019/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 17, 199],⟨areaIndex (0,2,8),true,(5651/12500)⟩⟩, .regular ⟨.polynomial 60,[175, 230, 14],⟨areaIndex (3,5,6),false,(627371/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[60, 39, 11],⟨areaIndex (0,3,9),true,(86233/200000)⟩⟩, .regular ⟨.polynomial 0,[7, 218, 46],⟨areaIndex (1,2,3),true,(212079/500000)⟩⟩,
   .regular ⟨.polynomial 72,[27, 217, 29],⟨areaIndex (1,2,4),true,(11039/25000)⟩⟩, .regular ⟨.polynomial 73,[48, 43, 19],⟨areaIndex (2,3,6),true,(409153/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(409153/1000000)⟩, ⟨areaIndex (1,2,4),true,(11039/25000)⟩, ⟨areaIndex (1,2,3),true,(212079/500000)⟩,
   ⟨areaIndex (0,3,9),true,(86233/200000)⟩, ⟨areaIndex (3,5,6),false,(627371/1000000)⟩, ⟨areaIndex (0,2,8),true,(5651/12500)⟩,
   ⟨areaIndex (1,5,9),true,(732019/1000000)⟩, ⟨areaIndex (1,4,9),true,(732019/1000000)⟩, ⟨areaIndex (0,5,9),true,(351627/500000)⟩,
   ⟨areaIndex (0,4,9),true,(351627/500000)⟩, ⟨areaIndex (1,2,7),true,(104/625)⟩, ⟨areaIndex (0,2,7),true,(192809/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 74,[199, 197, 16],⟨areaIndex (3,5,6),true,(200391/500000)⟩⟩, .regular ⟨.polynomial 75,[200, 14, 57],⟨areaIndex (3,5,9),true,(338147/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 17, 186],⟨areaIndex (3,6,9),true,(73309/200000)⟩⟩, .regular ⟨.polynomial 7,[251, 39, 240, 224, 174],⟨areaIndex (0,3,7),true,(141323/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[226, 201, 50, 203, 8],⟨areaIndex (1,3,8),true,(142459/1000000)⟩⟩, .regular ⟨.polynomial 66,[204, 2, 3, 202, 9],⟨areaIndex (3,8,9),true,(104461/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[246, 197, 239, 45, 184],⟨areaIndex (2,4,5),true,(148419/1000000)⟩⟩, .regular ⟨.polynomial 13,[240, 195, 16, 198, 185],⟨areaIndex (4,5,9),true,(8161/62500)⟩⟩,
   .regular ⟨.polynomial 14,[250, 46, 17, 232, 175],⟨areaIndex (0,2,9),true,(26501/250000)⟩⟩, .regular ⟨.polynomial 19,[200, 12, 197, 245, 1, 156, 190],⟨areaIndex (5,8,9),true,(146577/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 55, 224, 255, 11, 245, 181],⟨areaIndex (0,2,6),true,(353/2000)⟩⟩, .regular ⟨.polynomial 23,[221, 6, 216, 234, 50, 232, 185],⟨areaIndex (4,7,8),true,(32829/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(32829/200000)⟩, ⟨areaIndex (0,2,6),true,(353/2000)⟩, ⟨areaIndex (5,8,9),true,(146577/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(26501/250000)⟩, ⟨areaIndex (4,5,9),true,(8161/62500)⟩, ⟨areaIndex (2,4,5),true,(148419/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(104461/1000000)⟩, ⟨areaIndex (1,3,8),true,(142459/1000000)⟩, ⟨areaIndex (0,3,7),true,(141323/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(73309/200000)⟩, ⟨areaIndex (3,5,9),true,(338147/1000000)⟩, ⟨areaIndex (3,5,6),true,(200391/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[196, 235, 62, 58, 45, 233, 182],⟨areaIndex (4,6,7),true,(8607/50000)⟩⟩, .regular ⟨.polynomial 25,[197, 235, 199, 59, 45, 234, 183],⟨areaIndex (5,6,7),true,(87079/500000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 21, 198, 261, 57, 233, 95],⟨areaIndex (0,6,9),true,(165463/1000000)⟩⟩, .regular ⟨.polynomial 76,[248, 41, 7, 260, 23, 234, 192],⟨areaIndex (1,5,6),true,(111207/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 227, 202, 230, 8, 65, 117],⟨areaIndex (4,7,9),true,(105767/1000000)⟩⟩, .regular ⟨.polynomial 31,[254, 222, 217, 28, 164, 227, 195],⟨areaIndex (2,3,7),true,(16547/100000)⟩⟩,
   .regular ⟨.polynomial 32,[258, 217, 57, 254, 23, 221, 119],⟨areaIndex (0,4,8),true,(370179/1000000)⟩⟩, .regular ⟨.polynomial 77,[18, 58, 226, 219, 19, 210, 120],⟨areaIndex (4,6,8),true,(51387/250000)⟩⟩,
   .regular ⟨.polynomial 34,[268, 52, 255, 26, 265, 18, 195],⟨areaIndex (1,3,6),true,(185611/1000000)⟩⟩, .regular ⟨.polynomial 35,[268, 53, 240, 29, 266, 13, 187],⟨areaIndex (0,4,6),true,(62231/500000)⟩⟩,
   .regular ⟨.polynomial 37,[262, 206, 60, 46, 13, 9, 199],⟨areaIndex (2,6,7),true,(113741/1000000)⟩⟩, .regular ⟨.polynomial 38,[260, 207, 1, 38, 258, 6, 182],⟨areaIndex (0,7,9),true,(153477/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(153477/1000000)⟩, ⟨areaIndex (2,6,7),true,(113741/1000000)⟩, ⟨areaIndex (0,4,6),true,(62231/500000)⟩,
   ⟨areaIndex (1,3,6),true,(185611/1000000)⟩, ⟨areaIndex (4,6,8),true,(51387/250000)⟩, ⟨areaIndex (0,4,8),true,(370179/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16547/100000)⟩, ⟨areaIndex (4,7,9),true,(105767/1000000)⟩, ⟨areaIndex (1,5,6),true,(111207/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(165463/1000000)⟩, ⟨areaIndex (5,6,7),true,(87079/500000)⟩, ⟨areaIndex (4,6,7),true,(8607/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[247, 208, 243, 39, 3, 7, 183],⟨areaIndex (1,7,9),true,(8431/50000)⟩⟩, .regular ⟨.polynomial 41,[35, 246, 7],⟨areaIndex (1,2,3),true,(42487/100000)⟩⟩,
   .regular ⟨.polynomial 78,[245, 54, 13],⟨areaIndex (1,4,7),true,(397309/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 55, 13],⟨areaIndex (1,5,7),true,(208767/500000)⟩⟩,
   .regular ⟨.polynomial 46,[238, 233, 16],⟨areaIndex (2,4,8),true,(70029/200000)⟩⟩, .regular ⟨.polynomial 47,[239, 233, 12],⟨areaIndex (2,4,9),true,(291767/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 235, 52],⟨areaIndex (2,6,8),true,(66149/200000)⟩⟩, .regular ⟨.polynomial 49,[231, 228, 11],⟨areaIndex (3,4,6),true,(97887/250000)⟩⟩,
   .regular ⟨.polynomial 50,[232, 227, 20],⟨areaIndex (3,4,7),true,(70029/200000)⟩⟩, .regular ⟨.polynomial 69,[232, 27, 23],⟨areaIndex (3,5,9),true,(172019/500000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 17, 218],⟨areaIndex (4,6,9),true,(370907/1000000)⟩⟩, .regular ⟨.polynomial 53,[21, 221, 219],⟨areaIndex (5,6,9),true,(180079/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(180079/500000)⟩, ⟨areaIndex (4,6,9),true,(370907/1000000)⟩, ⟨areaIndex (3,5,9),true,(172019/500000)⟩,
   ⟨areaIndex (3,4,7),true,(70029/200000)⟩, ⟨areaIndex (3,4,6),true,(97887/250000)⟩, ⟨areaIndex (2,6,8),true,(66149/200000)⟩,
   ⟨areaIndex (2,4,9),true,(291767/1000000)⟩, ⟨areaIndex (2,4,8),true,(70029/200000)⟩, ⟨areaIndex (1,5,7),true,(208767/500000)⟩,
   ⟨areaIndex (1,4,7),true,(397309/1000000)⟩, ⟨areaIndex (1,2,3),true,(42487/100000)⟩, ⟨areaIndex (1,7,9),true,(8431/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 70 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [5, 198] ⟨areaIndex (2,4,6),true,(82899/500000)⟩, .regular ⟨.polynomial 71,[11],⟨areaIndex (1,2,5),true,(42487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[219, 6, 16, 273, 50, 259, 11],⟨areaIndex (1,6,7),true,(67059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[219, 38, 58, 274, 288, 13, 1],⟨areaIndex (1,2,6),true,(187367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[216, 26, 64, 59, 282, 46, 15],⟨areaIndex (1,6,9),true,(111487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,8, true⟩,[216, 5, 26, 60, 22, 232, 229],⟨areaIndex (4,6,8),true,(331/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[216, 24, 263, 52, 287, 31, 277],⟨areaIndex (0,6,7),true,(104189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[217, 25, 264, 53, 259, 12, 240],⟨areaIndex (6,7,8),true,(124859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[61, 249, 58, 54, 264, 37, 235],⟨areaIndex (4,5,7),true,(107093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[213, 3, 261, 264, 266, 12, 240],⟨areaIndex (3,6,7),true,(132977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[213, 11, 5, 265, 292, 279, 54],⟨areaIndex (0,5,6),true,(19561/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,3,9, false⟩,[214, 12, 6, 266, 217, 205],⟨areaIndex (3,6,9),false,(125599/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(125599/200000)⟩, ⟨areaIndex (0,5,6),true,(19561/125000)⟩, ⟨areaIndex (3,6,7),true,(132977/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(107093/1000000)⟩, ⟨areaIndex (6,7,8),true,(124859/1000000)⟩, ⟨areaIndex (0,6,7),true,(104189/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(331/1600)⟩, ⟨areaIndex (1,6,9),true,(111487/500000)⟩, ⟨areaIndex (1,2,6),true,(187367/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(67059/500000)⟩, ⟨areaIndex (1,2,5),true,(42487/100000)⟩, ⟨areaIndex (2,4,6),true,(82899/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[213, 248, 19, 260, 222, 221],⟨areaIndex (1,2,8),false,(327777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[214, 249, 20, 261, 256, 48, 242],⟨areaIndex (5,6,8),true,(44283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[210, 6, 255, 27, 261, 47, 44],⟨areaIndex (3,7,9),true,(144081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[55, 1, 248, 250, 272, 23, 12],⟨areaIndex (1,7,8),true,(147203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[56, 2, 249, 251, 18, 49],⟨areaIndex (3,8,9),true,(21067/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,1, false⟩,[5, 237, 2, 7, 301, 298, 295],⟨areaIndex (0,1,7),true,(13391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[211, 238, 37, 41, 294, 43, 45],⟨areaIndex (0,2,7),true,(194479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[212, 239, 38, 42, 56, 15, 279],⟨areaIndex (1,2,7),true,(169019/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 240],⟨areaIndex (0,4,9),true,(704039/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 241],⟨areaIndex (0,5,9),true,(704039/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 242],⟨areaIndex (1,5,9),true,(45873/62500)⟩⟩, .regular ⟨.polynomial 60,[239, 294, 12],⟨areaIndex (3,5,6),false,(313579/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(313579/500000)⟩, ⟨areaIndex (1,5,9),true,(45873/62500)⟩, ⟨areaIndex (0,5,9),true,(704039/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704039/1000000)⟩, ⟨areaIndex (1,2,7),true,(169019/1000000)⟩, ⟨areaIndex (0,2,7),true,(194479/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(13391/125000)⟩, ⟨areaIndex (3,8,9),true,(21067/200000)⟩, ⟨areaIndex (1,7,8),true,(147203/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(144081/1000000)⟩, ⟨areaIndex (5,6,8),true,(44283/200000)⟩, ⟨areaIndex (1,2,8),false,(327777/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 61,[56, 36, 9],⟨areaIndex (0,3,9),true,(438881/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 282, 43],⟨areaIndex (1,2,3),true,(427489/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 281, 25],⟨areaIndex (1,2,4),true,(89233/200000)⟩⟩, .regular ⟨.polynomial 73,[45, 40, 17],⟨areaIndex (2,3,6),true,(103047/250000)⟩⟩,
   .regular ⟨.polynomial 74,[263, 261, 14],⟨areaIndex (3,5,6),true,(81483/200000)⟩⟩, .regular ⟨.polynomial 75,[264, 12, 55],⟨areaIndex (3,5,9),true,(21557/62500)⟩⟩,
   .regular ⟨.polynomial 64,[20, 15, 250],⟨areaIndex (3,6,9),true,(185029/500000)⟩⟩, .regular ⟨.polynomial 7,[315, 34, 304, 288, 238],⟨areaIndex (0,3,7),true,(141619/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[290, 265, 47, 267, 8],⟨areaIndex (1,3,8),true,(143269/1000000)⟩⟩, .regular ⟨.polynomial 66,[268, 2, 3, 266, 9],⟨areaIndex (3,8,9),true,(106021/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[310, 261, 303, 41, 248],⟨areaIndex (2,4,5),true,(18583/125000)⟩⟩, .regular ⟨.polynomial 13,[304, 259, 14, 262, 249],⟨areaIndex (4,5,9),true,(26141/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(26141/200000)⟩, ⟨areaIndex (2,4,5),true,(18583/125000)⟩, ⟨areaIndex (3,8,9),true,(106021/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(143269/1000000)⟩, ⟨areaIndex (0,3,7),true,(141619/1000000)⟩, ⟨areaIndex (3,6,9),true,(185029/500000)⟩,
   ⟨areaIndex (3,5,9),true,(21557/62500)⟩, ⟨areaIndex (3,5,6),true,(81483/200000)⟩, ⟨areaIndex (2,3,6),true,(103047/250000)⟩,
   ⟨areaIndex (1,2,4),true,(89233/200000)⟩, ⟨areaIndex (1,2,3),true,(427489/1000000)⟩, ⟨areaIndex (0,3,9),true,(438881/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[314, 42, 15, 296, 239],⟨areaIndex (0,2,9),true,(106153/1000000)⟩⟩, .regular ⟨.polynomial 19,[264, 12, 261, 309, 1, 220, 254],⟨areaIndex (5,8,9),true,(36867/250000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 52, 288, 319, 11, 309, 245],⟨areaIndex (0,2,6),true,(178139/1000000)⟩⟩, .regular ⟨.polynomial 23,[285, 6, 280, 298, 46, 296, 249],⟨areaIndex (4,7,8),true,(82227/500000)⟩⟩,
   .regular ⟨.polynomial 24,[260, 299, 59, 55, 41, 297, 246],⟨areaIndex (4,6,7),true,(173923/1000000)⟩⟩, .regular ⟨.polynomial 25,[261, 299, 263, 56, 41, 298, 247],⟨areaIndex (5,6,7),true,(175313/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[311, 37, 6, 323, 20, 297, 255],⟨areaIndex (1,5,6),true,(111771/1000000)⟩⟩, .regular ⟨.polynomial 30,[34, 290, 265, 293, 7, 61, 180],⟨areaIndex (4,7,9),true,(52993/500000)⟩⟩,
   .regular ⟨.polynomial 31,[317, 285, 280, 25, 227, 290, 258],⟨areaIndex (2,3,7),true,(10359/62500)⟩⟩, .regular ⟨.polynomial 77,[16, 52, 288, 281, 17, 272, 182],⟨areaIndex (4,6,8),true,(209081/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[330, 46, 317, 23, 327, 16, 257],⟨areaIndex (1,3,6),true,(2926/15625)⟩⟩, .regular ⟨.polynomial 35,[330, 47, 302, 25, 328, 11, 249],⟨areaIndex (0,4,6),true,(62483/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(62483/500000)⟩, ⟨areaIndex (1,3,6),true,(2926/15625)⟩, ⟨areaIndex (4,6,8),true,(209081/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10359/62500)⟩, ⟨areaIndex (4,7,9),true,(52993/500000)⟩, ⟨areaIndex (1,5,6),true,(111771/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(175313/1000000)⟩, ⟨areaIndex (4,6,7),true,(173923/1000000)⟩, ⟨areaIndex (4,7,8),true,(82227/500000)⟩,
   ⟨areaIndex (0,2,6),true,(178139/1000000)⟩, ⟨areaIndex (5,8,9),true,(36867/250000)⟩, ⟨areaIndex (0,2,9),true,(106153/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[324, 268, 54, 41, 11, 7, 261],⟨areaIndex (2,6,7),true,(28579/250000)⟩⟩, .regular ⟨.polynomial 38,[322, 269, 1, 34, 320, 5, 244],⟨areaIndex (0,7,9),true,(77157/500000)⟩⟩,
   .regular ⟨.polynomial 39,[309, 270, 305, 35, 3, 6, 245],⟨areaIndex (1,7,9),true,(169489/1000000)⟩⟩, .regular ⟨.polynomial 41,[31, 308, 6],⟨areaIndex (1,2,3),true,(427763/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[307, 49, 11],⟨areaIndex (1,4,7),true,(401041/1000000)⟩⟩, .regular ⟨.polynomial 43,[308, 305, 7],⟨areaIndex (1,4,8),true,(395081/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 51, 12],⟨areaIndex (1,5,7),true,(210601/500000)⟩⟩, .regular ⟨.polynomial 46,[301, 296, 15],⟨areaIndex (2,4,8),true,(175227/500000)⟩⟩,
   .regular ⟨.polynomial 47,[302, 296, 12],⟨areaIndex (2,4,9),true,(145993/500000)⟩⟩, .regular ⟨.polynomial 48,[8, 298, 49],⟨areaIndex (2,6,8),true,(13287/40000)⟩⟩,
   .regular ⟨.polynomial 49,[294, 291, 12],⟨areaIndex (3,4,6),true,(395081/1000000)⟩⟩, .regular ⟨.polynomial 50,[295, 290, 19],⟨areaIndex (3,4,7),true,(175227/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(175227/500000)⟩, ⟨areaIndex (3,4,6),true,(395081/1000000)⟩, ⟨areaIndex (2,6,8),true,(13287/40000)⟩,
   ⟨areaIndex (2,4,9),true,(145993/500000)⟩, ⟨areaIndex (2,4,8),true,(175227/500000)⟩, ⟨areaIndex (1,5,7),true,(210601/500000)⟩,
   ⟨areaIndex (1,4,8),true,(395081/1000000)⟩, ⟨areaIndex (1,4,7),true,(401041/1000000)⟩, ⟨areaIndex (1,2,3),true,(427763/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(169489/1000000)⟩, ⟨areaIndex (0,7,9),true,(77157/500000)⟩, ⟨areaIndex (2,6,7),true,(28579/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 69,[295, 26, 22],⟨areaIndex (3,5,9),true,(346489/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 17, 281],⟨areaIndex (4,6,9),true,(372909/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 284, 282],⟨areaIndex (5,6,9),true,(361313/1000000)⟩⟩, .support 70 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [5, 261] ⟨areaIndex (2,4,6),true,(33303/200000)⟩,
   .regular ⟨.polynomial 71,[12],⟨areaIndex (1,2,5),true,(427763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[282, 6, 17, 336, 47, 322, 12],⟨areaIndex (1,6,7),true,(67301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[282, 37, 55, 337, 351, 14, 1],⟨areaIndex (1,2,6),true,(188271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[279, 25, 60, 56, 345, 44, 16],⟨areaIndex (1,6,9),true,(224341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[278, 23, 325, 48, 349, 29, 339],⟨areaIndex (0,6,7),true,(104409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[279, 24, 326, 49, 321, 11, 302],⟨areaIndex (6,7,8),true,(2501/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[57, 311, 54, 50, 326, 35, 297],⟨areaIndex (4,5,7),true,(21471/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[275, 25, 323, 326, 328, 11, 302],⟨areaIndex (3,6,7),true,(5321/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(5321/40000)⟩, ⟨areaIndex (4,5,7),true,(21471/200000)⟩, ⟨areaIndex (6,7,8),true,(2501/20000)⟩,
   ⟨areaIndex (0,6,7),true,(104409/1000000)⟩, ⟨areaIndex (1,6,9),true,(224341/1000000)⟩, ⟨areaIndex (1,2,6),true,(188271/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(67301/500000)⟩, ⟨areaIndex (1,2,5),true,(427763/1000000)⟩, ⟨areaIndex (2,4,6),true,(33303/200000)⟩,
   ⟨areaIndex (5,6,9),true,(361313/1000000)⟩, ⟨areaIndex (4,6,9),true,(372909/1000000)⟩, ⟨areaIndex (3,5,9),true,(346489/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[275, 10, 4, 327, 354, 341, 50],⟨areaIndex (0,5,6),true,(15657/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[275, 10, 5, 30, 19, 300, 297],⟨areaIndex (4,6,8),true,(105373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[275, 310, 18, 322, 284, 283],⟨areaIndex (1,2,8),false,(163881/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[276, 311, 19, 323, 318, 46, 304],⟨areaIndex (5,6,8),true,(112149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[275, 4, 27, 31, 361, 360, 357],⟨areaIndex (0,1,7),true,(53591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[273, 7, 318, 28, 324, 46, 43],⟨areaIndex (3,7,9),true,(72529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[54, 2, 311, 313, 335, 23, 12],⟨areaIndex (1,7,8),true,(147837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[55, 3, 312, 314, 18, 48],⟨areaIndex (3,8,9),true,(21251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[273, 300, 36, 39, 356, 41, 43],⟨areaIndex (0,2,7),true,(97457/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[274, 301, 37, 40, 54, 14, 341],⟨areaIndex (1,2,7),true,(42499/250000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 302],⟨areaIndex (0,4,9),true,(704259/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 303],⟨areaIndex (0,5,9),true,(704259/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(704259/1000000)⟩, ⟨areaIndex (0,4,9),true,(704259/1000000)⟩, ⟨areaIndex (1,2,7),true,(42499/250000)⟩,
   ⟨areaIndex (0,2,7),true,(97457/500000)⟩, ⟨areaIndex (3,8,9),true,(21251/200000)⟩, ⟨areaIndex (1,7,8),true,(147837/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(72529/500000)⟩, ⟨areaIndex (0,1,7),true,(53591/500000)⟩, ⟨areaIndex (5,6,8),true,(112149/500000)⟩,
   ⟨areaIndex (1,2,8),false,(163881/250000)⟩, ⟨areaIndex (4,6,8),true,(105373/500000)⟩, ⟨areaIndex (0,5,6),true,(15657/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 58,[18, 304],⟨areaIndex (1,5,9),true,(183613/250000)⟩⟩, .regular ⟨.polynomial 60,[301, 356, 12],⟨areaIndex (3,5,6),false,(156769/250000)⟩⟩,
   .regular ⟨.polynomial 61,[54, 36, 8],⟨areaIndex (0,3,9),true,(440991/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 344, 42],⟨areaIndex (1,2,3),true,(21437/50000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 343, 24],⟨areaIndex (1,2,4),true,(223893/500000)⟩⟩, .regular ⟨.polynomial 79,[344, 341, 15],⟨areaIndex (1,4,8),true,(198373/500000)⟩⟩,
   .regular ⟨.polynomial 63,[326, 323, 16],⟨areaIndex (3,4,6),true,(198373/500000)⟩⟩, .regular ⟨.polynomial 74,[326, 324, 15],⟨areaIndex (3,5,6),true,(205149/500000)⟩⟩,
   .regular ⟨.polynomial 75,[327, 12, 54],⟨areaIndex (3,5,9),true,(346723/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 15, 313],⟨areaIndex (3,6,9),true,(371083/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[378, 34, 367, 351, 301],⟨areaIndex (0,3,7),true,(1771/12500)⟩⟩, .regular ⟨.polynomial 65,[353, 328, 48, 330, 9],⟨areaIndex (1,3,8),true,(143533/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(143533/1000000)⟩, ⟨areaIndex (0,3,7),true,(1771/12500)⟩, ⟨areaIndex (3,6,9),true,(371083/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(346723/1000000)⟩, ⟨areaIndex (3,5,6),true,(205149/500000)⟩, ⟨areaIndex (3,4,6),true,(198373/500000)⟩,
   ⟨areaIndex (1,4,8),true,(198373/500000)⟩, ⟨areaIndex (1,2,4),true,(223893/500000)⟩, ⟨areaIndex (1,2,3),true,(21437/50000)⟩,
   ⟨areaIndex (0,3,9),true,(440991/1000000)⟩, ⟨areaIndex (3,5,6),false,(156769/250000)⟩, ⟨areaIndex (1,5,9),true,(183613/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 66,[331, 2, 3, 329, 10],⟨areaIndex (3,8,9),true,(21291/200000)⟩⟩, .regular ⟨.polynomial 67,[373, 324, 366, 41, 311],⟨areaIndex (2,4,5),true,(29743/200000)⟩⟩,
   .regular ⟨.polynomial 13,[367, 322, 15, 325, 312],⟨areaIndex (4,5,9),true,(130741/1000000)⟩⟩, .regular ⟨.polynomial 14,[377, 42, 16, 359, 302],⟨areaIndex (0,2,9),true,(531/5000)⟩⟩,
   .regular ⟨.polynomial 19,[327, 13, 324, 372, 1, 283, 317],⟨areaIndex (5,8,9),true,(2308/15625)⟩⟩, .regular ⟨.polynomial 21,[13, 53, 351, 382, 12, 372, 308],⟨areaIndex (0,2,6),true,(178723/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[348, 6, 343, 361, 46, 359, 312],⟨areaIndex (4,7,8),true,(164531/1000000)⟩⟩, .regular ⟨.polynomial 24,[323, 362, 59, 56, 41, 360, 309],⟨areaIndex (4,6,7),true,(34899/200000)⟩⟩,
   .regular ⟨.polynomial 25,[324, 362, 326, 57, 41, 361, 310],⟨areaIndex (5,6,7),true,(43921/250000)⟩⟩, .regular ⟨.polynomial 76,[374, 37, 6, 386, 21, 360, 318],⟨areaIndex (1,5,6),true,(55971/500000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 353, 328, 356, 7, 61, 243],⟨areaIndex (4,7,9),true,(106059/1000000)⟩⟩, .regular ⟨.polynomial 31,[380, 348, 343, 26, 290, 353, 321],⟨areaIndex (2,3,7),true,(20727/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(20727/125000)⟩, ⟨areaIndex (4,7,9),true,(106059/1000000)⟩, ⟨areaIndex (1,5,6),true,(55971/500000)⟩,
   ⟨areaIndex (5,6,7),true,(43921/250000)⟩, ⟨areaIndex (4,6,7),true,(34899/200000)⟩, ⟨areaIndex (4,7,8),true,(164531/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(178723/1000000)⟩, ⟨areaIndex (5,8,9),true,(2308/15625)⟩, ⟨areaIndex (0,2,9),true,(531/5000)⟩,
   ⟨areaIndex (4,5,9),true,(130741/1000000)⟩, ⟨areaIndex (2,4,5),true,(29743/200000)⟩, ⟨areaIndex (3,8,9),true,(21291/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[392, 45, 379, 23, 389, 15, 319],⟨areaIndex (1,3,6),true,(187741/1000000)⟩⟩, .regular ⟨.polynomial 35,[392, 46, 364, 25, 390, 10, 311],⟨areaIndex (0,4,6),true,(31281/250000)⟩⟩,
   .regular ⟨.polynomial 37,[386, 330, 53, 41, 10, 6, 323],⟨areaIndex (2,6,7),true,(114493/1000000)⟩⟩, .regular ⟨.polynomial 38,[384, 331, 1, 33, 382, 4, 306],⟨areaIndex (0,7,9),true,(154567/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[371, 332, 367, 34, 3, 5, 307],⟨areaIndex (1,7,9),true,(169749/1000000)⟩⟩, .regular ⟨.polynomial 41,[31, 370, 5],⟨areaIndex (1,2,3),true,(107203/250000)⟩⟩,
   .regular ⟨.polynomial 78,[369, 48, 10],⟨areaIndex (1,4,7),true,(402097/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 49, 10],⟨areaIndex (1,5,7),true,(105557/250000)⟩⟩,
   .regular ⟨.polynomial 46,[362, 357, 13],⟨areaIndex (2,4,8),true,(350531/1000000)⟩⟩, .regular ⟨.polynomial 47,[363, 357, 10],⟨areaIndex (2,4,9),true,(292059/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 359, 48],⟨areaIndex (2,6,8),true,(332543/1000000)⟩⟩, .regular ⟨.polynomial 50,[355, 350, 16],⟨areaIndex (3,4,7),true,(350531/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(350531/1000000)⟩, ⟨areaIndex (2,6,8),true,(332543/1000000)⟩, ⟨areaIndex (2,4,9),true,(292059/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(350531/1000000)⟩, ⟨areaIndex (1,5,7),true,(105557/250000)⟩, ⟨areaIndex (1,4,7),true,(402097/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(107203/250000)⟩, ⟨areaIndex (1,7,9),true,(169749/1000000)⟩, ⟨areaIndex (0,7,9),true,(154567/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(114493/1000000)⟩, ⟨areaIndex (0,4,6),true,(31281/250000)⟩, ⟨areaIndex (1,3,6),true,(187741/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 69,[355, 23, 19],⟨areaIndex (3,5,9),true,(347167/1000000)⟩⟩, .regular ⟨.polynomial 52,[17, 14, 341],⟨areaIndex (4,6,9),true,(186777/500000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 344, 342],⟨areaIndex (5,6,9),true,(90421/250000)⟩⟩, .support 70 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [4, 321] ⟨areaIndex (2,4,6),true,(166699/1000000)⟩,
   .regular ⟨.polynomial 71,[10],⟨areaIndex (1,2,5),true,(107203/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[342, 34, 15, 396, 48, 382, 10],⟨areaIndex (1,6,7),true,(16847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[342, 34, 53, 397, 411, 12, 1],⟨areaIndex (1,2,6),true,(188601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[339, 22, 58, 54, 405, 42, 14],⟨areaIndex (1,6,9),true,(112361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[338, 20, 385, 46, 409, 26, 399],⟨areaIndex (0,6,7),true,(104487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[339, 21, 386, 47, 381, 10, 362],⟨areaIndex (6,7,8),true,(1251/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[55, 371, 51, 48, 386, 32, 357],⟨areaIndex (4,5,7),true,(107421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[335, 57, 383, 386, 388, 11, 362],⟨areaIndex (3,6,7),true,(133037/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(133037/1000000)⟩, ⟨areaIndex (4,5,7),true,(107421/1000000)⟩, ⟨areaIndex (6,7,8),true,(1251/10000)⟩,
   ⟨areaIndex (0,6,7),true,(104487/1000000)⟩, ⟨areaIndex (1,6,9),true,(112361/500000)⟩, ⟨areaIndex (1,2,6),true,(188601/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(16847/125000)⟩, ⟨areaIndex (1,2,5),true,(107203/250000)⟩, ⟨areaIndex (2,4,6),true,(166699/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(90421/250000)⟩, ⟨areaIndex (4,6,9),true,(186777/500000)⟩, ⟨areaIndex (3,5,9),true,(347167/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[335, 10, 4, 387, 414, 401, 48],⟨areaIndex (0,5,6),true,(156593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[335, 10, 5, 27, 43, 360, 357],⟨areaIndex (4,6,8),true,(211517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[335, 370, 17, 382, 344, 343],⟨areaIndex (1,2,8),false,(655517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[336, 371, 18, 383, 378, 43, 364],⟨areaIndex (5,6,8),true,(225531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[335, 4, 25, 28, 421, 420, 417],⟨areaIndex (0,1,7),true,(26801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[333, 7, 378, 26, 384, 43, 40],⟨areaIndex (3,7,9),true,(7267/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[52, 2, 371, 373, 395, 22, 12],⟨areaIndex (1,7,8),true,(74011/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[53, 3, 372, 374, 18, 45],⟨areaIndex (3,8,9),true,(106521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[333, 360, 33, 36, 416, 38, 40],⟨areaIndex (0,2,7),true,(24383/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[334, 361, 34, 37, 52, 14, 401],⟨areaIndex (1,2,7),true,(170341/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 362],⟨areaIndex (0,4,9),true,(704337/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 363],⟨areaIndex (0,5,9),true,(704337/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(704337/1000000)⟩, ⟨areaIndex (0,4,9),true,(704337/1000000)⟩, ⟨areaIndex (1,2,7),true,(170341/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24383/125000)⟩, ⟨areaIndex (3,8,9),true,(106521/1000000)⟩, ⟨areaIndex (1,7,8),true,(74011/500000)⟩,
   ⟨areaIndex (3,7,9),true,(7267/50000)⟩, ⟨areaIndex (0,1,7),true,(26801/250000)⟩, ⟨areaIndex (5,6,8),true,(225531/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(655517/1000000)⟩, ⟨areaIndex (4,6,8),true,(211517/1000000)⟩, ⟨areaIndex (0,5,6),true,(156593/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[18, 364],⟨areaIndex (1,5,9),true,(367313/500000)⟩⟩, .regular ⟨.polynomial 60,[361, 416, 12],⟨areaIndex (3,5,6),false,(627053/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[51, 34, 8],⟨areaIndex (0,3,9),true,(441587/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 404, 39],⟨areaIndex (1,2,3),true,(429157/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[21, 403, 24],⟨areaIndex (1,2,4),true,(4483/10000)⟩⟩, .regular ⟨.polynomial 79,[404, 401, 15],⟨areaIndex (1,4,8),true,(397517/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[386, 383, 16],⟨areaIndex (3,4,6),true,(397517/1000000)⟩⟩, .regular ⟨.polynomial 74,[386, 384, 15],⟨areaIndex (3,5,6),true,(411531/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[387, 12, 51],⟨areaIndex (3,5,9),true,(347233/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 15, 373],⟨areaIndex (3,6,9),true,(371377/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[438, 34, 427, 411, 361],⟨areaIndex (0,3,7),true,(2214/15625)⟩⟩, .regular ⟨.polynomial 65,[413, 388, 46, 390, 9],⟨areaIndex (1,3,8),true,(143609/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(143609/1000000)⟩, ⟨areaIndex (0,3,7),true,(2214/15625)⟩, ⟨areaIndex (3,6,9),true,(371377/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(347233/1000000)⟩, ⟨areaIndex (3,5,6),true,(411531/1000000)⟩, ⟨areaIndex (3,4,6),true,(397517/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(397517/1000000)⟩, ⟨areaIndex (1,2,4),true,(4483/10000)⟩, ⟨areaIndex (1,2,3),true,(429157/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(441587/1000000)⟩, ⟨areaIndex (3,5,6),false,(627053/1000000)⟩, ⟨areaIndex (1,5,9),true,(367313/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 66,[391, 2, 3, 389, 10],⟨areaIndex (3,8,9),true,(106579/1000000)⟩⟩, .regular ⟨.polynomial 67,[433, 384, 426, 40, 371],⟨areaIndex (2,4,5),true,(148727/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[427, 382, 15, 385, 372],⟨areaIndex (4,5,9),true,(65377/500000)⟩⟩, .regular ⟨.polynomial 14,[437, 41, 16, 419, 362],⟨areaIndex (0,2,9),true,(106217/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[387, 13, 384, 432, 1, 343, 377],⟨areaIndex (5,8,9),true,(147781/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 51, 411, 442, 12, 432, 368],⟨areaIndex (0,2,6),true,(178911/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[408, 6, 403, 421, 45, 419, 372],⟨areaIndex (4,7,8),true,(20569/125000)⟩⟩, .regular ⟨.polynomial 24,[383, 422, 56, 54, 41, 420, 369],⟨areaIndex (4,6,7),true,(174671/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[384, 422, 386, 55, 41, 421, 370],⟨areaIndex (5,6,7),true,(43949/250000)⟩⟩, .regular ⟨.polynomial 76,[434, 37, 6, 446, 21, 420, 378],⟨areaIndex (1,5,6),true,(13999/125000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 413, 388, 416, 7, 58, 303],⟨areaIndex (4,7,9),true,(53039/500000)⟩⟩, .regular ⟨.polynomial 31,[440, 408, 403, 26, 350, 413, 381],⟨areaIndex (2,3,7),true,(2073/12500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2073/12500)⟩, ⟨areaIndex (4,7,9),true,(53039/500000)⟩, ⟨areaIndex (1,5,6),true,(13999/125000)⟩,
   ⟨areaIndex (5,6,7),true,(43949/250000)⟩, ⟨areaIndex (4,6,7),true,(174671/1000000)⟩, ⟨areaIndex (4,7,8),true,(20569/125000)⟩,
   ⟨areaIndex (0,2,6),true,(178911/1000000)⟩, ⟨areaIndex (5,8,9),true,(147781/1000000)⟩, ⟨areaIndex (0,2,9),true,(106217/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(65377/500000)⟩, ⟨areaIndex (2,4,5),true,(148727/1000000)⟩, ⟨areaIndex (3,8,9),true,(106579/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 34,[452, 45, 439, 23, 449, 15, 379],⟨areaIndex (1,3,6),true,(11743/62500)⟩⟩, .regular ⟨.polynomial 35,[452, 46, 424, 25, 450, 10, 371],⟨areaIndex (0,4,6),true,(5007/40000)⟩⟩,
   .regular ⟨.polynomial 37,[446, 390, 52, 41, 10, 6, 383],⟨areaIndex (2,6,7),true,(14319/125000)⟩⟩, .regular ⟨.polynomial 38,[444, 391, 1, 33, 442, 4, 366],⟨areaIndex (0,7,9),true,(77321/500000)⟩⟩,
   .regular ⟨.polynomial 39,[431, 392, 427, 34, 3, 5, 367],⟨areaIndex (1,7,9),true,(5307/31250)⟩⟩, .regular ⟨.polynomial 41,[31, 430, 5],⟨areaIndex (1,2,3),true,(429181/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[429, 48, 10],⟨areaIndex (1,4,7),true,(402447/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 49, 10],⟨areaIndex (1,5,7),true,(105641/250000)⟩⟩,
   .regular ⟨.polynomial 46,[422, 417, 13],⟨areaIndex (2,4,8),true,(43819/125000)⟩⟩, .regular ⟨.polynomial 47,[423, 417, 10],⟨areaIndex (2,4,9),true,(146039/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 419, 48],⟨areaIndex (2,6,8),true,(83163/250000)⟩⟩, .regular ⟨.polynomial 50,[415, 410, 16],⟨areaIndex (3,4,7),true,(43819/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(43819/125000)⟩, ⟨areaIndex (2,6,8),true,(83163/250000)⟩, ⟨areaIndex (2,4,9),true,(146039/500000)⟩,
   ⟨areaIndex (2,4,8),true,(43819/125000)⟩, ⟨areaIndex (1,5,7),true,(105641/250000)⟩, ⟨areaIndex (1,4,7),true,(402447/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(429181/1000000)⟩, ⟨areaIndex (1,7,9),true,(5307/31250)⟩, ⟨areaIndex (0,7,9),true,(77321/500000)⟩,
   ⟨areaIndex (2,6,7),true,(14319/125000)⟩, ⟨areaIndex (0,4,6),true,(5007/40000)⟩, ⟨areaIndex (1,3,6),true,(11743/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 69,[415, 23, 19],⟨areaIndex (3,5,9),true,(2171/6250)⟩⟩, .regular ⟨.polynomial 52,[17, 14, 401],⟨areaIndex (4,6,9),true,(373749/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 404, 402],⟨areaIndex (5,6,9),true,(90449/250000)⟩⟩, .support 70 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [4, 381] ⟨areaIndex (2,4,6),true,(83377/500000)⟩,
   .regular ⟨.polynomial 71,[10],⟨areaIndex (1,2,5),true,(429181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[402, 34, 15, 456, 48, 442, 10],⟨areaIndex (1,6,7),true,(134839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[402, 34, 53, 457, 471, 12, 1],⟨areaIndex (1,2,6),true,(37743/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[399, 22, 58, 54, 465, 42, 14],⟨areaIndex (1,6,9),true,(56213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[398, 20, 445, 46, 469, 26, 459],⟨areaIndex (0,6,7),true,(1633/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[399, 21, 446, 47, 441, 10, 422],⟨areaIndex (6,7,8),true,(62557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[55, 431, 51, 48, 446, 32, 417],⟨areaIndex (4,5,7),true,(107439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[395, 57, 443, 446, 448, 11, 422],⟨areaIndex (3,6,7),true,(1663/12500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(1663/12500)⟩, ⟨areaIndex (4,5,7),true,(107439/1000000)⟩, ⟨areaIndex (6,7,8),true,(62557/500000)⟩,
   ⟨areaIndex (0,6,7),true,(1633/15625)⟩, ⟨areaIndex (1,6,9),true,(56213/250000)⟩, ⟨areaIndex (1,2,6),true,(37743/200000)⟩,
   ⟨areaIndex (1,6,7),true,(134839/1000000)⟩, ⟨areaIndex (1,2,5),true,(429181/1000000)⟩, ⟨areaIndex (2,4,6),true,(83377/500000)⟩,
   ⟨areaIndex (5,6,9),true,(90449/250000)⟩, ⟨areaIndex (4,6,9),true,(373749/1000000)⟩, ⟨areaIndex (3,5,9),true,(2171/6250)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[395, 10, 4, 447, 474, 461, 48],⟨areaIndex (0,5,6),true,(156601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[395, 10, 5, 27, 43, 420, 417],⟨areaIndex (4,6,8),true,(105927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[395, 430, 17, 442, 404, 403],⟨areaIndex (1,2,8),false,(131103/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[396, 431, 18, 443, 438, 43, 424],⟨areaIndex (5,6,8),true,(113027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[395, 4, 25, 28, 481, 480, 477],⟨areaIndex (0,1,7),true,(26803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[393, 7, 438, 26, 444, 43, 40],⟨areaIndex (3,7,9),true,(145421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[52, 2, 431, 433, 455, 22, 12],⟨areaIndex (1,7,8),true,(148083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[53, 3, 432, 434, 18, 45],⟨areaIndex (3,8,9),true,(106597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[393, 420, 33, 36, 476, 38, 40],⟨areaIndex (0,2,7),true,(97557/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[394, 421, 34, 37, 52, 14, 461],⟨areaIndex (1,2,7),true,(42613/250000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 422],⟨areaIndex (0,4,9),true,(352181/500000)⟩⟩, .regular ⟨.polynomial 56,[14, 423],⟨areaIndex (0,5,9),true,(352181/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(352181/500000)⟩, ⟨areaIndex (0,4,9),true,(352181/500000)⟩, ⟨areaIndex (1,2,7),true,(42613/250000)⟩,
   ⟨areaIndex (0,2,7),true,(97557/500000)⟩, ⟨areaIndex (3,8,9),true,(106597/1000000)⟩, ⟨areaIndex (1,7,8),true,(148083/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(145421/1000000)⟩, ⟨areaIndex (0,1,7),true,(26803/250000)⟩, ⟨areaIndex (5,6,8),true,(113027/500000)⟩,
   ⟨areaIndex (1,2,8),false,(131103/200000)⟩, ⟨areaIndex (4,6,8),true,(105927/500000)⟩, ⟨areaIndex (0,5,6),true,(156601/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 57,[18, 424],⟨areaIndex (1,4,9),true,(734689/1000000)⟩⟩, .regular ⟨.polynomial 58,[19, 425],⟨areaIndex (1,5,9),true,(734689/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[422, 477, 13],⟨areaIndex (3,5,6),false,(125409/200000)⟩⟩, .regular ⟨.polynomial 61,[52, 35, 9],⟨areaIndex (0,3,9),true,(441759/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 465, 40],⟨areaIndex (1,2,3),true,(107323/250000)⟩⟩, .regular ⟨.polynomial 72,[22, 464, 25],⟨areaIndex (1,2,4),true,(448469/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[465, 462, 16],⟨areaIndex (1,4,8),true,(198927/500000)⟩⟩, .regular ⟨.polynomial 63,[447, 444, 17],⟨areaIndex (3,4,6),true,(198927/500000)⟩⟩,
   .regular ⟨.polynomial 74,[447, 445, 16],⟨areaIndex (3,5,6),true,(206027/500000)⟩⟩, .regular ⟨.polynomial 75,[448, 13, 52],⟨areaIndex (3,5,9),true,(173689/500000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 16, 434],⟨areaIndex (3,6,9),true,(371461/1000000)⟩⟩, .regular ⟨.polynomial 80,[500, 10, 498, 475, 424],⟨areaIndex (0,1,9),true,(25207/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(25207/250000)⟩, ⟨areaIndex (3,6,9),true,(371461/1000000)⟩, ⟨areaIndex (3,5,9),true,(173689/500000)⟩,
   ⟨areaIndex (3,5,6),true,(206027/500000)⟩, ⟨areaIndex (3,4,6),true,(198927/500000)⟩, ⟨areaIndex (1,4,8),true,(198927/500000)⟩,
   ⟨areaIndex (1,2,4),true,(448469/1000000)⟩, ⟨areaIndex (1,2,3),true,(107323/250000)⟩, ⟨areaIndex (0,3,9),true,(441759/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(125409/200000)⟩, ⟨areaIndex (1,5,9),true,(734689/1000000)⟩, ⟨areaIndex (1,4,9),true,(734689/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 7,[500, 36, 489, 473, 423],⟨areaIndex (0,3,7),true,(1417/10000)⟩⟩, .regular ⟨.polynomial 65,[475, 450, 48, 452, 10],⟨areaIndex (1,3,8),true,(143633/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[453, 3, 4, 451, 11],⟨areaIndex (3,8,9),true,(53307/500000)⟩⟩, .regular ⟨.polynomial 67,[495, 446, 488, 42, 433],⟨areaIndex (2,4,5),true,(148731/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[489, 444, 17, 447, 434],⟨areaIndex (4,5,9),true,(65379/500000)⟩⟩, .regular ⟨.polynomial 14,[5, 43, 18, 481, 424],⟨areaIndex (0,2,9),true,(106223/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[449, 14, 446, 494, 1, 405, 439],⟨areaIndex (5,8,9),true,(147801/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 53, 473, 504, 13, 494, 430],⟨areaIndex (0,2,6),true,(44743/250000)⟩⟩,
   .regular ⟨.polynomial 23,[470, 6, 465, 483, 47, 481, 434],⟨areaIndex (4,7,8),true,(82279/500000)⟩⟩, .regular ⟨.polynomial 24,[445, 484, 58, 56, 43, 482, 431],⟨areaIndex (4,6,7),true,(43681/250000)⟩⟩,
   .regular ⟨.polynomial 25,[446, 484, 448, 57, 43, 483, 432],⟨areaIndex (5,6,7),true,(17583/100000)⟩⟩, .regular ⟨.polynomial 76,[496, 39, 6, 508, 23, 482, 440],⟨areaIndex (1,5,6),true,(112009/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(112009/1000000)⟩, ⟨areaIndex (5,6,7),true,(17583/100000)⟩, ⟨areaIndex (4,6,7),true,(43681/250000)⟩,
   ⟨areaIndex (4,7,8),true,(82279/500000)⟩, ⟨areaIndex (0,2,6),true,(44743/250000)⟩, ⟨areaIndex (5,8,9),true,(147801/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(106223/1000000)⟩, ⟨areaIndex (4,5,9),true,(65379/500000)⟩, ⟨areaIndex (2,4,5),true,(148731/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(53307/500000)⟩, ⟨areaIndex (1,3,8),true,(143633/1000000)⟩, ⟨areaIndex (0,3,7),true,(1417/10000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[37, 475, 450, 478, 7, 60, 365],⟨areaIndex (4,7,9),true,(26521/250000)⟩⟩, .regular ⟨.polynomial 31,[502, 470, 465, 28, 412, 475, 443],⟨areaIndex (2,3,7),true,(20731/125000)⟩⟩,
   .regular ⟨.polynomial 34,[514, 47, 501, 24, 511, 16, 441],⟨areaIndex (1,3,6),true,(187933/1000000)⟩⟩, .regular ⟨.polynomial 35,[514, 48, 486, 27, 512, 10, 433],⟨areaIndex (0,4,6),true,(125191/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[508, 452, 54, 43, 10, 6, 445],⟨areaIndex (2,6,7),true,(11457/100000)⟩⟩, .regular ⟨.polynomial 38,[506, 453, 1, 35, 504, 4, 428],⟨areaIndex (0,7,9),true,(154663/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[493, 454, 489, 36, 3, 5, 429],⟨areaIndex (1,7,9),true,(169847/1000000)⟩⟩, .regular ⟨.polynomial 41,[33, 492, 5],⟨areaIndex (1,2,3),true,(4293/10000)⟩⟩,
   .regular ⟨.polynomial 78,[491, 50, 10],⟨areaIndex (1,4,7),true,(402563/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 51, 10],⟨areaIndex (1,5,7),true,(211339/500000)⟩⟩,
   .regular ⟨.polynomial 46,[484, 479, 13],⟨areaIndex (2,4,8),true,(175279/500000)⟩⟩, .regular ⟨.polynomial 47,[485, 479, 10],⟨areaIndex (2,4,9),true,(73021/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(73021/250000)⟩, ⟨areaIndex (2,4,8),true,(175279/500000)⟩, ⟨areaIndex (1,5,7),true,(211339/500000)⟩,
   ⟨areaIndex (1,4,7),true,(402563/1000000)⟩, ⟨areaIndex (1,2,3),true,(4293/10000)⟩, ⟨areaIndex (1,7,9),true,(169847/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(154663/1000000)⟩, ⟨areaIndex (2,6,7),true,(11457/100000)⟩, ⟨areaIndex (0,4,6),true,(125191/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(187933/1000000)⟩, ⟨areaIndex (2,3,7),true,(20731/125000)⟩, ⟨areaIndex (4,7,9),true,(26521/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 48,[7, 481, 50],⟨areaIndex (2,6,8),true,(83171/250000)⟩⟩, .regular ⟨.polynomial 50,[477, 472, 16],⟨areaIndex (3,4,7),true,(175279/500000)⟩⟩,
   .regular ⟨.polynomial 69,[477, 23, 19],⟨areaIndex (3,5,9),true,(69483/200000)⟩⟩, .regular ⟨.polynomial 52,[17, 14, 463],⟨areaIndex (4,6,9),true,(23363/62500)⟩⟩,
   .regular ⟨.polynomial 53,[17, 466, 464],⟨areaIndex (5,6,9),true,(36183/100000)⟩⟩, .support 70 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [4, 443] ⟨areaIndex (2,4,6),true,(16677/100000)⟩,
   .regular ⟨.polynomial 71,[10],⟨areaIndex (1,2,5),true,(4293/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[464, 35, 15, 518, 50, 504, 10],⟨areaIndex (1,6,7),true,(67431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[464, 35, 55, 519, 533, 12, 1],⟨areaIndex (1,2,6),true,(11797/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[461, 22, 60, 56, 33, 43, 14],⟨areaIndex (1,6,9),true,(224899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[460, 20, 507, 48, 531, 26, 521],⟨areaIndex (0,6,7),true,(2613/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[461, 21, 508, 49, 503, 10, 484],⟨areaIndex (6,7,8),true,(125119/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(125119/1000000)⟩, ⟨areaIndex (0,6,7),true,(2613/25000)⟩, ⟨areaIndex (1,6,9),true,(224899/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(11797/62500)⟩, ⟨areaIndex (1,6,7),true,(67431/500000)⟩, ⟨areaIndex (1,2,5),true,(4293/10000)⟩,
   ⟨areaIndex (2,4,6),true,(16677/100000)⟩, ⟨areaIndex (5,6,9),true,(36183/100000)⟩, ⟨areaIndex (4,6,9),true,(23363/62500)⟩,
   ⟨areaIndex (3,5,9),true,(69483/200000)⟩, ⟨areaIndex (3,4,7),true,(175279/500000)⟩, ⟨areaIndex (2,6,8),true,(83171/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[57, 493, 53, 50, 508, 32, 479],⟨areaIndex (4,5,7),true,(53723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[457, 59, 505, 508, 510, 11, 484],⟨areaIndex (3,6,7),true,(133041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[457, 10, 4, 509, 536, 523, 50],⟨areaIndex (0,5,6),true,(39151/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[457, 10, 5, 27, 44, 482, 479],⟨areaIndex (4,6,8),true,(211997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[457, 492, 17, 504, 466, 465],⟨areaIndex (1,2,8),false,(327757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[458, 493, 18, 505, 500, 44, 486],⟨areaIndex (5,6,8),true,(9051/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[457, 4, 25, 28, 543, 542, 539],⟨areaIndex (0,1,7),true,(53607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[455, 7, 500, 26, 506, 44, 40],⟨areaIndex (3,7,9),true,(36361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[53, 2, 493, 495, 517, 22, 12],⟨areaIndex (1,7,8),true,(18513/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[54, 3, 494, 496, 18, 46],⟨areaIndex (3,8,9),true,(106619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[455, 482, 33, 36, 538, 38, 40],⟨areaIndex (0,2,7),true,(19513/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[456, 483, 34, 37, 53, 14, 523],⟨areaIndex (1,2,7),true,(21311/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(21311/125000)⟩, ⟨areaIndex (0,2,7),true,(19513/100000)⟩, ⟨areaIndex (3,8,9),true,(106619/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(18513/125000)⟩, ⟨areaIndex (3,7,9),true,(36361/250000)⟩, ⟨areaIndex (0,1,7),true,(53607/500000)⟩,
   ⟨areaIndex (5,6,8),true,(9051/40000)⟩, ⟨areaIndex (1,2,8),false,(327757/500000)⟩, ⟨areaIndex (4,6,8),true,(211997/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(39151/250000)⟩, ⟨areaIndex (3,6,7),true,(133041/1000000)⟩, ⟨areaIndex (4,5,7),true,(53723/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 55,[13, 484],⟨areaIndex (0,4,9),true,(70437/100000)⟩⟩, .regular ⟨.polynomial 56,[14, 485],⟨areaIndex (0,5,9),true,(70437/100000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 486],⟨areaIndex (1,4,9),true,(91839/125000)⟩⟩, .regular ⟨.polynomial 58,[19, 487],⟨areaIndex (1,5,9),true,(91839/125000)⟩⟩,
   .regular ⟨.polynomial 60,[484, 539, 13],⟨areaIndex (3,5,6),false,(313521/500000)⟩⟩, .regular ⟨.polynomial 61,[52, 35, 9],⟨areaIndex (0,3,9),true,(441807/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 527, 40],⟨areaIndex (1,2,3),true,(53667/125000)⟩⟩, .regular ⟨.polynomial 72,[22, 526, 25],⟨areaIndex (1,2,4),true,(224261/500000)⟩⟩,
   .regular ⟨.polynomial 79,[527, 524, 16],⟨areaIndex (1,4,8),true,(397997/1000000)⟩⟩, .regular ⟨.polynomial 63,[509, 506, 17],⟨areaIndex (3,4,6),true,(397997/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[509, 507, 16],⟨areaIndex (3,5,6),true,(16491/40000)⟩⟩, .regular ⟨.polynomial 75,[510, 13, 52],⟨areaIndex (3,5,9),true,(17371/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(17371/50000)⟩, ⟨areaIndex (3,5,6),true,(16491/40000)⟩, ⟨areaIndex (3,4,6),true,(397997/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(397997/1000000)⟩, ⟨areaIndex (1,2,4),true,(224261/500000)⟩, ⟨areaIndex (1,2,3),true,(53667/125000)⟩,
   ⟨areaIndex (0,3,9),true,(441807/1000000)⟩, ⟨areaIndex (3,5,6),false,(313521/500000)⟩, ⟨areaIndex (1,5,9),true,(91839/125000)⟩,
   ⟨areaIndex (1,4,9),true,(91839/125000)⟩, ⟨areaIndex (0,5,9),true,(70437/100000)⟩, ⟨areaIndex (0,4,9),true,(70437/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 64,[22, 16, 496],⟨areaIndex (3,6,9),true,(74297/200000)⟩⟩, .regular ⟨.polynomial 80,[562, 10, 560, 537, 486],⟨areaIndex (0,1,9),true,(100831/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[536, 511, 47, 513, 9],⟨areaIndex (1,3,8),true,(3591/25000)⟩⟩, .regular ⟨.polynomial 66,[514, 2, 3, 512, 10],⟨areaIndex (3,8,9),true,(1666/15625)⟩⟩,
   .regular ⟨.polynomial 67,[556, 507, 549, 41, 494],⟨areaIndex (2,4,5),true,(37183/250000)⟩⟩, .regular ⟨.polynomial 13,[550, 505, 16, 508, 495],⟨areaIndex (4,5,9),true,(130759/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 42, 17, 542, 485],⟨areaIndex (0,2,9),true,(53113/500000)⟩⟩, .regular ⟨.polynomial 19,[510, 13, 507, 555, 1, 466, 500],⟨areaIndex (5,8,9),true,(147807/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 52, 534, 565, 12, 555, 491],⟨areaIndex (0,2,6),true,(178991/1000000)⟩⟩, .regular ⟨.polynomial 23,[531, 6, 526, 544, 46, 542, 495],⟨areaIndex (4,7,8),true,(164559/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[506, 545, 57, 55, 42, 543, 492],⟨areaIndex (4,6,7),true,(174741/1000000)⟩⟩, .regular ⟨.polynomial 25,[507, 545, 509, 56, 42, 544, 493],⟨areaIndex (5,6,7),true,(175841/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(175841/1000000)⟩, ⟨areaIndex (4,6,7),true,(174741/1000000)⟩, ⟨areaIndex (4,7,8),true,(164559/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(178991/1000000)⟩, ⟨areaIndex (5,8,9),true,(147807/1000000)⟩, ⟨areaIndex (0,2,9),true,(53113/500000)⟩,
   ⟨areaIndex (4,5,9),true,(130759/1000000)⟩, ⟨areaIndex (2,4,5),true,(37183/250000)⟩, ⟨areaIndex (3,8,9),true,(1666/15625)⟩,
   ⟨areaIndex (1,3,8),true,(3591/25000)⟩, ⟨areaIndex (0,1,9),true,(100831/1000000)⟩, ⟨areaIndex (3,6,9),true,(74297/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 76,[557, 38, 6, 569, 22, 543, 501],⟨areaIndex (1,5,6),true,(22403/200000)⟩⟩, .regular ⟨.polynomial 30,[36, 536, 511, 539, 7, 59, 426],⟨areaIndex (4,7,9),true,(53043/500000)⟩⟩,
   .regular ⟨.polynomial 31,[563, 531, 526, 27, 473, 536, 504],⟨areaIndex (2,3,7),true,(165851/1000000)⟩⟩, .regular ⟨.polynomial 34,[575, 46, 562, 23, 572, 15, 502],⟨areaIndex (1,3,6),true,(187947/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[575, 47, 547, 26, 573, 10, 494],⟨areaIndex (0,4,6),true,(31299/250000)⟩⟩, .regular ⟨.polynomial 37,[569, 513, 53, 42, 10, 6, 506],⟨areaIndex (2,6,7),true,(7161/62500)⟩⟩,
   .regular ⟨.polynomial 39,[553, 514, 549, 34, 2, 4, 489],⟨areaIndex (1,7,9),true,(169853/1000000)⟩⟩, .regular ⟨.polynomial 41,[31, 552, 4],⟨areaIndex (1,2,3),true,(429339/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[551, 48, 9],⟨areaIndex (1,4,7),true,(402603/1000000)⟩⟩, .regular ⟨.polynomial 46,[543, 538, 11],⟨areaIndex (2,4,8),true,(350559/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[544, 538, 8],⟨areaIndex (2,4,9),true,(146043/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 540, 47],⟨areaIndex (2,6,8),true,(66539/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(66539/200000)⟩, ⟨areaIndex (2,4,9),true,(146043/500000)⟩, ⟨areaIndex (2,4,8),true,(350559/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(402603/1000000)⟩, ⟨areaIndex (1,2,3),true,(429339/1000000)⟩, ⟨areaIndex (1,7,9),true,(169853/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(7161/62500)⟩, ⟨areaIndex (0,4,6),true,(31299/250000)⟩, ⟨areaIndex (1,3,6),true,(187947/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(165851/1000000)⟩, ⟨areaIndex (4,7,9),true,(53043/500000)⟩, ⟨areaIndex (1,5,6),true,(22403/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 69,[535, 20, 16],⟨areaIndex (3,5,9),true,(347431/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 11, 521],⟨areaIndex (4,6,9),true,(373827/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 524, 522],⟨areaIndex (5,6,9),true,(361841/1000000)⟩⟩, .support 70 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [3, 501] ⟨areaIndex (2,4,6),true,(20847/125000)⟩,
   .regular ⟨.polynomial 71,[8],⟨areaIndex (1,2,5),true,(429339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[522, 31, 12, 576, 46, 562, 8],⟨areaIndex (1,6,7),true,(13487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[522, 31, 51, 577, 591, 10, 1],⟨areaIndex (1,2,6),true,(47191/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[519, 19, 56, 52, 29, 39, 12],⟨areaIndex (1,6,9),true,(112457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[518, 17, 565, 44, 589, 23, 579],⟨areaIndex (0,6,7),true,(104523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[519, 18, 566, 45, 561, 9, 542],⟨areaIndex (6,7,8),true,(391/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[53, 551, 49, 46, 566, 29, 537],⟨areaIndex (4,5,7),true,(13431/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[513, 8, 3, 22, 38, 538, 535],⟨areaIndex (4,6,8),true,(212057/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(212057/1000000)⟩, ⟨areaIndex (4,5,7),true,(13431/125000)⟩, ⟨areaIndex (6,7,8),true,(391/3125)⟩,
   ⟨areaIndex (0,6,7),true,(104523/1000000)⟩, ⟨areaIndex (1,6,9),true,(112457/500000)⟩, ⟨areaIndex (1,2,6),true,(47191/250000)⟩,
   ⟨areaIndex (1,6,7),true,(13487/100000)⟩, ⟨areaIndex (1,2,5),true,(429339/1000000)⟩, ⟨areaIndex (2,4,6),true,(20847/125000)⟩,
   ⟨areaIndex (5,6,9),true,(361841/1000000)⟩, ⟨areaIndex (4,6,9),true,(373827/1000000)⟩, ⟨areaIndex (3,5,9),true,(347431/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[513, 548, 14, 560, 555, 37, 541],⟨areaIndex (5,6,8),true,(226367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[512, 59, 19, 22, 598, 597, 594],⟨areaIndex (0,1,7),true,(21443/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,3,9, true⟩,[510, 4, 555, 20, 561, 37, 34],⟨areaIndex (3,7,9),true,(2909/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[46, 2, 548, 550, 573, 23],⟨areaIndex (1,3,8),true,(71821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[47, 3, 549, 551, 15, 39],⟨areaIndex (3,8,9),true,(53313/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,0,2, false⟩,[510, 537, 27, 30, 593, 32, 34],⟨areaIndex (0,2,7),true,(3049/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[511, 538, 28, 31, 46, 11, 578],⟨areaIndex (1,2,7),true,(341/2000)⟩⟩, .regular ⟨.polynomial 55,[10, 539],⟨areaIndex (0,4,9),true,(704373/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 540],⟨areaIndex (0,5,9),true,(704373/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 541],⟨areaIndex (1,4,9),true,(2296/3125)⟩⟩,
   .regular ⟨.polynomial 58,[16, 542],⟨areaIndex (1,5,9),true,(2296/3125)⟩⟩, .regular ⟨.polynomial 0,[4, 580, 32],⟨areaIndex (1,2,3),true,(429351/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(429351/1000000)⟩, ⟨areaIndex (1,5,9),true,(2296/3125)⟩, ⟨areaIndex (1,4,9),true,(2296/3125)⟩,
   ⟨areaIndex (0,5,9),true,(704373/1000000)⟩, ⟨areaIndex (0,4,9),true,(704373/1000000)⟩, ⟨areaIndex (1,2,7),true,(341/2000)⟩,
   ⟨areaIndex (0,2,7),true,(3049/15625)⟩, ⟨areaIndex (3,8,9),true,(53313/500000)⟩, ⟨areaIndex (1,3,8),true,(71821/500000)⟩,
   ⟨areaIndex (3,7,9),true,(2909/20000)⟩, ⟨areaIndex (0,1,7),true,(21443/200000)⟩, ⟨areaIndex (5,6,8),true,(226367/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 72,[17, 579, 20],⟨areaIndex (1,2,4),true,(22427/50000)⟩⟩, .regular ⟨.polynomial 79,[580, 577, 13],⟨areaIndex (1,4,8),true,(398057/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[562, 559, 14],⟨areaIndex (3,4,6),true,(398057/1000000)⟩⟩, .regular ⟨.polynomial 74,[562, 560, 14],⟨areaIndex (3,5,6),true,(412367/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[563, 11, 44],⟨areaIndex (3,5,9),true,(347433/1000000)⟩⟩, .regular ⟨.polynomial 80,[614, 7, 612, 589, 538],⟨areaIndex (0,1,9),true,(3151/31250)⟩⟩,
   .regular ⟨.polynomial 13,[599, 554, 10, 557, 544],⟨areaIndex (4,5,9),true,(3269/25000)⟩⟩, .regular ⟨.polynomial 14,[1, 32, 11, 591, 534],⟨areaIndex (0,2,9),true,(106227/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 39, 582, 613, 7, 603, 539],⟨areaIndex (0,2,6),true,(89499/500000)⟩⟩, .regular ⟨.polynomial 23,[579, 17, 574, 592, 35, 590, 543],⟨areaIndex (4,7,8),true,(2057/12500)⟩⟩,
   .regular ⟨.polynomial 24,[554, 593, 44, 42, 32, 591, 540],⟨areaIndex (4,6,7),true,(87373/500000)⟩⟩, .regular ⟨.polynomial 25,[555, 593, 557, 43, 32, 592, 541],⟨areaIndex (5,6,7),true,(43961/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(43961/250000)⟩, ⟨areaIndex (4,6,7),true,(87373/500000)⟩, ⟨areaIndex (4,7,8),true,(2057/12500)⟩,
   ⟨areaIndex (0,2,6),true,(89499/500000)⟩, ⟨areaIndex (0,2,9),true,(106227/1000000)⟩, ⟨areaIndex (4,5,9),true,(3269/25000)⟩,
   ⟨areaIndex (0,1,9),true,(3151/31250)⟩, ⟨areaIndex (3,5,9),true,(347433/1000000)⟩, ⟨areaIndex (3,5,6),true,(412367/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(398057/1000000)⟩, ⟨areaIndex (1,4,8),true,(398057/1000000)⟩, ⟨areaIndex (1,2,4),true,(22427/50000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 76,[605, 28, 5, 617, 15, 591, 549],⟨areaIndex (1,5,6),true,(112017/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 584, 559, 587, 6, 46, 474],⟨areaIndex (4,7,9),true,(106087/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[611, 579, 574, 20, 521, 584, 552],⟨areaIndex (2,3,7),true,(41463/250000)⟩⟩, .regular ⟨.polynomial 34,[623, 36, 610, 16, 620, 10, 550],⟨areaIndex (1,3,6),true,(187951/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[623, 37, 595, 19, 621, 9, 542],⟨areaIndex (0,4,6),true,(62599/500000)⟩⟩, .regular ⟨.polynomial 39,[600, 561, 596, 26, 1, 3, 536],⟨areaIndex (1,7,9),true,(33971/200000)⟩⟩,
   .regular ⟨.polynomial 78,[597, 36, 7],⟨areaIndex (1,4,7),true,(50327/125000)⟩⟩, .regular ⟨.polynomial 46,[589, 584, 9],⟨areaIndex (2,4,8),true,(2191/6250)⟩⟩,
   .regular ⟨.polynomial 47,[590, 584, 6],⟨areaIndex (2,4,9),true,(292087/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 7, 565],⟨areaIndex (4,6,9),true,(373833/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 568, 566],⟨areaIndex (5,6,9),true,(90461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[564, 20, 6, 618, 33, 604, 4],⟨areaIndex (1,6,7),true,(134873/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(134873/1000000)⟩, ⟨areaIndex (5,6,9),true,(90461/250000)⟩, ⟨areaIndex (4,6,9),true,(373833/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(292087/1000000)⟩, ⟨areaIndex (2,4,8),true,(2191/6250)⟩, ⟨areaIndex (1,4,7),true,(50327/125000)⟩,
   ⟨areaIndex (1,7,9),true,(33971/200000)⟩, ⟨areaIndex (0,4,6),true,(62599/500000)⟩, ⟨areaIndex (1,3,6),true,(187951/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(41463/250000)⟩, ⟨areaIndex (4,7,9),true,(106087/1000000)⟩, ⟨areaIndex (1,5,6),true,(112017/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[560, 12, 39, 93, 18, 25, 6],⟨areaIndex (1,6,9),true,(5623/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[559, 10, 606, 30, 630, 16, 620],⟨areaIndex (0,6,7),true,(26131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[553, 4, 1, 605, 632, 619, 29],⟨areaIndex (0,5,6),true,(31321/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,4,8, true⟩,[553, 4, 2, 14, 25, 578, 575],⟨areaIndex (4,6,8),true,(212081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[553, 588, 8, 600, 595, 24, 581],⟨areaIndex (5,6,8),true,(113203/500000)⟩⟩, .regular ⟨.polynomial 56,[3, 573],⟨areaIndex (0,5,9),true,(352187/500000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 574],⟨areaIndex (1,4,9),true,(734723/1000000)⟩⟩, .regular ⟨.polynomial 60,[571, 626, 4],⟨areaIndex (3,5,6),false,(627041/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[592, 589, 4],⟨areaIndex (3,4,6),true,(398081/1000000)⟩⟩, .regular ⟨.polynomial 74,[592, 590, 4],⟨areaIndex (3,5,6),true,(206203/500000)⟩⟩,
   .regular ⟨.polynomial 24,[578, 617, 20, 18, 12, 615, 564],⟨areaIndex (4,6,7),true,(174747/1000000)⟩⟩, .regular ⟨.polynomial 25,[579, 617, 581, 19, 12, 616, 565],⟨areaIndex (5,6,7),true,(35169/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(35169/200000)⟩, ⟨areaIndex (4,6,7),true,(174747/1000000)⟩, ⟨areaIndex (3,5,6),true,(206203/500000)⟩,
   ⟨areaIndex (3,4,6),true,(398081/1000000)⟩, ⟨areaIndex (3,5,6),false,(627041/1000000)⟩, ⟨areaIndex (1,4,9),true,(734723/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(352187/500000)⟩, ⟨areaIndex (5,6,8),true,(113203/500000)⟩, ⟨areaIndex (4,6,8),true,(212081/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(31321/200000)⟩, ⟨areaIndex (0,6,7),true,(26131/250000)⟩, ⟨areaIndex (1,6,9),true,(5623/25000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 76,[629, 11, 29, 641, 6, 615, 573],⟨areaIndex (1,5,6),true,(56009/500000)⟩⟩, .regular ⟨.polynomial 37,[637, 581, 16, 11, 29, 2, 574],⟨areaIndex (2,6,7),true,(114579/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[617, 14, 3],⟨areaIndex (1,4,7),true,(20131/50000)⟩⟩, .regular ⟨.polynomial 44,[2, 15, 3],⟨areaIndex (1,5,7),true,(26421/62500)⟩⟩,
   .regular ⟨.polynomial 48,[2, 605, 54],⟨areaIndex (2,6,8),true,(332699/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 587, 585],⟨areaIndex (5,6,9),true,(72369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,1,7, false⟩,[583, 9, 25, 637, 52, 623, 3],⟨areaIndex (1,6,7),true,(67437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[568, 603, 23, 615, 610, 9, 596],⟨areaIndex (5,6,8),true,(226423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[12, 0, 601, 603, 625, 4, 1],⟨areaIndex (1,7,8),true,(29623/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(29623/200000)⟩, ⟨areaIndex (5,6,8),true,(226423/1000000)⟩, ⟨areaIndex (1,6,7),true,(67437/500000)⟩,
   ⟨areaIndex (5,6,9),true,(72369/200000)⟩, ⟨areaIndex (2,6,8),true,(332699/1000000)⟩, ⟨areaIndex (1,5,7),true,(26421/62500)⟩,
   ⟨areaIndex (1,4,7),true,(20131/50000)⟩, ⟨areaIndex (2,6,7),true,(114579/1000000)⟩, ⟨areaIndex (1,5,6),true,(56009/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(352187/500000)⟩, ⟨areaIndex (1,2,4),false,(775493/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(734723/1000000)⟩, ⟨areaIndex (1,7,8),true,(29623/200000)⟩, ⟨areaIndex (2,4,8),true,(2191/6250)⟩,
   ⟨areaIndex (2,6,8),true,(332699/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(72369/200000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhlpmStage1
