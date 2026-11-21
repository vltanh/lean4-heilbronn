module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmpmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-31501772971) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (18698762183) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-2929021619) 7085937500)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (3, 5, 8) false ((mkRat (28755109817) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (71603116589) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (327890724961) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   .cluster 0 4 7 9 5 6⟩

def bittt_node_rpmpmmpmpmmpEndInput : Box := [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7089) 40000), (mkRat (19263) 31250)), ((mkRat (169007) 1000000), (mkRat (645317) 1000000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (906013) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))]

def bittt_node_rpmpmmpmpmmpEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpmpmmpEndSignData1 : List SignStep := (bittt_node_rpmpmmpmpmmpEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmpEndFacts1 : List SFact := bittt_node_rpmpmmpmpmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmpEndFacts0
theorem bittt_node_rpmpmmpmpmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmpEndInput bittt_node_rpmpmmpmpmmpEndFacts0 bittt_node_rpmpmmpmpmmpEndSignData1 = some bittt_node_rpmpmmpmpmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmpEndSignData2 : List SignStep := (bittt_node_rpmpmmpmpmmpEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmpEndFacts2 : List SFact := bittt_node_rpmpmmpmpmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmpEndFacts1
theorem bittt_node_rpmpmmpmpmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmpEndInput bittt_node_rpmpmmpmpmmpEndFacts1 bittt_node_rpmpmmpmpmmpEndSignData2 = some bittt_node_rpmpmmpmpmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmpEndSignData3 : List SignStep := (bittt_node_rpmpmmpmpmmpEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmpEndFacts3 : List SFact := bittt_node_rpmpmmpmpmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmpEndFacts2
theorem bittt_node_rpmpmmpmpmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmpEndInput bittt_node_rpmpmmpmpmmpEndFacts2 bittt_node_rpmpmmpmpmmpEndSignData3 = some bittt_node_rpmpmmpmpmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmpEndSignData4 : List SignStep := (bittt_node_rpmpmmpmpmmpEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmpEndFacts4 : List SFact := bittt_node_rpmpmmpmpmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmpEndFacts3
theorem bittt_node_rpmpmmpmpmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmpEndInput bittt_node_rpmpmmpmpmmpEndFacts3 bittt_node_rpmpmmpmpmmpEndSignData4 = some bittt_node_rpmpmmpmpmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmpEndSignData5 : List SignStep := (bittt_node_rpmpmmpmpmmpEnd.signs.drop 32).take 6
def bittt_node_rpmpmmpmpmmpEndFacts5 : List SFact := bittt_node_rpmpmmpmpmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmpEndFacts4
theorem bittt_node_rpmpmmpmpmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmpEndInput bittt_node_rpmpmmpmpmmpEndFacts4 bittt_node_rpmpmmpmpmmpEndSignData5 = some bittt_node_rpmpmmpmpmmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmpEndInput bittt_node_rpmpmmpmpmmpEndFacts0 bittt_node_rpmpmmpmpmmpEnd.signs = some bittt_node_rpmpmmpmpmmpEndFacts5 := by
  let chunks := bittt_node_rpmpmmpmpmmpEndSignData1 ++ (bittt_node_rpmpmmpmpmmpEndSignData2 ++ (bittt_node_rpmpmmpmpmmpEndSignData3 ++ (bittt_node_rpmpmmpmpmmpEndSignData4 ++ (bittt_node_rpmpmmpmpmmpEndSignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmpEndInput bittt_node_rpmpmmpmpmmpEndFacts0 steps = some bittt_node_rpmpmmpmpmmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmpEndSigns4_checked (bittt_node_rpmpmmpmpmmpEndSigns5_checked)))))

theorem bittt_node_rpmpmmpmpmmpEnd_checked : bittt_node_rpmpmmpmpmmpEnd.check .bittt bittt_node_rpmpmmpmpmmpEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmpmmpmpmmpEndSigns_checked
  decide +kernel

def bittt_node_rpmpmmpmpmmp : Branch :=
  .geometry bittt_node_rpmpmmpmpmmpEnd

theorem bittt_node_rpmpmmpmpmmp_checked : bittt_node_rpmpmmpmpmmp.check .bittt [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7089) 40000), (mkRat (19263) 31250)), ((mkRat (169007) 1000000), (mkRat (645317) 1000000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (906013) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmpmmpmpmmpEnd.check .bittt bittt_node_rpmpmmpmpmmpEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rpmpmmpmpmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
