module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1209175371) 9070000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (19265129293) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-92729606507) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (3, 5, 8) false ((mkRat (6955248181) 125000000000)),
    .box (4, 5, 7) true ((mkRat (90622759199) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (328237163567) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 7), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false)],
   .cluster 0 8 3 9 5 6⟩

def bittt_node_rpmpmmpmpmpEndInput : Box := [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (168129) 1000000), (mkRat (646457) 1000000)), ((mkRat (106987) 500000), (mkRat (25741) 40000)), ((mkRat (98071) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))]

def bittt_node_rpmpmmpmpmpEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpmpmpEndSignData1 : List SignStep := (bittt_node_rpmpmmpmpmpEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmpEndFacts1 : List SFact := bittt_node_rpmpmmpmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmpEndFacts0
theorem bittt_node_rpmpmmpmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmpEndInput bittt_node_rpmpmmpmpmpEndFacts0 bittt_node_rpmpmmpmpmpEndSignData1 = some bittt_node_rpmpmmpmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmpEndSignData2 : List SignStep := (bittt_node_rpmpmmpmpmpEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmpEndFacts2 : List SFact := bittt_node_rpmpmmpmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmpEndFacts1
theorem bittt_node_rpmpmmpmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmpEndInput bittt_node_rpmpmmpmpmpEndFacts1 bittt_node_rpmpmmpmpmpEndSignData2 = some bittt_node_rpmpmmpmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmpEndSignData3 : List SignStep := (bittt_node_rpmpmmpmpmpEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmpEndFacts3 : List SFact := bittt_node_rpmpmmpmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmpEndFacts2
theorem bittt_node_rpmpmmpmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmpEndInput bittt_node_rpmpmmpmpmpEndFacts2 bittt_node_rpmpmmpmpmpEndSignData3 = some bittt_node_rpmpmmpmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmpEndSignData4 : List SignStep := (bittt_node_rpmpmmpmpmpEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmpEndFacts4 : List SFact := bittt_node_rpmpmmpmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmpEndFacts3
theorem bittt_node_rpmpmmpmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmpEndInput bittt_node_rpmpmmpmpmpEndFacts3 bittt_node_rpmpmmpmpmpEndSignData4 = some bittt_node_rpmpmmpmpmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmpEndSignData5 : List SignStep := (bittt_node_rpmpmmpmpmpEnd.signs.drop 32).take 6
def bittt_node_rpmpmmpmpmpEndFacts5 : List SFact := bittt_node_rpmpmmpmpmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmpEndFacts4
theorem bittt_node_rpmpmmpmpmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmpEndInput bittt_node_rpmpmmpmpmpEndFacts4 bittt_node_rpmpmmpmpmpEndSignData5 = some bittt_node_rpmpmmpmpmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmpEndInput bittt_node_rpmpmmpmpmpEndFacts0 bittt_node_rpmpmmpmpmpEnd.signs = some bittt_node_rpmpmmpmpmpEndFacts5 := by
  let chunks := bittt_node_rpmpmmpmpmpEndSignData1 ++ (bittt_node_rpmpmmpmpmpEndSignData2 ++ (bittt_node_rpmpmmpmpmpEndSignData3 ++ (bittt_node_rpmpmmpmpmpEndSignData4 ++ (bittt_node_rpmpmmpmpmpEndSignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmpEndInput bittt_node_rpmpmmpmpmpEndFacts0 steps = some bittt_node_rpmpmmpmpmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmpmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmpmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmpmpEndSigns4_checked (bittt_node_rpmpmmpmpmpEndSigns5_checked)))))

theorem bittt_node_rpmpmmpmpmpEnd_checked : bittt_node_rpmpmmpmpmpEnd.check .bittt bittt_node_rpmpmmpmpmpEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmpmmpmpmpEndSigns_checked
  decide +kernel

def bittt_node_rpmpmmpmpmp : Branch :=
  .geometry bittt_node_rpmpmmpmpmpEnd

theorem bittt_node_rpmpmmpmpmp_checked : bittt_node_rpmpmmpmpmp.check .bittt [((mkRat (328901) 1000000), 1), ((mkRat (325099) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (168129) 1000000), (mkRat (646457) 1000000)), ((mkRat (106987) 500000), (mkRat (25741) 40000)), ((mkRat (98071) 250000), (mkRat (907) 1000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (488829) 1000000), (mkRat (441077) 500000)), ((mkRat (739461) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (780757) 1000000))] (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  change bittt_node_rpmpmmpmpmpEnd.check .bittt bittt_node_rpmpmmpmpmpEndInput (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true
  rw [bittt_node_rpmpmmpmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
