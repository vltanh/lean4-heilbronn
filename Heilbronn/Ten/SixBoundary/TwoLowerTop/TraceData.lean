module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Signs

/-! The 267 nodes of the printed orientation tree. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open Cover SignTrace TwoLowerSide

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def assumptionsX0039 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0039 : List SFact := assumptionsX0039 ++ startingSigns false

def deduceX0039 : List Deduction :=
  [.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,3,5,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,3,1,7,8⟩ (Bracket.fact (6,7,8) false)]

def signsX0039 : List SFact := (deduceX0039.reverse.map Deduction.fact) ++ initialX0039

theorem traceX0039_checked : replay initialX0039 deduceX0039 = some signsX0039 := by
  decide +kernel

def assumptionsX0040 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0040 : List SFact := assumptionsX0040 ++ signsX0039

def deduceX0040 : List Deduction :=
  [.plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,4,8) true),
   .plucker ⟨8,0,3,4,1⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,4,1⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,6) false),
   .plucker ⟨8,3,4,1,7⟩ (Bracket.fact (8,4,7) false),
   .plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0040 : List SFact := (deduceX0040.reverse.map Deduction.fact) ++ initialX0040

theorem traceX0040_checked : replay initialX0040 deduceX0040 = some signsX0040 := by
  decide +kernel

def assumptionsX0041 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0041 : List SFact := assumptionsX0041 ++ signsX0039

theorem conflictX0041 : Bracket.read (4,8,9) (signsX0039) = some false := by
  decide +kernel

def assumptionsX0042 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0042 : List SFact := assumptionsX0042 ++ signsX0039

theorem conflictX0042 : Bracket.read (4,8,9) (signsX0039) = some false := by
  decide +kernel

def assumptionsX0043 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0043 : List SFact := assumptionsX0043 ++ signsX0039

theorem conflictX0043 : Bracket.read (5,8,9) (signsX0039) = some true := by
  decide +kernel

def assumptionsX0044 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0044 : List SFact := assumptionsX0044 ++ signsX0039

theorem conflictX0044 : Bracket.read (4,8,9) (signsX0039) = some false := by
  decide +kernel

def assumptionsX0045 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0045 : List SFact := assumptionsX0045 ++ signsX0039

theorem conflictX0045 : Bracket.read (4,8,9) (signsX0039) = some false := by
  decide +kernel

def assumptionsX0046 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0046 : List SFact := assumptionsX0046 ++ signsX0039

theorem conflictX0046 : Bracket.read (5,8,9) (signsX0039) = some true := by
  decide +kernel

def assumptionsX0047 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0047 : List SFact := assumptionsX0047 ++ signsX0039

def deduceX0047 : List Deduction :=
  []

def signsX0047 : List SFact := (deduceX0047.reverse.map Deduction.fact) ++ initialX0047

theorem traceX0047_checked : replay initialX0047 deduceX0047 = some signsX0047 := by
  decide +kernel

def assumptionsX0048 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0048 : List SFact := assumptionsX0048 ++ signsX0047

def deduceX0048 : List Deduction :=
  [.plucker ⟨6,3,5,8,9⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false),
   .plucker ⟨8,5,1,6,7⟩ (Bracket.fact (8,5,7) true)]

def signsX0048 : List SFact := (deduceX0048.reverse.map Deduction.fact) ++ initialX0048

theorem traceX0048_checked : replay initialX0048 deduceX0048 = some signsX0048 := by
  decide +kernel

def assumptionsX0049 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0049 : List SFact := assumptionsX0049 ++ signsX0048

def deduceX0049 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,5,6,9⟩ (Bracket.fact (2,5,6) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) true)]

def signsX0049 : List SFact := (deduceX0049.reverse.map Deduction.fact) ++ initialX0049

theorem traceX0049_checked : replay initialX0049 deduceX0049 = some signsX0049 := by
  decide +kernel

def assumptionsX0050 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0050 : List SFact := assumptionsX0050 ++ signsX0049

def deduceX0050 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)]

def signsX0050 : List SFact := (deduceX0050.reverse.map Deduction.fact) ++ initialX0050

theorem traceX0050_checked : replay initialX0050 deduceX0050 = some signsX0050 := by
  decide +kernel

def assumptionsX0051 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0051 : List SFact := assumptionsX0051 ++ signsX0049

def deduceX0051 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)]

def signsX0051 : List SFact := (deduceX0051.reverse.map Deduction.fact) ++ initialX0051

theorem traceX0051_checked : replay initialX0051 deduceX0051 = some signsX0051 := by
  decide +kernel

def assumptionsX0052 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0052 : List SFact := assumptionsX0052 ++ signsX0049

def deduceX0052 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) false)]

def signsX0052 : List SFact := (deduceX0052.reverse.map Deduction.fact) ++ initialX0052

theorem traceX0052_checked : replay initialX0052 deduceX0052 = some signsX0052 := by
  decide +kernel

def assumptionsX0053 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0053 : List SFact := assumptionsX0053 ++ signsX0052

def deduceX0053 : List Deduction :=
  [.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0053 : List SFact := (deduceX0053.reverse.map Deduction.fact) ++ initialX0053

theorem traceX0053_checked : replay initialX0053 deduceX0053 = some signsX0053 := by
  decide +kernel

def assumptionsX0054 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0054 : List SFact := assumptionsX0054 ++ signsX0053

def deduceX0054 : List Deduction :=
  [.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false),
   .plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)]

def signsX0054 : List SFact := (deduceX0054.reverse.map Deduction.fact) ++ initialX0054

theorem traceX0054_checked : replay initialX0054 deduceX0054 = some signsX0054 := by
  decide +kernel

def assumptionsX0055 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0055 : List SFact := assumptionsX0055 ++ signsX0053

def deduceX0055 : List Deduction :=
  []

def signsX0055 : List SFact := (deduceX0055.reverse.map Deduction.fact) ++ initialX0055

theorem traceX0055_checked : replay initialX0055 deduceX0055 = some signsX0055 := by
  decide +kernel

def assumptionsX0056 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0056 : List SFact := assumptionsX0056 ++ signsX0055

def deduceX0056 : List Deduction :=
  [.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,8) true),
   .plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,2,3,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0056 : List SFact := (deduceX0056.reverse.map Deduction.fact) ++ initialX0056

theorem traceX0056_checked : replay initialX0056 deduceX0056 = some signsX0056 := by
  decide +kernel

def assumptionsX0057 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0057 : List SFact := assumptionsX0057 ++ signsX0055

def deduceX0057 : List Deduction :=
  []

def signsX0057 : List SFact := (deduceX0057.reverse.map Deduction.fact) ++ initialX0057

theorem traceX0057_checked : replay initialX0057 deduceX0057 = some signsX0057 := by
  decide +kernel

def assumptionsX0058 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0058 : List SFact := assumptionsX0058 ++ signsX0057

def deduceX0058 : List Deduction :=
  [.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,8) true)]

def signsX0058 : List SFact := (deduceX0058.reverse.map Deduction.fact) ++ initialX0058

theorem traceX0058_checked : replay initialX0058 deduceX0058 = some signsX0058 := by
  decide +kernel

def assumptionsX0059 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0059 : List SFact := assumptionsX0059 ++ signsX0057

def deduceX0059 : List Deduction :=
  []

def signsX0059 : List SFact := (deduceX0059.reverse.map Deduction.fact) ++ initialX0059

theorem traceX0059_checked : replay initialX0059 deduceX0059 = some signsX0059 := by
  decide +kernel

def assumptionsX0060 : List SFact := [Bracket.fact (0,5,7) true]

def initialX0060 : List SFact := assumptionsX0060 ++ signsX0059

def deduceX0060 : List Deduction :=
  [.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false)]

def signsX0060 : List SFact := (deduceX0060.reverse.map Deduction.fact) ++ initialX0060

theorem traceX0060_checked : replay initialX0060 deduceX0060 = some signsX0060 := by
  decide +kernel

def assumptionsX0061 : List SFact := [Bracket.fact (0,5,7) false]

def initialX0061 : List SFact := assumptionsX0061 ++ signsX0059

def deduceX0061 : List Deduction :=
  []

def signsX0061 : List SFact := (deduceX0061.reverse.map Deduction.fact) ++ initialX0061

theorem traceX0061_checked : replay initialX0061 deduceX0061 = some signsX0061 := by
  decide +kernel

def assumptionsX0062 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0062 : List SFact := assumptionsX0062 ++ signsX0053

def deduceX0062 : List Deduction :=
  [.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)]

def signsX0062 : List SFact := (deduceX0062.reverse.map Deduction.fact) ++ initialX0062

theorem traceX0062_checked : replay initialX0062 deduceX0062 = some signsX0062 := by
  decide +kernel

def assumptionsX0063 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0063 : List SFact := assumptionsX0063 ++ signsX0053

def deduceX0063 : List Deduction :=
  [.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)]

def signsX0063 : List SFact := (deduceX0063.reverse.map Deduction.fact) ++ initialX0063

theorem traceX0063_checked : replay initialX0063 deduceX0063 = some signsX0063 := by
  decide +kernel

def assumptionsX0064 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0064 : List SFact := assumptionsX0064 ++ signsX0053

def deduceX0064 : List Deduction :=
  []

def signsX0064 : List SFact := (deduceX0064.reverse.map Deduction.fact) ++ initialX0064

theorem traceX0064_checked : replay initialX0064 deduceX0064 = some signsX0064 := by
  decide +kernel

def assumptionsX0065 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0065 : List SFact := assumptionsX0065 ++ signsX0053

def deduceX0065 : List Deduction :=
  [.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)]

def signsX0065 : List SFact := (deduceX0065.reverse.map Deduction.fact) ++ initialX0065

theorem traceX0065_checked : replay initialX0065 deduceX0065 = some signsX0065 := by
  decide +kernel

def assumptionsX0066 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0066 : List SFact := assumptionsX0066 ++ signsX0052

def deduceX0066 : List Deduction :=
  [.plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,6,8) false)]

def signsX0066 : List SFact := (deduceX0066.reverse.map Deduction.fact) ++ initialX0066

theorem traceX0066_checked : replay initialX0066 deduceX0066 = some signsX0066 := by
  decide +kernel

def assumptionsX0067 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0067 : List SFact := assumptionsX0067 ++ signsX0066

def deduceX0067 : List Deduction :=
  []

def signsX0067 : List SFact := (deduceX0067.reverse.map Deduction.fact) ++ initialX0067

theorem traceX0067_checked : replay initialX0067 deduceX0067 = some signsX0067 := by
  decide +kernel

def assumptionsX0068 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0068 : List SFact := assumptionsX0068 ++ signsX0067

def deduceX0068 : List Deduction :=
  [.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)]

def signsX0068 : List SFact := (deduceX0068.reverse.map Deduction.fact) ++ initialX0068

theorem traceX0068_checked : replay initialX0068 deduceX0068 = some signsX0068 := by
  decide +kernel

def assumptionsX0069 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0069 : List SFact := assumptionsX0069 ++ signsX0067

def deduceX0069 : List Deduction :=
  []

def signsX0069 : List SFact := (deduceX0069.reverse.map Deduction.fact) ++ initialX0069

theorem traceX0069_checked : replay initialX0069 deduceX0069 = some signsX0069 := by
  decide +kernel

def assumptionsX0070 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0070 : List SFact := assumptionsX0070 ++ signsX0069

def deduceX0070 : List Deduction :=
  []

def signsX0070 : List SFact := (deduceX0070.reverse.map Deduction.fact) ++ initialX0070

theorem traceX0070_checked : replay initialX0070 deduceX0070 = some signsX0070 := by
  decide +kernel

def assumptionsX0071 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0071 : List SFact := assumptionsX0071 ++ signsX0069

def deduceX0071 : List Deduction :=
  []

def signsX0071 : List SFact := (deduceX0071.reverse.map Deduction.fact) ++ initialX0071

theorem traceX0071_checked : replay initialX0071 deduceX0071 = some signsX0071 := by
  decide +kernel

def assumptionsX0072 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0072 : List SFact := assumptionsX0072 ++ signsX0066

def deduceX0072 : List Deduction :=
  [.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,6) true)]

def signsX0072 : List SFact := (deduceX0072.reverse.map Deduction.fact) ++ initialX0072

theorem traceX0072_checked : replay initialX0072 deduceX0072 = some signsX0072 := by
  decide +kernel

def assumptionsX0073 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0073 : List SFact := assumptionsX0073 ++ signsX0066

def deduceX0073 : List Deduction :=
  [.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,6) true)]

def signsX0073 : List SFact := (deduceX0073.reverse.map Deduction.fact) ++ initialX0073

theorem traceX0073_checked : replay initialX0073 deduceX0073 = some signsX0073 := by
  decide +kernel

def assumptionsX0074 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0074 : List SFact := assumptionsX0074 ++ signsX0048

def deduceX0074 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0074 : List SFact := (deduceX0074.reverse.map Deduction.fact) ++ initialX0074

theorem traceX0074_checked : replay initialX0074 deduceX0074 = some signsX0074 := by
  decide +kernel

def assumptionsX0075 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0075 : List SFact := assumptionsX0075 ++ signsX0048

def deduceX0075 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true)]

def signsX0075 : List SFact := (deduceX0075.reverse.map Deduction.fact) ++ initialX0075

theorem traceX0075_checked : replay initialX0075 deduceX0075 = some signsX0075 := by
  decide +kernel

def assumptionsX0076 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0076 : List SFact := assumptionsX0076 ++ signsX0047

def deduceX0076 : List Deduction :=
  [.plucker ⟨6,3,4,8,9⟩ (Bracket.fact (6,4,8) true)]

def signsX0076 : List SFact := (deduceX0076.reverse.map Deduction.fact) ++ initialX0076

theorem traceX0076_checked : replay initialX0076 deduceX0076 = some signsX0076 := by
  decide +kernel

def assumptionsX0077 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0077 : List SFact := assumptionsX0077 ++ signsX0076

def deduceX0077 : List Deduction :=
  [.plucker ⟨7,3,5,8,9⟩ (Bracket.fact (7,5,8) false)]

def signsX0077 : List SFact := (deduceX0077.reverse.map Deduction.fact) ++ initialX0077

theorem traceX0077_checked : replay initialX0077 deduceX0077 = some signsX0077 := by
  decide +kernel

def assumptionsX0078 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0078 : List SFact := assumptionsX0078 ++ signsX0077

def deduceX0078 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,5,6,9⟩ (Bracket.fact (2,5,6) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,8) false)]

def signsX0078 : List SFact := (deduceX0078.reverse.map Deduction.fact) ++ initialX0078

theorem traceX0078_checked : replay initialX0078 deduceX0078 = some signsX0078 := by
  decide +kernel

def assumptionsX0079 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0079 : List SFact := assumptionsX0079 ++ signsX0078

def deduceX0079 : List Deduction :=
  [.plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) true)]

def signsX0079 : List SFact := (deduceX0079.reverse.map Deduction.fact) ++ initialX0079

theorem traceX0079_checked : replay initialX0079 deduceX0079 = some signsX0079 := by
  decide +kernel

def assumptionsX0080 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0080 : List SFact := assumptionsX0080 ++ signsX0079

def deduceX0080 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) true),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) true)]

def signsX0080 : List SFact := (deduceX0080.reverse.map Deduction.fact) ++ initialX0080

theorem traceX0080_checked : replay initialX0080 deduceX0080 = some signsX0080 := by
  decide +kernel

def assumptionsX0081 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0081 : List SFact := assumptionsX0081 ++ signsX0079

def deduceX0081 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0081 : List SFact := (deduceX0081.reverse.map Deduction.fact) ++ initialX0081

theorem traceX0081_checked : replay initialX0081 deduceX0081 = some signsX0081 := by
  decide +kernel

def assumptionsX0082 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0082 : List SFact := assumptionsX0082 ++ signsX0079

def deduceX0082 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true)]

def signsX0082 : List SFact := (deduceX0082.reverse.map Deduction.fact) ++ initialX0082

theorem traceX0082_checked : replay initialX0082 deduceX0082 = some signsX0082 := by
  decide +kernel

def assumptionsX0083 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0083 : List SFact := assumptionsX0083 ++ signsX0082

def deduceX0083 : List Deduction :=
  [.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0083 : List SFact := (deduceX0083.reverse.map Deduction.fact) ++ initialX0083

theorem traceX0083_checked : replay initialX0083 deduceX0083 = some signsX0083 := by
  decide +kernel

def assumptionsX0084 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0084 : List SFact := assumptionsX0084 ++ signsX0083

def deduceX0084 : List Deduction :=
  [.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,8) true),
   .plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,2,3,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0084 : List SFact := (deduceX0084.reverse.map Deduction.fact) ++ initialX0084

theorem traceX0084_checked : replay initialX0084 deduceX0084 = some signsX0084 := by
  decide +kernel

def assumptionsX0085 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0085 : List SFact := assumptionsX0085 ++ signsX0083

def deduceX0085 : List Deduction :=
  []

def signsX0085 : List SFact := (deduceX0085.reverse.map Deduction.fact) ++ initialX0085

theorem traceX0085_checked : replay initialX0085 deduceX0085 = some signsX0085 := by
  decide +kernel

def assumptionsX0086 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0086 : List SFact := assumptionsX0086 ++ signsX0085

def deduceX0086 : List Deduction :=
  [.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,8) true)]

def signsX0086 : List SFact := (deduceX0086.reverse.map Deduction.fact) ++ initialX0086

theorem traceX0086_checked : replay initialX0086 deduceX0086 = some signsX0086 := by
  decide +kernel

def assumptionsX0087 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0087 : List SFact := assumptionsX0087 ++ signsX0085

def deduceX0087 : List Deduction :=
  []

def signsX0087 : List SFact := (deduceX0087.reverse.map Deduction.fact) ++ initialX0087

theorem traceX0087_checked : replay initialX0087 deduceX0087 = some signsX0087 := by
  decide +kernel

def assumptionsX0088 : List SFact := [Bracket.fact (0,5,7) true]

def initialX0088 : List SFact := assumptionsX0088 ++ signsX0087

def deduceX0088 : List Deduction :=
  [.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false)]

def signsX0088 : List SFact := (deduceX0088.reverse.map Deduction.fact) ++ initialX0088

theorem traceX0088_checked : replay initialX0088 deduceX0088 = some signsX0088 := by
  decide +kernel

def assumptionsX0089 : List SFact := [Bracket.fact (0,5,7) false]

def initialX0089 : List SFact := assumptionsX0089 ++ signsX0087

def deduceX0089 : List Deduction :=
  []

def signsX0089 : List SFact := (deduceX0089.reverse.map Deduction.fact) ++ initialX0089

theorem traceX0089_checked : replay initialX0089 deduceX0089 = some signsX0089 := by
  decide +kernel

def assumptionsX0090 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0090 : List SFact := assumptionsX0090 ++ signsX0082

def deduceX0090 : List Deduction :=
  [.plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0090 : List SFact := (deduceX0090.reverse.map Deduction.fact) ++ initialX0090

theorem traceX0090_checked : replay initialX0090 deduceX0090 = some signsX0090 := by
  decide +kernel

def assumptionsX0091 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0091 : List SFact := assumptionsX0091 ++ signsX0090

def deduceX0091 : List Deduction :=
  [.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)]

def signsX0091 : List SFact := (deduceX0091.reverse.map Deduction.fact) ++ initialX0091

theorem traceX0091_checked : replay initialX0091 deduceX0091 = some signsX0091 := by
  decide +kernel

def assumptionsX0092 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0092 : List SFact := assumptionsX0092 ++ signsX0090

def deduceX0092 : List Deduction :=
  []

def signsX0092 : List SFact := (deduceX0092.reverse.map Deduction.fact) ++ initialX0092

theorem traceX0092_checked : replay initialX0092 deduceX0092 = some signsX0092 := by
  decide +kernel

def assumptionsX0093 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0093 : List SFact := assumptionsX0093 ++ signsX0092

def deduceX0093 : List Deduction :=
  []

def signsX0093 : List SFact := (deduceX0093.reverse.map Deduction.fact) ++ initialX0093

theorem traceX0093_checked : replay initialX0093 deduceX0093 = some signsX0093 := by
  decide +kernel

def assumptionsX0094 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0094 : List SFact := assumptionsX0094 ++ signsX0092

def deduceX0094 : List Deduction :=
  []

def signsX0094 : List SFact := (deduceX0094.reverse.map Deduction.fact) ++ initialX0094

theorem traceX0094_checked : replay initialX0094 deduceX0094 = some signsX0094 := by
  decide +kernel

def assumptionsX0095 : List SFact := [Bracket.fact (0,5,7) true]

def initialX0095 : List SFact := assumptionsX0095 ++ signsX0094

def deduceX0095 : List Deduction :=
  [.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false)]

def signsX0095 : List SFact := (deduceX0095.reverse.map Deduction.fact) ++ initialX0095

theorem traceX0095_checked : replay initialX0095 deduceX0095 = some signsX0095 := by
  decide +kernel

def assumptionsX0096 : List SFact := [Bracket.fact (4,1,8) true]

def initialX0096 : List SFact := assumptionsX0096 ++ signsX0095

def deduceX0096 : List Deduction :=
  []

def signsX0096 : List SFact := (deduceX0096.reverse.map Deduction.fact) ++ initialX0096

theorem traceX0096_checked : replay initialX0096 deduceX0096 = some signsX0096 := by
  decide +kernel

def assumptionsX0097 : List SFact := [Bracket.fact (0,8,9) true]

def initialX0097 : List SFact := assumptionsX0097 ++ signsX0096

def deduceX0097 : List Deduction :=
  []

def signsX0097 : List SFact := (deduceX0097.reverse.map Deduction.fact) ++ initialX0097

theorem traceX0097_checked : replay initialX0097 deduceX0097 = some signsX0097 := by
  decide +kernel

def assumptionsX0098 : List SFact := [Bracket.fact (0,8,9) false]

def initialX0098 : List SFact := assumptionsX0098 ++ signsX0096

def deduceX0098 : List Deduction :=
  [.plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) true)]

def signsX0098 : List SFact := (deduceX0098.reverse.map Deduction.fact) ++ initialX0098

theorem traceX0098_checked : replay initialX0098 deduceX0098 = some signsX0098 := by
  decide +kernel

def assumptionsX0099 : List SFact := [Bracket.fact (4,1,8) false]

def initialX0099 : List SFact := assumptionsX0099 ++ signsX0095

def deduceX0099 : List Deduction :=
  []

def signsX0099 : List SFact := (deduceX0099.reverse.map Deduction.fact) ++ initialX0099

theorem traceX0099_checked : replay initialX0099 deduceX0099 = some signsX0099 := by
  decide +kernel

def assumptionsX0100 : List SFact := [Bracket.fact (0,8,9) true]

def initialX0100 : List SFact := assumptionsX0100 ++ signsX0099

def deduceX0100 : List Deduction :=
  []

def signsX0100 : List SFact := (deduceX0100.reverse.map Deduction.fact) ++ initialX0100

theorem traceX0100_checked : replay initialX0100 deduceX0100 = some signsX0100 := by
  decide +kernel

def assumptionsX0101 : List SFact := [Bracket.fact (0,8,9) false]

def initialX0101 : List SFact := assumptionsX0101 ++ signsX0099

def deduceX0101 : List Deduction :=
  [.plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,2,9) true)]

def signsX0101 : List SFact := (deduceX0101.reverse.map Deduction.fact) ++ initialX0101

theorem traceX0101_checked : replay initialX0101 deduceX0101 = some signsX0101 := by
  decide +kernel

def assumptionsX0102 : List SFact := [Bracket.fact (0,5,7) false]

def initialX0102 : List SFact := assumptionsX0102 ++ signsX0094

def deduceX0102 : List Deduction :=
  []

def signsX0102 : List SFact := (deduceX0102.reverse.map Deduction.fact) ++ initialX0102

theorem traceX0102_checked : replay initialX0102 deduceX0102 = some signsX0102 := by
  decide +kernel

def assumptionsX0103 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0103 : List SFact := assumptionsX0103 ++ signsX0078

def deduceX0103 : List Deduction :=
  [.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0103 : List SFact := (deduceX0103.reverse.map Deduction.fact) ++ initialX0103

theorem traceX0103_checked : replay initialX0103 deduceX0103 = some signsX0103 := by
  decide +kernel

def assumptionsX0104 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0104 : List SFact := assumptionsX0104 ++ signsX0103

def deduceX0104 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,3,7,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) true),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) true)]

def signsX0104 : List SFact := (deduceX0104.reverse.map Deduction.fact) ++ initialX0104

theorem traceX0104_checked : replay initialX0104 deduceX0104 = some signsX0104 := by
  decide +kernel

def assumptionsX0105 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0105 : List SFact := assumptionsX0105 ++ signsX0103

def deduceX0105 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0105 : List SFact := (deduceX0105.reverse.map Deduction.fact) ++ initialX0105

theorem traceX0105_checked : replay initialX0105 deduceX0105 = some signsX0105 := by
  decide +kernel

def assumptionsX0106 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0106 : List SFact := assumptionsX0106 ++ signsX0103

def deduceX0106 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true)]

def signsX0106 : List SFact := (deduceX0106.reverse.map Deduction.fact) ++ initialX0106

theorem traceX0106_checked : replay initialX0106 deduceX0106 = some signsX0106 := by
  decide +kernel

def assumptionsX0107 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0107 : List SFact := assumptionsX0107 ++ signsX0106

def deduceX0107 : List Deduction :=
  [.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0107 : List SFact := (deduceX0107.reverse.map Deduction.fact) ++ initialX0107

theorem traceX0107_checked : replay initialX0107 deduceX0107 = some signsX0107 := by
  decide +kernel

def assumptionsX0108 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0108 : List SFact := assumptionsX0108 ++ signsX0107

def deduceX0108 : List Deduction :=
  [.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,8) true),
   .plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,2,3,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0108 : List SFact := (deduceX0108.reverse.map Deduction.fact) ++ initialX0108

theorem traceX0108_checked : replay initialX0108 deduceX0108 = some signsX0108 := by
  decide +kernel

def assumptionsX0109 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0109 : List SFact := assumptionsX0109 ++ signsX0107

def deduceX0109 : List Deduction :=
  []

def signsX0109 : List SFact := (deduceX0109.reverse.map Deduction.fact) ++ initialX0109

theorem traceX0109_checked : replay initialX0109 deduceX0109 = some signsX0109 := by
  decide +kernel

def assumptionsX0110 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0110 : List SFact := assumptionsX0110 ++ signsX0109

def deduceX0110 : List Deduction :=
  [.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,8) true)]

def signsX0110 : List SFact := (deduceX0110.reverse.map Deduction.fact) ++ initialX0110

theorem traceX0110_checked : replay initialX0110 deduceX0110 = some signsX0110 := by
  decide +kernel

def assumptionsX0111 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0111 : List SFact := assumptionsX0111 ++ signsX0109

def deduceX0111 : List Deduction :=
  []

def signsX0111 : List SFact := (deduceX0111.reverse.map Deduction.fact) ++ initialX0111

theorem traceX0111_checked : replay initialX0111 deduceX0111 = some signsX0111 := by
  decide +kernel

def assumptionsX0112 : List SFact := [Bracket.fact (0,5,7) true]

def initialX0112 : List SFact := assumptionsX0112 ++ signsX0111

def deduceX0112 : List Deduction :=
  [.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false)]

def signsX0112 : List SFact := (deduceX0112.reverse.map Deduction.fact) ++ initialX0112

theorem traceX0112_checked : replay initialX0112 deduceX0112 = some signsX0112 := by
  decide +kernel

def assumptionsX0113 : List SFact := [Bracket.fact (0,5,7) false]

def initialX0113 : List SFact := assumptionsX0113 ++ signsX0111

def deduceX0113 : List Deduction :=
  [.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,8) false)]

def signsX0113 : List SFact := (deduceX0113.reverse.map Deduction.fact) ++ initialX0113

theorem traceX0113_checked : replay initialX0113 deduceX0113 = some signsX0113 := by
  decide +kernel

def assumptionsX0114 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0114 : List SFact := assumptionsX0114 ++ signsX0106

def deduceX0114 : List Deduction :=
  [.plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0114 : List SFact := (deduceX0114.reverse.map Deduction.fact) ++ initialX0114

theorem traceX0114_checked : replay initialX0114 deduceX0114 = some signsX0114 := by
  decide +kernel

def assumptionsX0115 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0115 : List SFact := assumptionsX0115 ++ signsX0114

def deduceX0115 : List Deduction :=
  [.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)]

def signsX0115 : List SFact := (deduceX0115.reverse.map Deduction.fact) ++ initialX0115

theorem traceX0115_checked : replay initialX0115 deduceX0115 = some signsX0115 := by
  decide +kernel

def assumptionsX0116 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0116 : List SFact := assumptionsX0116 ++ signsX0114

def deduceX0116 : List Deduction :=
  []

def signsX0116 : List SFact := (deduceX0116.reverse.map Deduction.fact) ++ initialX0116

theorem traceX0116_checked : replay initialX0116 deduceX0116 = some signsX0116 := by
  decide +kernel

def assumptionsX0117 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0117 : List SFact := assumptionsX0117 ++ signsX0116

def deduceX0117 : List Deduction :=
  []

def signsX0117 : List SFact := (deduceX0117.reverse.map Deduction.fact) ++ initialX0117

theorem traceX0117_checked : replay initialX0117 deduceX0117 = some signsX0117 := by
  decide +kernel

def assumptionsX0118 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0118 : List SFact := assumptionsX0118 ++ signsX0116

def deduceX0118 : List Deduction :=
  []

def signsX0118 : List SFact := (deduceX0118.reverse.map Deduction.fact) ++ initialX0118

theorem traceX0118_checked : replay initialX0118 deduceX0118 = some signsX0118 := by
  decide +kernel

def assumptionsX0119 : List SFact := [Bracket.fact (0,5,7) true]

def initialX0119 : List SFact := assumptionsX0119 ++ signsX0118

def deduceX0119 : List Deduction :=
  [.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false)]

def signsX0119 : List SFact := (deduceX0119.reverse.map Deduction.fact) ++ initialX0119

theorem traceX0119_checked : replay initialX0119 deduceX0119 = some signsX0119 := by
  decide +kernel

def assumptionsX0120 : List SFact := [Bracket.fact (0,5,7) false]

def initialX0120 : List SFact := assumptionsX0120 ++ signsX0118

def deduceX0120 : List Deduction :=
  [.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,8) false)]

def signsX0120 : List SFact := (deduceX0120.reverse.map Deduction.fact) ++ initialX0120

theorem traceX0120_checked : replay initialX0120 deduceX0120 = some signsX0120 := by
  decide +kernel

def assumptionsX0121 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0121 : List SFact := assumptionsX0121 ++ signsX0077

def deduceX0121 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0121 : List SFact := (deduceX0121.reverse.map Deduction.fact) ++ initialX0121

theorem traceX0121_checked : replay initialX0121 deduceX0121 = some signsX0121 := by
  decide +kernel

def assumptionsX0122 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0122 : List SFact := assumptionsX0122 ++ signsX0077

def deduceX0122 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0122 : List SFact := (deduceX0122.reverse.map Deduction.fact) ++ initialX0122

theorem traceX0122_checked : replay initialX0122 deduceX0122 = some signsX0122 := by
  decide +kernel

def assumptionsX0123 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0123 : List SFact := assumptionsX0123 ++ signsX0076

def deduceX0123 : List Deduction :=
  [.plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,4,8) true)]

def signsX0123 : List SFact := (deduceX0123.reverse.map Deduction.fact) ++ initialX0123

theorem traceX0123_checked : replay initialX0123 deduceX0123 = some signsX0123 := by
  decide +kernel

def assumptionsX0124 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0124 : List SFact := assumptionsX0124 ++ signsX0123

def deduceX0124 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,5,6,9⟩ (Bracket.fact (2,5,6) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,8) false)]

def signsX0124 : List SFact := (deduceX0124.reverse.map Deduction.fact) ++ initialX0124

theorem traceX0124_checked : replay initialX0124 deduceX0124 = some signsX0124 := by
  decide +kernel

def assumptionsX0125 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0125 : List SFact := assumptionsX0125 ++ signsX0124

def deduceX0125 : List Deduction :=
  [.plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)]

def signsX0125 : List SFact := (deduceX0125.reverse.map Deduction.fact) ++ initialX0125

theorem traceX0125_checked : replay initialX0125 deduceX0125 = some signsX0125 := by
  decide +kernel

def assumptionsX0126 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0126 : List SFact := assumptionsX0126 ++ signsX0125

def deduceX0126 : List Deduction :=
  [.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)]

def signsX0126 : List SFact := (deduceX0126.reverse.map Deduction.fact) ++ initialX0126

theorem traceX0126_checked : replay initialX0126 deduceX0126 = some signsX0126 := by
  decide +kernel

def assumptionsX0127 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0127 : List SFact := assumptionsX0127 ++ signsX0125

def deduceX0127 : List Deduction :=
  [.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true)]

def signsX0127 : List SFact := (deduceX0127.reverse.map Deduction.fact) ++ initialX0127

theorem traceX0127_checked : replay initialX0127 deduceX0127 = some signsX0127 := by
  decide +kernel

def assumptionsX0128 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0128 : List SFact := assumptionsX0128 ++ signsX0125

def deduceX0128 : List Deduction :=
  [.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true)]

def signsX0128 : List SFact := (deduceX0128.reverse.map Deduction.fact) ++ initialX0128

theorem traceX0128_checked : replay initialX0128 deduceX0128 = some signsX0128 := by
  decide +kernel

def assumptionsX0129 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0129 : List SFact := assumptionsX0129 ++ signsX0128

def deduceX0129 : List Deduction :=
  [.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)]

def signsX0129 : List SFact := (deduceX0129.reverse.map Deduction.fact) ++ initialX0129

theorem traceX0129_checked : replay initialX0129 deduceX0129 = some signsX0129 := by
  decide +kernel

def assumptionsX0130 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0130 : List SFact := assumptionsX0130 ++ signsX0128

def deduceX0130 : List Deduction :=
  []

def signsX0130 : List SFact := (deduceX0130.reverse.map Deduction.fact) ++ initialX0130

theorem traceX0130_checked : replay initialX0130 deduceX0130 = some signsX0130 := by
  decide +kernel

def assumptionsX0131 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0131 : List SFact := assumptionsX0131 ++ signsX0130

def deduceX0131 : List Deduction :=
  []

def signsX0131 : List SFact := (deduceX0131.reverse.map Deduction.fact) ++ initialX0131

theorem traceX0131_checked : replay initialX0131 deduceX0131 = some signsX0131 := by
  decide +kernel

def assumptionsX0132 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0132 : List SFact := assumptionsX0132 ++ signsX0130

def deduceX0132 : List Deduction :=
  []

def signsX0132 : List SFact := (deduceX0132.reverse.map Deduction.fact) ++ initialX0132

theorem traceX0132_checked : replay initialX0132 deduceX0132 = some signsX0132 := by
  decide +kernel

def assumptionsX0133 : List SFact := [Bracket.fact (0,5,7) true]

def initialX0133 : List SFact := assumptionsX0133 ++ signsX0132

def deduceX0133 : List Deduction :=
  [.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false)]

def signsX0133 : List SFact := (deduceX0133.reverse.map Deduction.fact) ++ initialX0133

theorem traceX0133_checked : replay initialX0133 deduceX0133 = some signsX0133 := by
  decide +kernel

def assumptionsX0134 : List SFact := [Bracket.fact (0,5,7) false]

def initialX0134 : List SFact := assumptionsX0134 ++ signsX0132

def deduceX0134 : List Deduction :=
  []

def signsX0134 : List SFact := (deduceX0134.reverse.map Deduction.fact) ++ initialX0134

theorem traceX0134_checked : replay initialX0134 deduceX0134 = some signsX0134 := by
  decide +kernel

def assumptionsX0135 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0135 : List SFact := assumptionsX0135 ++ signsX0124

def deduceX0135 : List Deduction :=
  [.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0135 : List SFact := (deduceX0135.reverse.map Deduction.fact) ++ initialX0135

theorem traceX0135_checked : replay initialX0135 deduceX0135 = some signsX0135 := by
  decide +kernel

def assumptionsX0136 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0136 : List SFact := assumptionsX0136 ++ signsX0135

def deduceX0136 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) false)]

def signsX0136 : List SFact := (deduceX0136.reverse.map Deduction.fact) ++ initialX0136

theorem traceX0136_checked : replay initialX0136 deduceX0136 = some signsX0136 := by
  decide +kernel

def assumptionsX0137 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0137 : List SFact := assumptionsX0137 ++ signsX0135

def deduceX0137 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0137 : List SFact := (deduceX0137.reverse.map Deduction.fact) ++ initialX0137

theorem traceX0137_checked : replay initialX0137 deduceX0137 = some signsX0137 := by
  decide +kernel

def assumptionsX0138 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0138 : List SFact := assumptionsX0138 ++ signsX0135

def deduceX0138 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0138 : List SFact := (deduceX0138.reverse.map Deduction.fact) ++ initialX0138

theorem traceX0138_checked : replay initialX0138 deduceX0138 = some signsX0138 := by
  decide +kernel

def assumptionsX0139 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0139 : List SFact := assumptionsX0139 ++ signsX0138

def deduceX0139 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0139 : List SFact := (deduceX0139.reverse.map Deduction.fact) ++ initialX0139

theorem traceX0139_checked : replay initialX0139 deduceX0139 = some signsX0139 := by
  decide +kernel

def assumptionsX0140 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0140 : List SFact := assumptionsX0140 ++ signsX0138

def deduceX0140 : List Deduction :=
  []

def signsX0140 : List SFact := (deduceX0140.reverse.map Deduction.fact) ++ initialX0140

theorem traceX0140_checked : replay initialX0140 deduceX0140 = some signsX0140 := by
  decide +kernel

def assumptionsX0141 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0141 : List SFact := assumptionsX0141 ++ signsX0138

def deduceX0141 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)]

def signsX0141 : List SFact := (deduceX0141.reverse.map Deduction.fact) ++ initialX0141

theorem traceX0141_checked : replay initialX0141 deduceX0141 = some signsX0141 := by
  decide +kernel

def assumptionsX0142 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0142 : List SFact := assumptionsX0142 ++ signsX0138

def deduceX0142 : List Deduction :=
  [.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0142 : List SFact := (deduceX0142.reverse.map Deduction.fact) ++ initialX0142

theorem traceX0142_checked : replay initialX0142 deduceX0142 = some signsX0142 := by
  decide +kernel

def assumptionsX0143 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0143 : List SFact := assumptionsX0143 ++ signsX0138

def deduceX0143 : List Deduction :=
  []

def signsX0143 : List SFact := (deduceX0143.reverse.map Deduction.fact) ++ initialX0143

theorem traceX0143_checked : replay initialX0143 deduceX0143 = some signsX0143 := by
  decide +kernel

def assumptionsX0144 : List SFact := [Bracket.fact (0,4,6) true]

def initialX0144 : List SFact := assumptionsX0144 ++ signsX0143

def deduceX0144 : List Deduction :=
  [.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)]

def signsX0144 : List SFact := (deduceX0144.reverse.map Deduction.fact) ++ initialX0144

theorem traceX0144_checked : replay initialX0144 deduceX0144 = some signsX0144 := by
  decide +kernel

def assumptionsX0145 : List SFact := [Bracket.fact (0,4,6) false]

def initialX0145 : List SFact := assumptionsX0145 ++ signsX0143

def deduceX0145 : List Deduction :=
  []

def signsX0145 : List SFact := (deduceX0145.reverse.map Deduction.fact) ++ initialX0145

theorem traceX0145_checked : replay initialX0145 deduceX0145 = some signsX0145 := by
  decide +kernel

def assumptionsX0146 : List SFact := [Bracket.fact (2,4,6) true]

def initialX0146 : List SFact := assumptionsX0146 ++ signsX0145

def deduceX0146 : List Deduction :=
  []

def signsX0146 : List SFact := (deduceX0146.reverse.map Deduction.fact) ++ initialX0146

theorem traceX0146_checked : replay initialX0146 deduceX0146 = some signsX0146 := by
  decide +kernel

def assumptionsX0147 : List SFact := [Bracket.fact (2,4,6) false]

def initialX0147 : List SFact := assumptionsX0147 ++ signsX0145

def deduceX0147 : List Deduction :=
  []

def signsX0147 : List SFact := (deduceX0147.reverse.map Deduction.fact) ++ initialX0147

theorem traceX0147_checked : replay initialX0147 deduceX0147 = some signsX0147 := by
  decide +kernel

def assumptionsX0148 : List SFact := [Bracket.fact (0,5,7) true]

def initialX0148 : List SFact := assumptionsX0148 ++ signsX0147

def deduceX0148 : List Deduction :=
  [.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false)]

def signsX0148 : List SFact := (deduceX0148.reverse.map Deduction.fact) ++ initialX0148

theorem traceX0148_checked : replay initialX0148 deduceX0148 = some signsX0148 := by
  decide +kernel

def assumptionsX0149 : List SFact := [Bracket.fact (0,5,7) false]

def initialX0149 : List SFact := assumptionsX0149 ++ signsX0147

def deduceX0149 : List Deduction :=
  [.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,8) false)]

def signsX0149 : List SFact := (deduceX0149.reverse.map Deduction.fact) ++ initialX0149

theorem traceX0149_checked : replay initialX0149 deduceX0149 = some signsX0149 := by
  decide +kernel

def assumptionsX0150 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0150 : List SFact := assumptionsX0150 ++ signsX0138

def deduceX0150 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0150 : List SFact := (deduceX0150.reverse.map Deduction.fact) ++ initialX0150

theorem traceX0150_checked : replay initialX0150 deduceX0150 = some signsX0150 := by
  decide +kernel

def assumptionsX0151 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0151 : List SFact := assumptionsX0151 ++ signsX0123

def deduceX0151 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0151 : List SFact := (deduceX0151.reverse.map Deduction.fact) ++ initialX0151

theorem traceX0151_checked : replay initialX0151 deduceX0151 = some signsX0151 := by
  decide +kernel

def assumptionsX0152 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0152 : List SFact := assumptionsX0152 ++ signsX0123

def deduceX0152 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0152 : List SFact := (deduceX0152.reverse.map Deduction.fact) ++ initialX0152

theorem traceX0152_checked : replay initialX0152 deduceX0152 = some signsX0152 := by
  decide +kernel

def assumptionsX0153 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0153 : List SFact := assumptionsX0153 ++ signsX0039

theorem conflictX0153 : Bracket.read (4,8,9) (signsX0039) = some false := by
  decide +kernel

def assumptionsX0154 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0154 : List SFact := assumptionsX0154 ++ signsX0039

theorem conflictX0154 : Bracket.read (5,8,9) (signsX0039) = some true := by
  decide +kernel

def assumptionsX0155 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0155 : List SFact := assumptionsX0155 ++ signsX0039

def deduceX0155 : List Deduction :=
  [.plucker ⟨3,0,5,8,9⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨5,0,3,4,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,3,4,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,3,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) false)]

def signsX0155 : List SFact := (deduceX0155.reverse.map Deduction.fact) ++ initialX0155

theorem traceX0155_checked : replay initialX0155 deduceX0155 = some signsX0155 := by
  decide +kernel

def assumptionsX0156 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0156 : List SFact := assumptionsX0156 ++ signsX0039

theorem conflictX0156 : Bracket.read (4,8,9) (signsX0039) = some false := by
  decide +kernel

def assumptionsX0000 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0000 : List SFact := assumptionsX0000 ++ startingSigns false

def deduceX0000 : List Deduction :=
  [.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,7,9) false)]

def signsX0000 : List SFact := (deduceX0000.reverse.map Deduction.fact) ++ initialX0000

theorem traceX0000_checked : replay initialX0000 deduceX0000 = some signsX0000 := by
  decide +kernel

def assumptionsX0001 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0001 : List SFact := assumptionsX0001 ++ signsX0000

def deduceX0001 : List Deduction :=
  [.plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,4,8) true),
   .plucker ⟨8,0,3,4,1⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,4,1⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,6) false),
   .plucker ⟨8,3,4,1,7⟩ (Bracket.fact (8,4,7) false),
   .plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true),
   .via ⟨3,4,7,6,8,7⟩]

def signsX0001 : List SFact := (deduceX0001.reverse.map Deduction.fact) ++ initialX0001

theorem traceX0001_checked : replay initialX0001 deduceX0001 = some signsX0001 := by
  decide +kernel

def assumptionsX0002 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0002 : List SFact := assumptionsX0002 ++ signsX0000

theorem conflictX0002 : Bracket.read (4,8,9) (signsX0000) = some false := by
  decide +kernel

def assumptionsX0003 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0003 : List SFact := assumptionsX0003 ++ signsX0000

theorem conflictX0003 : Bracket.read (4,8,9) (signsX0000) = some false := by
  decide +kernel

def assumptionsX0004 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0004 : List SFact := assumptionsX0004 ++ signsX0000

theorem conflictX0004 : Bracket.read (5,8,9) (signsX0000) = some true := by
  decide +kernel

def assumptionsX0005 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0005 : List SFact := assumptionsX0005 ++ signsX0000

theorem conflictX0005 : Bracket.read (4,8,9) (signsX0000) = some false := by
  decide +kernel

def assumptionsX0006 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0006 : List SFact := assumptionsX0006 ++ signsX0000

theorem conflictX0006 : Bracket.read (4,8,9) (signsX0000) = some false := by
  decide +kernel

def assumptionsX0007 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0007 : List SFact := assumptionsX0007 ++ signsX0000

theorem conflictX0007 : Bracket.read (5,8,9) (signsX0000) = some true := by
  decide +kernel

def assumptionsX0008 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0008 : List SFact := assumptionsX0008 ++ signsX0000

def deduceX0008 : List Deduction :=
  []

def signsX0008 : List SFact := (deduceX0008.reverse.map Deduction.fact) ++ initialX0008

theorem traceX0008_checked : replay initialX0008 deduceX0008 = some signsX0008 := by
  decide +kernel

def assumptionsX0009 : List SFact := [Bracket.fact (6,7,8) true]

def initialX0009 : List SFact := assumptionsX0009 ++ signsX0008

def deduceX0009 : List Deduction :=
  [.plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,3,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,3,5,7,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)]

def signsX0009 : List SFact := (deduceX0009.reverse.map Deduction.fact) ++ initialX0009

theorem traceX0009_checked : replay initialX0009 deduceX0009 = some signsX0009 := by
  decide +kernel

def assumptionsX0010 : List SFact := [Bracket.fact (6,7,8) false]

def initialX0010 : List SFact := assumptionsX0010 ++ signsX0008

def deduceX0010 : List Deduction :=
  []

def signsX0010 : List SFact := (deduceX0010.reverse.map Deduction.fact) ++ initialX0010

theorem traceX0010_checked : replay initialX0010 deduceX0010 = some signsX0010 := by
  decide +kernel

def assumptionsX0011 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0011 : List SFact := assumptionsX0011 ++ signsX0010

def deduceX0011 : List Deduction :=
  [.plucker ⟨6,3,5,8,9⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) false),
   .plucker ⟨8,5,1,6,7⟩ (Bracket.fact (8,5,7) true)]

def signsX0011 : List SFact := (deduceX0011.reverse.map Deduction.fact) ++ initialX0011

theorem traceX0011_checked : replay initialX0011 deduceX0011 = some signsX0011 := by
  decide +kernel

def assumptionsX0012 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0012 : List SFact := assumptionsX0012 ++ signsX0011

def deduceX0012 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,5,6,9⟩ (Bracket.fact (2,5,6) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) true)]

def signsX0012 : List SFact := (deduceX0012.reverse.map Deduction.fact) ++ initialX0012

theorem traceX0012_checked : replay initialX0012 deduceX0012 = some signsX0012 := by
  decide +kernel

def assumptionsX0013 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0013 : List SFact := assumptionsX0013 ++ signsX0011

def deduceX0013 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0013 : List SFact := (deduceX0013.reverse.map Deduction.fact) ++ initialX0013

theorem traceX0013_checked : replay initialX0013 deduceX0013 = some signsX0013 := by
  decide +kernel

def assumptionsX0014 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0014 : List SFact := assumptionsX0014 ++ signsX0011

def deduceX0014 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true)]

def signsX0014 : List SFact := (deduceX0014.reverse.map Deduction.fact) ++ initialX0014

theorem traceX0014_checked : replay initialX0014 deduceX0014 = some signsX0014 := by
  decide +kernel

def assumptionsX0015 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0015 : List SFact := assumptionsX0015 ++ signsX0010

def deduceX0015 : List Deduction :=
  [.plucker ⟨6,3,4,8,9⟩ (Bracket.fact (6,4,8) true)]

def signsX0015 : List SFact := (deduceX0015.reverse.map Deduction.fact) ++ initialX0015

theorem traceX0015_checked : replay initialX0015 deduceX0015 = some signsX0015 := by
  decide +kernel

def assumptionsX0016 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0016 : List SFact := assumptionsX0016 ++ signsX0015

def deduceX0016 : List Deduction :=
  [.plucker ⟨7,3,5,8,9⟩ (Bracket.fact (7,5,8) false)]

def signsX0016 : List SFact := (deduceX0016.reverse.map Deduction.fact) ++ initialX0016

theorem traceX0016_checked : replay initialX0016 deduceX0016 = some signsX0016 := by
  decide +kernel

def assumptionsX0017 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0017 : List SFact := assumptionsX0017 ++ signsX0015

def deduceX0017 : List Deduction :=
  [.plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,4,8) true)]

def signsX0017 : List SFact := (deduceX0017.reverse.map Deduction.fact) ++ initialX0017

theorem traceX0017_checked : replay initialX0017 deduceX0017 = some signsX0017 := by
  decide +kernel

def assumptionsX0018 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0018 : List SFact := assumptionsX0018 ++ signsX0017

def deduceX0018 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,5,6,9⟩ (Bracket.fact (2,5,6) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,8) false)]

def signsX0018 : List SFact := (deduceX0018.reverse.map Deduction.fact) ++ initialX0018

theorem traceX0018_checked : replay initialX0018 deduceX0018 = some signsX0018 := by
  decide +kernel

def assumptionsX0019 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0019 : List SFact := assumptionsX0019 ++ signsX0018

def deduceX0019 : List Deduction :=
  [.plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)]

def signsX0019 : List SFact := (deduceX0019.reverse.map Deduction.fact) ++ initialX0019

theorem traceX0019_checked : replay initialX0019 deduceX0019 = some signsX0019 := by
  decide +kernel

def assumptionsX0020 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0020 : List SFact := assumptionsX0020 ++ signsX0019

def deduceX0020 : List Deduction :=
  [.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)]

def signsX0020 : List SFact := (deduceX0020.reverse.map Deduction.fact) ++ initialX0020

theorem traceX0020_checked : replay initialX0020 deduceX0020 = some signsX0020 := by
  decide +kernel

def assumptionsX0021 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0021 : List SFact := assumptionsX0021 ++ signsX0019

def deduceX0021 : List Deduction :=
  [.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true)]

def signsX0021 : List SFact := (deduceX0021.reverse.map Deduction.fact) ++ initialX0021

theorem traceX0021_checked : replay initialX0021 deduceX0021 = some signsX0021 := by
  decide +kernel

def assumptionsX0022 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0022 : List SFact := assumptionsX0022 ++ signsX0019

def deduceX0022 : List Deduction :=
  [.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true)]

def signsX0022 : List SFact := (deduceX0022.reverse.map Deduction.fact) ++ initialX0022

theorem traceX0022_checked : replay initialX0022 deduceX0022 = some signsX0022 := by
  decide +kernel

def assumptionsX0023 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0023 : List SFact := assumptionsX0023 ++ signsX0018

def deduceX0023 : List Deduction :=
  [.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0023 : List SFact := (deduceX0023.reverse.map Deduction.fact) ++ initialX0023

theorem traceX0023_checked : replay initialX0023 deduceX0023 = some signsX0023 := by
  decide +kernel

def assumptionsX0024 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0024 : List SFact := assumptionsX0024 ++ signsX0023

def deduceX0024 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) false)]

def signsX0024 : List SFact := (deduceX0024.reverse.map Deduction.fact) ++ initialX0024

theorem traceX0024_checked : replay initialX0024 deduceX0024 = some signsX0024 := by
  decide +kernel

def assumptionsX0025 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0025 : List SFact := assumptionsX0025 ++ signsX0023

def deduceX0025 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0025 : List SFact := (deduceX0025.reverse.map Deduction.fact) ++ initialX0025

theorem traceX0025_checked : replay initialX0025 deduceX0025 = some signsX0025 := by
  decide +kernel

def assumptionsX0026 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0026 : List SFact := assumptionsX0026 ++ signsX0023

def deduceX0026 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0026 : List SFact := (deduceX0026.reverse.map Deduction.fact) ++ initialX0026

theorem traceX0026_checked : replay initialX0026 deduceX0026 = some signsX0026 := by
  decide +kernel

def assumptionsX0027 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0027 : List SFact := assumptionsX0027 ++ signsX0026

def deduceX0027 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0027 : List SFact := (deduceX0027.reverse.map Deduction.fact) ++ initialX0027

theorem traceX0027_checked : replay initialX0027 deduceX0027 = some signsX0027 := by
  decide +kernel

def assumptionsX0028 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0028 : List SFact := assumptionsX0028 ++ signsX0026

def deduceX0028 : List Deduction :=
  []

def signsX0028 : List SFact := (deduceX0028.reverse.map Deduction.fact) ++ initialX0028

theorem traceX0028_checked : replay initialX0028 deduceX0028 = some signsX0028 := by
  decide +kernel

def assumptionsX0029 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0029 : List SFact := assumptionsX0029 ++ signsX0026

def deduceX0029 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)]

def signsX0029 : List SFact := (deduceX0029.reverse.map Deduction.fact) ++ initialX0029

theorem traceX0029_checked : replay initialX0029 deduceX0029 = some signsX0029 := by
  decide +kernel

def assumptionsX0030 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0030 : List SFact := assumptionsX0030 ++ signsX0026

def deduceX0030 : List Deduction :=
  [.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0030 : List SFact := (deduceX0030.reverse.map Deduction.fact) ++ initialX0030

theorem traceX0030_checked : replay initialX0030 deduceX0030 = some signsX0030 := by
  decide +kernel

def assumptionsX0031 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0031 : List SFact := assumptionsX0031 ++ signsX0026

def deduceX0031 : List Deduction :=
  []

def signsX0031 : List SFact := (deduceX0031.reverse.map Deduction.fact) ++ initialX0031

theorem traceX0031_checked : replay initialX0031 deduceX0031 = some signsX0031 := by
  decide +kernel

def assumptionsX0032 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0032 : List SFact := assumptionsX0032 ++ signsX0026

def deduceX0032 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0032 : List SFact := (deduceX0032.reverse.map Deduction.fact) ++ initialX0032

theorem traceX0032_checked : replay initialX0032 deduceX0032 = some signsX0032 := by
  decide +kernel

def assumptionsX0033 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0033 : List SFact := assumptionsX0033 ++ signsX0017

def deduceX0033 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0033 : List SFact := (deduceX0033.reverse.map Deduction.fact) ++ initialX0033

theorem traceX0033_checked : replay initialX0033 deduceX0033 = some signsX0033 := by
  decide +kernel

def assumptionsX0034 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0034 : List SFact := assumptionsX0034 ++ signsX0017

def deduceX0034 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,6,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0034 : List SFact := (deduceX0034.reverse.map Deduction.fact) ++ initialX0034

theorem traceX0034_checked : replay initialX0034 deduceX0034 = some signsX0034 := by
  decide +kernel

def assumptionsX0035 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0035 : List SFact := assumptionsX0035 ++ signsX0000

theorem conflictX0035 : Bracket.read (4,8,9) (signsX0000) = some false := by
  decide +kernel

def assumptionsX0036 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0036 : List SFact := assumptionsX0036 ++ signsX0000

theorem conflictX0036 : Bracket.read (5,8,9) (signsX0000) = some true := by
  decide +kernel

def assumptionsX0037 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0037 : List SFact := assumptionsX0037 ++ signsX0000

def deduceX0037 : List Deduction :=
  [.plucker ⟨3,0,5,8,9⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨5,0,3,4,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,3,4,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,3,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) false)]

def signsX0037 : List SFact := (deduceX0037.reverse.map Deduction.fact) ++ initialX0037

theorem traceX0037_checked : replay initialX0037 deduceX0037 = some signsX0037 := by
  decide +kernel

def assumptionsX0038 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0038 : List SFact := assumptionsX0038 ++ signsX0000

theorem conflictX0038 : Bracket.read (4,8,9) (signsX0000) = some false := by
  decide +kernel

def assumptionsX0157 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false]

def initialX0157 : List SFact := assumptionsX0157 ++ startingSigns false

def deduceX0157 : List Deduction :=
  [.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true)]

def signsX0157 : List SFact := (deduceX0157.reverse.map Deduction.fact) ++ initialX0157

theorem traceX0157_checked : replay initialX0157 deduceX0157 = some signsX0157 := by
  decide +kernel

def assumptionsX0158 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0158 : List SFact := assumptionsX0158 ++ startingSigns false

def deduceX0158 : List Deduction :=
  [.plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,3,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,3,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,3,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,3,5,7⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,2,3,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,5,7⟩ (Bracket.fact (6,2,5) true),
   .plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨7,0,3,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,3,5,6⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,5,6⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0158 : List SFact := (deduceX0158.reverse.map Deduction.fact) ++ initialX0158

theorem traceX0158_checked : replay initialX0158 deduceX0158 = some signsX0158 := by
  decide +kernel

def assumptionsX0159 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0159 : List SFact := assumptionsX0159 ++ startingSigns true

def deduceX0159 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,2,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,3,6,7⟩ (Bracket.fact (5,2,7) false),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,2,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,9) true),
   .plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,9) true)]

def signsX0159 : List SFact := (deduceX0159.reverse.map Deduction.fact) ++ initialX0159

theorem traceX0159_checked : replay initialX0159 deduceX0159 = some signsX0159 := by
  decide +kernel

def assumptionsX0160 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true]

def initialX0160 : List SFact := assumptionsX0160 ++ startingSigns true

def deduceX0160 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,2,3,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,2,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,0,4) true)]

def signsX0160 : List SFact := (deduceX0160.reverse.map Deduction.fact) ++ initialX0160

theorem traceX0160_checked : replay initialX0160 deduceX0160 = some signsX0160 := by
  decide +kernel

def assumptionsX0161 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0161 : List SFact := assumptionsX0161 ++ startingSigns true

def deduceX0161 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,4,7,9⟩ (Bracket.fact (6,7,9) true)]

def signsX0161 : List SFact := (deduceX0161.reverse.map Deduction.fact) ++ initialX0161

theorem traceX0161_checked : replay initialX0161 deduceX0161 = some signsX0161 := by
  decide +kernel

def assumptionsX0162 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0162 : List SFact := assumptionsX0162 ++ signsX0161

def deduceX0162 : List Deduction :=
  [.plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,4,8) true),
   .plucker ⟨8,0,3,4,1⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,4,1⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,2,4,1,6⟩ (Bracket.fact (8,4,6) false),
   .plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,3,4,1,7⟩ (Bracket.fact (8,4,7) false),
   .plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true),
   .via ⟨3,4,6,7,8,6⟩]

def signsX0162 : List SFact := (deduceX0162.reverse.map Deduction.fact) ++ initialX0162

theorem traceX0162_checked : replay initialX0162 deduceX0162 = some signsX0162 := by
  decide +kernel

def assumptionsX0163 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0163 : List SFact := assumptionsX0163 ++ signsX0161

theorem conflictX0163 : Bracket.read (4,8,9) (signsX0161) = some false := by
  decide +kernel

def assumptionsX0164 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0164 : List SFact := assumptionsX0164 ++ signsX0161

theorem conflictX0164 : Bracket.read (4,8,9) (signsX0161) = some false := by
  decide +kernel

def assumptionsX0165 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0165 : List SFact := assumptionsX0165 ++ signsX0161

theorem conflictX0165 : Bracket.read (5,8,9) (signsX0161) = some true := by
  decide +kernel

def assumptionsX0166 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0166 : List SFact := assumptionsX0166 ++ signsX0161

theorem conflictX0166 : Bracket.read (4,8,9) (signsX0161) = some false := by
  decide +kernel

def assumptionsX0167 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0167 : List SFact := assumptionsX0167 ++ signsX0161

theorem conflictX0167 : Bracket.read (4,8,9) (signsX0161) = some false := by
  decide +kernel

def assumptionsX0168 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0168 : List SFact := assumptionsX0168 ++ signsX0161

theorem conflictX0168 : Bracket.read (5,8,9) (signsX0161) = some true := by
  decide +kernel

def assumptionsX0169 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0169 : List SFact := assumptionsX0169 ++ signsX0161

def deduceX0169 : List Deduction :=
  []

def signsX0169 : List SFact := (deduceX0169.reverse.map Deduction.fact) ++ initialX0169

theorem traceX0169_checked : replay initialX0169 deduceX0169 = some signsX0169 := by
  decide +kernel

def assumptionsX0170 : List SFact := [Bracket.fact (6,7,8) true]

def initialX0170 : List SFact := assumptionsX0170 ++ signsX0169

def deduceX0170 : List Deduction :=
  []

def signsX0170 : List SFact := (deduceX0170.reverse.map Deduction.fact) ++ initialX0170

theorem traceX0170_checked : replay initialX0170 deduceX0170 = some signsX0170 := by
  decide +kernel

def assumptionsX0171 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0171 : List SFact := assumptionsX0171 ++ signsX0170

def deduceX0171 : List Deduction :=
  [.plucker ⟨6,2,5,8,9⟩ (Bracket.fact (6,5,8) false)]

def signsX0171 : List SFact := (deduceX0171.reverse.map Deduction.fact) ++ initialX0171

theorem traceX0171_checked : replay initialX0171 deduceX0171 = some signsX0171 := by
  decide +kernel

def assumptionsX0172 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0172 : List SFact := assumptionsX0172 ++ signsX0171

def deduceX0172 : List Deduction :=
  [.plucker ⟨7,3,5,8,9⟩ (Bracket.fact (7,5,8) false)]

def signsX0172 : List SFact := (deduceX0172.reverse.map Deduction.fact) ++ initialX0172

theorem traceX0172_checked : replay initialX0172 deduceX0172 = some signsX0172 := by
  decide +kernel

def assumptionsX0173 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0173 : List SFact := assumptionsX0173 ++ signsX0172

def deduceX0173 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true),
   .plucker ⟨0,3,5,6,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0173 : List SFact := (deduceX0173.reverse.map Deduction.fact) ++ initialX0173

theorem traceX0173_checked : replay initialX0173 deduceX0173 = some signsX0173 := by
  decide +kernel

def assumptionsX0174 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0174 : List SFact := assumptionsX0174 ++ signsX0172

def deduceX0174 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,8) true)]

def signsX0174 : List SFact := (deduceX0174.reverse.map Deduction.fact) ++ initialX0174

theorem traceX0174_checked : replay initialX0174 deduceX0174 = some signsX0174 := by
  decide +kernel

def assumptionsX0175 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0175 : List SFact := assumptionsX0175 ++ signsX0174

def deduceX0175 : List Deduction :=
  [.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0175 : List SFact := (deduceX0175.reverse.map Deduction.fact) ++ initialX0175

theorem traceX0175_checked : replay initialX0175 deduceX0175 = some signsX0175 := by
  decide +kernel

def assumptionsX0176 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0176 : List SFact := assumptionsX0176 ++ signsX0174

def deduceX0176 : List Deduction :=
  [.plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)]

def signsX0176 : List SFact := (deduceX0176.reverse.map Deduction.fact) ++ initialX0176

theorem traceX0176_checked : replay initialX0176 deduceX0176 = some signsX0176 := by
  decide +kernel

def assumptionsX0177 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0177 : List SFact := assumptionsX0177 ++ signsX0176

def deduceX0177 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,2,4,5,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0177 : List SFact := (deduceX0177.reverse.map Deduction.fact) ++ initialX0177

theorem traceX0177_checked : replay initialX0177 deduceX0177 = some signsX0177 := by
  decide +kernel

def assumptionsX0178 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0178 : List SFact := assumptionsX0178 ++ signsX0176

def deduceX0178 : List Deduction :=
  [.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)]

def signsX0178 : List SFact := (deduceX0178.reverse.map Deduction.fact) ++ initialX0178

theorem traceX0178_checked : replay initialX0178 deduceX0178 = some signsX0178 := by
  decide +kernel

def assumptionsX0179 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0179 : List SFact := assumptionsX0179 ++ signsX0178

def deduceX0179 : List Deduction :=
  [.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨2,3,5,7,8⟩ (Bracket.fact (2,5,8) false)]

def signsX0179 : List SFact := (deduceX0179.reverse.map Deduction.fact) ++ initialX0179

theorem traceX0179_checked : replay initialX0179 deduceX0179 = some signsX0179 := by
  decide +kernel

def assumptionsX0180 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0180 : List SFact := assumptionsX0180 ++ signsX0178

def deduceX0180 : List Deduction :=
  []

def signsX0180 : List SFact := (deduceX0180.reverse.map Deduction.fact) ++ initialX0180

theorem traceX0180_checked : replay initialX0180 deduceX0180 = some signsX0180 := by
  decide +kernel

def assumptionsX0181 : List SFact := [Bracket.fact (0,5,6) true]

def initialX0181 : List SFact := assumptionsX0181 ++ signsX0180

def deduceX0181 : List Deduction :=
  []

def signsX0181 : List SFact := (deduceX0181.reverse.map Deduction.fact) ++ initialX0181

theorem traceX0181_checked : replay initialX0181 deduceX0181 = some signsX0181 := by
  decide +kernel

def assumptionsX0182 : List SFact := [Bracket.fact (0,5,6) false]

def initialX0182 : List SFact := assumptionsX0182 ++ signsX0180

def deduceX0182 : List Deduction :=
  []

def signsX0182 : List SFact := (deduceX0182.reverse.map Deduction.fact) ++ initialX0182

theorem traceX0182_checked : replay initialX0182 deduceX0182 = some signsX0182 := by
  decide +kernel

def assumptionsX0183 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0183 : List SFact := assumptionsX0183 ++ signsX0176

def deduceX0183 : List Deduction :=
  [.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)]

def signsX0183 : List SFact := (deduceX0183.reverse.map Deduction.fact) ++ initialX0183

theorem traceX0183_checked : replay initialX0183 deduceX0183 = some signsX0183 := by
  decide +kernel

def assumptionsX0184 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0184 : List SFact := assumptionsX0184 ++ signsX0171

def deduceX0184 : List Deduction :=
  [.plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,4,8) true)]

def signsX0184 : List SFact := (deduceX0184.reverse.map Deduction.fact) ++ initialX0184

theorem traceX0184_checked : replay initialX0184 deduceX0184 = some signsX0184 := by
  decide +kernel

def assumptionsX0185 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0185 : List SFact := assumptionsX0185 ++ signsX0184

def deduceX0185 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true),
   .plucker ⟨0,3,5,6,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0185 : List SFact := (deduceX0185.reverse.map Deduction.fact) ++ initialX0185

theorem traceX0185_checked : replay initialX0185 deduceX0185 = some signsX0185 := by
  decide +kernel

def assumptionsX0186 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0186 : List SFact := assumptionsX0186 ++ signsX0184

def deduceX0186 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,8) true)]

def signsX0186 : List SFact := (deduceX0186.reverse.map Deduction.fact) ++ initialX0186

theorem traceX0186_checked : replay initialX0186 deduceX0186 = some signsX0186 := by
  decide +kernel

def assumptionsX0187 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0187 : List SFact := assumptionsX0187 ++ signsX0186

def deduceX0187 : List Deduction :=
  [.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0187 : List SFact := (deduceX0187.reverse.map Deduction.fact) ++ initialX0187

theorem traceX0187_checked : replay initialX0187 deduceX0187 = some signsX0187 := by
  decide +kernel

def assumptionsX0188 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0188 : List SFact := assumptionsX0188 ++ signsX0186

def deduceX0188 : List Deduction :=
  [.plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0188 : List SFact := (deduceX0188.reverse.map Deduction.fact) ++ initialX0188

theorem traceX0188_checked : replay initialX0188 deduceX0188 = some signsX0188 := by
  decide +kernel

def assumptionsX0189 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0189 : List SFact := assumptionsX0189 ++ signsX0188

def deduceX0189 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) false)]

def signsX0189 : List SFact := (deduceX0189.reverse.map Deduction.fact) ++ initialX0189

theorem traceX0189_checked : replay initialX0189 deduceX0189 = some signsX0189 := by
  decide +kernel

def assumptionsX0190 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0190 : List SFact := assumptionsX0190 ++ signsX0189

def deduceX0190 : List Deduction :=
  [.plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,7,8⟩ (Bracket.fact (5,2,8) true)]

def signsX0190 : List SFact := (deduceX0190.reverse.map Deduction.fact) ++ initialX0190

theorem traceX0190_checked : replay initialX0190 deduceX0190 = some signsX0190 := by
  decide +kernel

def assumptionsX0191 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0191 : List SFact := assumptionsX0191 ++ signsX0189

def deduceX0191 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0191 : List SFact := (deduceX0191.reverse.map Deduction.fact) ++ initialX0191

theorem traceX0191_checked : replay initialX0191 deduceX0191 = some signsX0191 := by
  decide +kernel

def assumptionsX0192 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0192 : List SFact := assumptionsX0192 ++ signsX0188

def deduceX0192 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0192 : List SFact := (deduceX0192.reverse.map Deduction.fact) ++ initialX0192

theorem traceX0192_checked : replay initialX0192 deduceX0192 = some signsX0192 := by
  decide +kernel

def assumptionsX0193 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0193 : List SFact := assumptionsX0193 ++ signsX0188

def deduceX0193 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0193 : List SFact := (deduceX0193.reverse.map Deduction.fact) ++ initialX0193

theorem traceX0193_checked : replay initialX0193 deduceX0193 = some signsX0193 := by
  decide +kernel

def assumptionsX0194 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0194 : List SFact := assumptionsX0194 ++ signsX0170

def deduceX0194 : List Deduction :=
  [.plucker ⟨6,2,4,8,9⟩ (Bracket.fact (6,4,8) true),
   .plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,3,4,6,7⟩ (Bracket.fact (8,4,7) false),
   .plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0194 : List SFact := (deduceX0194.reverse.map Deduction.fact) ++ initialX0194

theorem traceX0194_checked : replay initialX0194 deduceX0194 = some signsX0194 := by
  decide +kernel

def assumptionsX0195 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0195 : List SFact := assumptionsX0195 ++ signsX0194

def deduceX0195 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true),
   .plucker ⟨0,3,5,6,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false)]

def signsX0195 : List SFact := (deduceX0195.reverse.map Deduction.fact) ++ initialX0195

theorem traceX0195_checked : replay initialX0195 deduceX0195 = some signsX0195 := by
  decide +kernel

def assumptionsX0196 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0196 : List SFact := assumptionsX0196 ++ signsX0194

def deduceX0196 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨9,0,2,6,8⟩ (Bracket.fact (9,0,8) false)]

def signsX0196 : List SFact := (deduceX0196.reverse.map Deduction.fact) ++ initialX0196

theorem traceX0196_checked : replay initialX0196 deduceX0196 = some signsX0196 := by
  decide +kernel

def assumptionsX0197 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0197 : List SFact := assumptionsX0197 ++ signsX0196

def deduceX0197 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true)]

def signsX0197 : List SFact := (deduceX0197.reverse.map Deduction.fact) ++ initialX0197

theorem traceX0197_checked : replay initialX0197 deduceX0197 = some signsX0197 := by
  decide +kernel

def assumptionsX0198 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0198 : List SFact := assumptionsX0198 ++ signsX0197

def deduceX0198 : List Deduction :=
  [.plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,7,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,2,1,6,8⟩ (Bracket.fact (5,6,8) true)]

def signsX0198 : List SFact := (deduceX0198.reverse.map Deduction.fact) ++ initialX0198

theorem traceX0198_checked : replay initialX0198 deduceX0198 = some signsX0198 := by
  decide +kernel

def assumptionsX0199 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0199 : List SFact := assumptionsX0199 ++ signsX0198

def deduceX0199 : List Deduction :=
  [.plucker ⟨0,2,5,6,8⟩ (Bracket.fact (0,5,6) false)]

def signsX0199 : List SFact := (deduceX0199.reverse.map Deduction.fact) ++ initialX0199

theorem traceX0199_checked : replay initialX0199 deduceX0199 = some signsX0199 := by
  decide +kernel

def assumptionsX0200 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0200 : List SFact := assumptionsX0200 ++ signsX0198

def deduceX0200 : List Deduction :=
  []

def signsX0200 : List SFact := (deduceX0200.reverse.map Deduction.fact) ++ initialX0200

theorem traceX0200_checked : replay initialX0200 deduceX0200 = some signsX0200 := by
  decide +kernel

def assumptionsX0201 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0201 : List SFact := assumptionsX0201 ++ signsX0197

def deduceX0201 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0201 : List SFact := (deduceX0201.reverse.map Deduction.fact) ++ initialX0201

theorem traceX0201_checked : replay initialX0201 deduceX0201 = some signsX0201 := by
  decide +kernel

def assumptionsX0202 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0202 : List SFact := assumptionsX0202 ++ signsX0201

def deduceX0202 : List Deduction :=
  [.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false),
   .plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)]

def signsX0202 : List SFact := (deduceX0202.reverse.map Deduction.fact) ++ initialX0202

theorem traceX0202_checked : replay initialX0202 deduceX0202 = some signsX0202 := by
  decide +kernel

def assumptionsX0203 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0203 : List SFact := assumptionsX0203 ++ signsX0201

def deduceX0203 : List Deduction :=
  [.plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) false)]

def signsX0203 : List SFact := (deduceX0203.reverse.map Deduction.fact) ++ initialX0203

theorem traceX0203_checked : replay initialX0203 deduceX0203 = some signsX0203 := by
  decide +kernel

def assumptionsX0204 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0204 : List SFact := assumptionsX0204 ++ signsX0201

def deduceX0204 : List Deduction :=
  []

def signsX0204 : List SFact := (deduceX0204.reverse.map Deduction.fact) ++ initialX0204

theorem traceX0204_checked : replay initialX0204 deduceX0204 = some signsX0204 := by
  decide +kernel

def assumptionsX0205 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0205 : List SFact := assumptionsX0205 ++ signsX0201

def deduceX0205 : List Deduction :=
  [.plucker ⟨5,2,3,6,8⟩ (Bracket.fact (5,2,8) false),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true)]

def signsX0205 : List SFact := (deduceX0205.reverse.map Deduction.fact) ++ initialX0205

theorem traceX0205_checked : replay initialX0205 deduceX0205 = some signsX0205 := by
  decide +kernel

def assumptionsX0206 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0206 : List SFact := assumptionsX0206 ++ signsX0196

def deduceX0206 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)]

def signsX0206 : List SFact := (deduceX0206.reverse.map Deduction.fact) ++ initialX0206

theorem traceX0206_checked : replay initialX0206 deduceX0206 = some signsX0206 := by
  decide +kernel

def assumptionsX0207 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0207 : List SFact := assumptionsX0207 ++ signsX0206

def deduceX0207 : List Deduction :=
  [.plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) false),
   .plucker ⟨8,0,4,5,6⟩ (Bracket.fact (8,0,5) false)]

def signsX0207 : List SFact := (deduceX0207.reverse.map Deduction.fact) ++ initialX0207

theorem traceX0207_checked : replay initialX0207 deduceX0207 = some signsX0207 := by
  decide +kernel

def assumptionsX0208 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0208 : List SFact := assumptionsX0208 ++ signsX0206

def deduceX0208 : List Deduction :=
  [.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false)]

def signsX0208 : List SFact := (deduceX0208.reverse.map Deduction.fact) ++ initialX0208

theorem traceX0208_checked : replay initialX0208 deduceX0208 = some signsX0208 := by
  decide +kernel

def assumptionsX0209 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0209 : List SFact := assumptionsX0209 ++ signsX0206

def deduceX0209 : List Deduction :=
  []

def signsX0209 : List SFact := (deduceX0209.reverse.map Deduction.fact) ++ initialX0209

theorem traceX0209_checked : replay initialX0209 deduceX0209 = some signsX0209 := by
  decide +kernel

def assumptionsX0210 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0210 : List SFact := assumptionsX0210 ++ signsX0209

def deduceX0210 : List Deduction :=
  [.plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨8,0,2,5,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0210 : List SFact := (deduceX0210.reverse.map Deduction.fact) ++ initialX0210

theorem traceX0210_checked : replay initialX0210 deduceX0210 = some signsX0210 := by
  decide +kernel

def assumptionsX0211 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0211 : List SFact := assumptionsX0211 ++ signsX0209

def deduceX0211 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false)]

def signsX0211 : List SFact := (deduceX0211.reverse.map Deduction.fact) ++ initialX0211

theorem traceX0211_checked : replay initialX0211 deduceX0211 = some signsX0211 := by
  decide +kernel

def assumptionsX0212 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0212 : List SFact := assumptionsX0212 ++ signsX0209

def deduceX0212 : List Deduction :=
  [.plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,0,8) true)]

def signsX0212 : List SFact := (deduceX0212.reverse.map Deduction.fact) ++ initialX0212

theorem traceX0212_checked : replay initialX0212 deduceX0212 = some signsX0212 := by
  decide +kernel

def assumptionsX0213 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialX0213 : List SFact := assumptionsX0213 ++ signsX0209

def deduceX0213 : List Deduction :=
  [.plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,2,5) true),
   .plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)]

def signsX0213 : List SFact := (deduceX0213.reverse.map Deduction.fact) ++ initialX0213

theorem traceX0213_checked : replay initialX0213 deduceX0213 = some signsX0213 := by
  decide +kernel

def assumptionsX0214 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialX0214 : List SFact := assumptionsX0214 ++ signsX0206

def deduceX0214 : List Deduction :=
  [.plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,2,8) false),
   .plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false),
   .plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,5) true),
   .plucker ⟨8,0,2,5,6⟩ (Bracket.fact (8,0,5) true)]

def signsX0214 : List SFact := (deduceX0214.reverse.map Deduction.fact) ++ initialX0214

theorem traceX0214_checked : replay initialX0214 deduceX0214 = some signsX0214 := by
  decide +kernel

def assumptionsX0215 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0215 : List SFact := assumptionsX0215 ++ signsX0196

def deduceX0215 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)]

def signsX0215 : List SFact := (deduceX0215.reverse.map Deduction.fact) ++ initialX0215

theorem traceX0215_checked : replay initialX0215 deduceX0215 = some signsX0215 := by
  decide +kernel

def assumptionsX0216 : List SFact := [Bracket.fact (6,7,8) false]

def initialX0216 : List SFact := assumptionsX0216 ++ signsX0169

def deduceX0216 : List Deduction :=
  [.plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,4,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,2,5,7,8⟩ (Bracket.fact (6,5,8) false),
   .plucker ⟨7,0,3,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,6,8⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,3,5,6,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,3,4,1,6⟩ (Bracket.fact (8,4,1) true)]

def signsX0216 : List SFact := (deduceX0216.reverse.map Deduction.fact) ++ initialX0216

theorem traceX0216_checked : replay initialX0216 deduceX0216 = some signsX0216 := by
  decide +kernel

def assumptionsX0217 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0217 : List SFact := assumptionsX0217 ++ signsX0161

theorem conflictX0217 : Bracket.read (4,8,9) (signsX0161) = some false := by
  decide +kernel

def assumptionsX0218 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0218 : List SFact := assumptionsX0218 ++ signsX0161

theorem conflictX0218 : Bracket.read (5,8,9) (signsX0161) = some true := by
  decide +kernel

def assumptionsX0219 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0219 : List SFact := assumptionsX0219 ++ signsX0161

def deduceX0219 : List Deduction :=
  [.plucker ⟨3,0,5,8,9⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨5,0,3,4,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,3,4,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,2,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) false)]

def signsX0219 : List SFact := (deduceX0219.reverse.map Deduction.fact) ++ initialX0219

theorem traceX0219_checked : replay initialX0219 deduceX0219 = some signsX0219 := by
  decide +kernel

def assumptionsX0220 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0220 : List SFact := assumptionsX0220 ++ signsX0161

theorem conflictX0220 : Bracket.read (4,8,9) (signsX0161) = some false := by
  decide +kernel

def assumptionsX0221 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0221 : List SFact := assumptionsX0221 ++ startingSigns true

def deduceX0221 : List Deduction :=
  [.plucker ⟨2,0,4,1,6⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨2,0,5,1,6⟩ (Bracket.fact (2,5,6) true),
   .plucker ⟨3,0,2,5,9⟩ (Bracket.fact (3,0,9) false),
   .plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false),
   .plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,3,5,9⟩ (Bracket.fact (4,0,9) false),
   .plucker ⟨4,2,3,5,9⟩ (Bracket.fact (4,2,9) false),
   .plucker ⟨4,2,5,6,9⟩ (Bracket.fact (4,6,9) false),
   .plucker ⟨4,3,5,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,3,5,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,3,1,9⟩ (Bracket.fact (5,0,9) true),
   .plucker ⟨5,2,3,1,9⟩ (Bracket.fact (5,2,9) true),
   .plucker ⟨5,2,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,3,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,4,1,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true),
   .plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true),
   .plucker ⟨1,0,2,4,6⟩ (Bracket.fact (1,4,6) false),
   .plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false),
   .plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,9) true),
   .plucker ⟨6,2,3,1,8⟩ (Bracket.fact (6,2,8) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) true)]

def signsX0221 : List SFact := (deduceX0221.reverse.map Deduction.fact) ++ initialX0221

theorem traceX0221_checked : replay initialX0221 deduceX0221 = some signsX0221 := by
  decide +kernel

def assumptionsX0222 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0222 : List SFact := assumptionsX0222 ++ signsX0221

def deduceX0222 : List Deduction :=
  [.plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,4,8) true),
   .plucker ⟨8,0,3,4,1⟩ (Bracket.fact (8,0,4) true),
   .plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true),
   .plucker ⟨8,2,3,4,1⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,2,4,1,6⟩ (Bracket.fact (8,4,6) false),
   .plucker ⟨8,2,1,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,3,4,1,7⟩ (Bracket.fact (8,4,7) false),
   .plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0222 : List SFact := (deduceX0222.reverse.map Deduction.fact) ++ initialX0222

theorem traceX0222_checked : replay initialX0222 deduceX0222 = some signsX0222 := by
  decide +kernel

def assumptionsX0223 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0223 : List SFact := assumptionsX0223 ++ signsX0221

theorem conflictX0223 : Bracket.read (4,8,9) (signsX0221) = some false := by
  decide +kernel

def assumptionsX0224 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0224 : List SFact := assumptionsX0224 ++ signsX0221

theorem conflictX0224 : Bracket.read (4,8,9) (signsX0221) = some false := by
  decide +kernel

def assumptionsX0225 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0225 : List SFact := assumptionsX0225 ++ signsX0221

theorem conflictX0225 : Bracket.read (5,8,9) (signsX0221) = some true := by
  decide +kernel

def assumptionsX0226 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0226 : List SFact := assumptionsX0226 ++ signsX0221

theorem conflictX0226 : Bracket.read (4,8,9) (signsX0221) = some false := by
  decide +kernel

def assumptionsX0227 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0227 : List SFact := assumptionsX0227 ++ signsX0221

theorem conflictX0227 : Bracket.read (4,8,9) (signsX0221) = some false := by
  decide +kernel

def assumptionsX0228 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0228 : List SFact := assumptionsX0228 ++ signsX0221

theorem conflictX0228 : Bracket.read (5,8,9) (signsX0221) = some true := by
  decide +kernel

def assumptionsX0229 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0229 : List SFact := assumptionsX0229 ++ signsX0221

def deduceX0229 : List Deduction :=
  []

def signsX0229 : List SFact := (deduceX0229.reverse.map Deduction.fact) ++ initialX0229

theorem traceX0229_checked : replay initialX0229 deduceX0229 = some signsX0229 := by
  decide +kernel

def assumptionsX0230 : List SFact := [Bracket.fact (6,8,9) true]

def initialX0230 : List SFact := assumptionsX0230 ++ signsX0229

def deduceX0230 : List Deduction :=
  [.plucker ⟨6,2,5,8,9⟩ (Bracket.fact (6,5,8) false)]

def signsX0230 : List SFact := (deduceX0230.reverse.map Deduction.fact) ++ initialX0230

theorem traceX0230_checked : replay initialX0230 deduceX0230 = some signsX0230 := by
  decide +kernel

def assumptionsX0231 : List SFact := [Bracket.fact (7,8,9) true]

def initialX0231 : List SFact := assumptionsX0231 ++ signsX0230

def deduceX0231 : List Deduction :=
  [.plucker ⟨7,3,5,8,9⟩ (Bracket.fact (7,5,8) false)]

def signsX0231 : List SFact := (deduceX0231.reverse.map Deduction.fact) ++ initialX0231

theorem traceX0231_checked : replay initialX0231 deduceX0231 = some signsX0231 := by
  decide +kernel

def assumptionsX0232 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0232 : List SFact := assumptionsX0232 ++ signsX0231

def deduceX0232 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true),
   .plucker ⟨0,3,5,6,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0232 : List SFact := (deduceX0232.reverse.map Deduction.fact) ++ initialX0232

theorem traceX0232_checked : replay initialX0232 deduceX0232 = some signsX0232 := by
  decide +kernel

def assumptionsX0233 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0233 : List SFact := assumptionsX0233 ++ signsX0231

def deduceX0233 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,8) true)]

def signsX0233 : List SFact := (deduceX0233.reverse.map Deduction.fact) ++ initialX0233

theorem traceX0233_checked : replay initialX0233 deduceX0233 = some signsX0233 := by
  decide +kernel

def assumptionsX0234 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0234 : List SFact := assumptionsX0234 ++ signsX0233

def deduceX0234 : List Deduction :=
  [.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0234 : List SFact := (deduceX0234.reverse.map Deduction.fact) ++ initialX0234

theorem traceX0234_checked : replay initialX0234 deduceX0234 = some signsX0234 := by
  decide +kernel

def assumptionsX0235 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0235 : List SFact := assumptionsX0235 ++ signsX0234

def deduceX0235 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,4,7,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) true),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) true)]

def signsX0235 : List SFact := (deduceX0235.reverse.map Deduction.fact) ++ initialX0235

theorem traceX0235_checked : replay initialX0235 deduceX0235 = some signsX0235 := by
  decide +kernel

def assumptionsX0236 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0236 : List SFact := assumptionsX0236 ++ signsX0234

def deduceX0236 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0236 : List SFact := (deduceX0236.reverse.map Deduction.fact) ++ initialX0236

theorem traceX0236_checked : replay initialX0236 deduceX0236 = some signsX0236 := by
  decide +kernel

def assumptionsX0237 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0237 : List SFact := assumptionsX0237 ++ signsX0236

def deduceX0237 : List Deduction :=
  [.plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)]

def signsX0237 : List SFact := (deduceX0237.reverse.map Deduction.fact) ++ initialX0237

theorem traceX0237_checked : replay initialX0237 deduceX0237 = some signsX0237 := by
  decide +kernel

def assumptionsX0238 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0238 : List SFact := assumptionsX0238 ++ signsX0236

def deduceX0238 : List Deduction :=
  [.plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0238 : List SFact := (deduceX0238.reverse.map Deduction.fact) ++ initialX0238

theorem traceX0238_checked : replay initialX0238 deduceX0238 = some signsX0238 := by
  decide +kernel

def assumptionsX0239 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialX0239 : List SFact := assumptionsX0239 ++ signsX0236

def deduceX0239 : List Deduction :=
  []

def signsX0239 : List SFact := (deduceX0239.reverse.map Deduction.fact) ++ initialX0239

theorem traceX0239_checked : replay initialX0239 deduceX0239 = some signsX0239 := by
  decide +kernel

def assumptionsX0240 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0240 : List SFact := assumptionsX0240 ++ signsX0236

def deduceX0240 : List Deduction :=
  [.plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨7,0,2,4,8⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨8,0,2,4,7⟩ (Bracket.fact (8,0,4) true)]

def signsX0240 : List SFact := (deduceX0240.reverse.map Deduction.fact) ++ initialX0240

theorem traceX0240_checked : replay initialX0240 deduceX0240 = some signsX0240 := by
  decide +kernel

def assumptionsX0241 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0241 : List SFact := assumptionsX0241 ++ signsX0234

def deduceX0241 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) true)]

def signsX0241 : List SFact := (deduceX0241.reverse.map Deduction.fact) ++ initialX0241

theorem traceX0241_checked : replay initialX0241 deduceX0241 = some signsX0241 := by
  decide +kernel

def assumptionsX0242 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0242 : List SFact := assumptionsX0242 ++ signsX0233

def deduceX0242 : List Deduction :=
  [.plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) false)]

def signsX0242 : List SFact := (deduceX0242.reverse.map Deduction.fact) ++ initialX0242

theorem traceX0242_checked : replay initialX0242 deduceX0242 = some signsX0242 := by
  decide +kernel

def assumptionsX0243 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0243 : List SFact := assumptionsX0243 ++ signsX0242

def deduceX0243 : List Deduction :=
  [.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false),
   .plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,2,4,5,7⟩ (Bracket.fact (8,2,5) false)]

def signsX0243 : List SFact := (deduceX0243.reverse.map Deduction.fact) ++ initialX0243

theorem traceX0243_checked : replay initialX0243 deduceX0243 = some signsX0243 := by
  decide +kernel

def assumptionsX0244 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0244 : List SFact := assumptionsX0244 ++ signsX0242

def deduceX0244 : List Deduction :=
  [.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,0,4,5,7⟩ (Bracket.fact (8,0,5) false)]

def signsX0244 : List SFact := (deduceX0244.reverse.map Deduction.fact) ++ initialX0244

theorem traceX0244_checked : replay initialX0244 deduceX0244 = some signsX0244 := by
  decide +kernel

def assumptionsX0245 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialX0245 : List SFact := assumptionsX0245 ++ signsX0242

def deduceX0245 : List Deduction :=
  [.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) true)]

def signsX0245 : List SFact := (deduceX0245.reverse.map Deduction.fact) ++ initialX0245

theorem traceX0245_checked : replay initialX0245 deduceX0245 = some signsX0245 := by
  decide +kernel

def assumptionsX0246 : List SFact := [Bracket.fact (7,8,9) false]

def initialX0246 : List SFact := assumptionsX0246 ++ signsX0230

def deduceX0246 : List Deduction :=
  [.plucker ⟨7,3,4,8,9⟩ (Bracket.fact (7,4,8) true)]

def signsX0246 : List SFact := (deduceX0246.reverse.map Deduction.fact) ++ initialX0246

theorem traceX0246_checked : replay initialX0246 deduceX0246 = some signsX0246 := by
  decide +kernel

def assumptionsX0247 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0247 : List SFact := assumptionsX0247 ++ signsX0246

def deduceX0247 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true),
   .plucker ⟨0,3,5,6,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨5,0,4,6,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨9,0,3,6,8⟩ (Bracket.fact (9,0,8) true)]

def signsX0247 : List SFact := (deduceX0247.reverse.map Deduction.fact) ++ initialX0247

theorem traceX0247_checked : replay initialX0247 deduceX0247 = some signsX0247 := by
  decide +kernel

def assumptionsX0248 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0248 : List SFact := assumptionsX0248 ++ signsX0246

def deduceX0248 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,8) true)]

def signsX0248 : List SFact := (deduceX0248.reverse.map Deduction.fact) ++ initialX0248

theorem traceX0248_checked : replay initialX0248 deduceX0248 = some signsX0248 := by
  decide +kernel

def assumptionsX0249 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialX0249 : List SFact := assumptionsX0249 ++ signsX0248

def deduceX0249 : List Deduction :=
  [.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)]

def signsX0249 : List SFact := (deduceX0249.reverse.map Deduction.fact) ++ initialX0249

theorem traceX0249_checked : replay initialX0249 deduceX0249 = some signsX0249 := by
  decide +kernel

def assumptionsX0250 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0250 : List SFact := assumptionsX0250 ++ signsX0249

def deduceX0250 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) false)]

def signsX0250 : List SFact := (deduceX0250.reverse.map Deduction.fact) ++ initialX0250

theorem traceX0250_checked : replay initialX0250 deduceX0250 = some signsX0250 := by
  decide +kernel

def assumptionsX0251 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0251 : List SFact := assumptionsX0251 ++ signsX0249

def deduceX0251 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0251 : List SFact := (deduceX0251.reverse.map Deduction.fact) ++ initialX0251

theorem traceX0251_checked : replay initialX0251 deduceX0251 = some signsX0251 := by
  decide +kernel

def assumptionsX0252 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0252 : List SFact := assumptionsX0252 ++ signsX0249

def deduceX0252 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,7,8⟩ (Bracket.fact (4,2,8) false),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0252 : List SFact := (deduceX0252.reverse.map Deduction.fact) ++ initialX0252

theorem traceX0252_checked : replay initialX0252 deduceX0252 = some signsX0252 := by
  decide +kernel

def assumptionsX0253 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialX0253 : List SFact := assumptionsX0253 ++ signsX0248

def deduceX0253 : List Deduction :=
  [.plucker ⟨4,0,3,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨4,2,3,6,8⟩ (Bracket.fact (4,2,8) false)]

def signsX0253 : List SFact := (deduceX0253.reverse.map Deduction.fact) ++ initialX0253

theorem traceX0253_checked : replay initialX0253 deduceX0253 = some signsX0253 := by
  decide +kernel

def assumptionsX0254 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0254 : List SFact := assumptionsX0254 ++ signsX0253

def deduceX0254 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,8) false)]

def signsX0254 : List SFact := (deduceX0254.reverse.map Deduction.fact) ++ initialX0254

theorem traceX0254_checked : replay initialX0254 deduceX0254 = some signsX0254 := by
  decide +kernel

def assumptionsX0255 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0255 : List SFact := assumptionsX0255 ++ signsX0253

def deduceX0255 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0255 : List SFact := (deduceX0255.reverse.map Deduction.fact) ++ initialX0255

theorem traceX0255_checked : replay initialX0255 deduceX0255 = some signsX0255 := by
  decide +kernel

def assumptionsX0256 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0256 : List SFact := assumptionsX0256 ++ signsX0253

def deduceX0256 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨9,0,3,7,8⟩ (Bracket.fact (9,0,8) false),
   .plucker ⟨9,2,3,7,8⟩ (Bracket.fact (9,2,8) false)]

def signsX0256 : List SFact := (deduceX0256.reverse.map Deduction.fact) ++ initialX0256

theorem traceX0256_checked : replay initialX0256 deduceX0256 = some signsX0256 := by
  decide +kernel

def assumptionsX0257 : List SFact := [Bracket.fact (6,8,9) false]

def initialX0257 : List SFact := assumptionsX0257 ++ signsX0229

def deduceX0257 : List Deduction :=
  [.plucker ⟨6,2,4,8,9⟩ (Bracket.fact (6,4,8) true),
   .plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true),
   .plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true),
   .plucker ⟨8,3,4,6,7⟩ (Bracket.fact (8,4,7) false),
   .plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)]

def signsX0257 : List SFact := (deduceX0257.reverse.map Deduction.fact) ++ initialX0257

theorem traceX0257_checked : replay initialX0257 deduceX0257 = some signsX0257 := by
  decide +kernel

def assumptionsX0258 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0258 : List SFact := assumptionsX0258 ++ signsX0257

def deduceX0258 : List Deduction :=
  [.plucker ⟨0,2,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) true),
   .plucker ⟨0,3,5,6,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨6,0,2,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,8) false)]

def signsX0258 : List SFact := (deduceX0258.reverse.map Deduction.fact) ++ initialX0258

theorem traceX0258_checked : replay initialX0258 deduceX0258 = some signsX0258 := by
  decide +kernel

def assumptionsX0259 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialX0259 : List SFact := assumptionsX0259 ++ signsX0257

def deduceX0259 : List Deduction :=
  [.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,0,8) false),
   .plucker ⟨9,0,2,6,8⟩ (Bracket.fact (9,0,8) false)]

def signsX0259 : List SFact := (deduceX0259.reverse.map Deduction.fact) ++ initialX0259

theorem traceX0259_checked : replay initialX0259 deduceX0259 = some signsX0259 := by
  decide +kernel

def assumptionsX0260 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0260 : List SFact := assumptionsX0260 ++ signsX0259

def deduceX0260 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true)]

def signsX0260 : List SFact := (deduceX0260.reverse.map Deduction.fact) ++ initialX0260

theorem traceX0260_checked : replay initialX0260 deduceX0260 = some signsX0260 := by
  decide +kernel

def assumptionsX0261 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0261 : List SFact := assumptionsX0261 ++ signsX0259

def deduceX0261 : List Deduction :=
  [.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)]

def signsX0261 : List SFact := (deduceX0261.reverse.map Deduction.fact) ++ initialX0261

theorem traceX0261_checked : replay initialX0261 deduceX0261 = some signsX0261 := by
  decide +kernel

def assumptionsX0262 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialX0262 : List SFact := assumptionsX0262 ++ signsX0259

def deduceX0262 : List Deduction :=
  [.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true)]

def signsX0262 : List SFact := (deduceX0262.reverse.map Deduction.fact) ++ initialX0262

theorem traceX0262_checked : replay initialX0262 deduceX0262 = some signsX0262 := by
  decide +kernel

def assumptionsX0263 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialX0263 : List SFact := assumptionsX0263 ++ signsX0221

theorem conflictX0263 : Bracket.read (4,8,9) (signsX0221) = some false := by
  decide +kernel

def assumptionsX0264 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialX0264 : List SFact := assumptionsX0264 ++ signsX0221

theorem conflictX0264 : Bracket.read (5,8,9) (signsX0221) = some true := by
  decide +kernel

def assumptionsX0265 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialX0265 : List SFact := assumptionsX0265 ++ signsX0221

def deduceX0265 : List Deduction :=
  [.plucker ⟨3,0,5,8,9⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨5,0,3,4,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,2,3,4,8⟩ (Bracket.fact (5,2,8) true),
   .plucker ⟨5,2,4,6,8⟩ (Bracket.fact (5,6,8) true),
   .plucker ⟨5,3,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false),
   .plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false),
   .plucker ⟨8,2,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) false)]

def signsX0265 : List SFact := (deduceX0265.reverse.map Deduction.fact) ++ initialX0265

theorem traceX0265_checked : replay initialX0265 deduceX0265 = some signsX0265 := by
  decide +kernel

def assumptionsX0266 : List SFact := [Bracket.fact (1,8,9) true, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialX0266 : List SFact := assumptionsX0266 ++ signsX0221

theorem conflictX0266 : Bracket.read (4,8,9) (signsX0221) = some false := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.TwoLowerTop
