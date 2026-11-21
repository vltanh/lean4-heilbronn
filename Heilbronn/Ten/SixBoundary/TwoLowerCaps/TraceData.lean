module

public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.Signs

/-! The 941 Plücker deductions in the mixed exterior rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open Cover SignTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def assumptionsX0035 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0035 : List SFact := assumptionsX0035 ++ startingSigns .rightTop false

def deductionsX0035 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,3,4,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨6,3,5,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0035 : List SFact := (applyTrace initialX0035 deductionsX0035).getD []

theorem traceX0035_checked : applyTrace initialX0035 deductionsX0035 = some signsX0035 := by
  decide +kernel

def assumptionsX0042 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0042 : List SFact := assumptionsX0042 ++ startingSigns .rightTop false

def deductionsX0042 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,3,4,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0042 : List SFact := (applyTrace initialX0042 deductionsX0042).getD []

theorem traceX0042_checked : applyTrace initialX0042 deductionsX0042 = some signsX0042 := by
  decide +kernel

def assumptionsX0043 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false]

def initialX0043 : List SFact := assumptionsX0043 ++ startingSigns .rightTop false

def deductionsX0043 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,3,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,3,4,7⟩, Bracket.fact (6,2,4) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,0,3,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,2,3,4,6⟩, Bracket.fact (7,2,4) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0043 : List SFact := (applyTrace initialX0043 deductionsX0043).getD []

theorem traceX0043_checked : applyTrace initialX0043 deductionsX0043 = some signsX0043 := by
  decide +kernel

def assumptionsX0044 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0044 : List SFact := assumptionsX0044 ++ startingSigns .rightTop false

def deductionsX0044 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,3,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,3,5,7⟩, Bracket.fact (6,0,5) true),
   (⟨6,0,3,5,9⟩, Bracket.fact (6,0,9) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,0,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨6,0,5,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,3,4,7⟩, Bracket.fact (6,2,4) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,5,7⟩, Bracket.fact (6,2,5) true),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨7,0,3,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,0,3,5,6⟩, Bracket.fact (7,0,5) true),
   (⟨7,0,3,5,9⟩, Bracket.fact (7,0,9) true),
   (⟨7,0,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨7,2,3,4,6⟩, Bracket.fact (7,2,4) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,2,3,5,6⟩, Bracket.fact (7,2,5) true),
   (⟨7,2,3,5,9⟩, Bracket.fact (7,2,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0044 : List SFact := (applyTrace initialX0044 deductionsX0044).getD []

theorem traceX0044_checked : applyTrace initialX0044 deductionsX0044 = some signsX0044 := by
  decide +kernel

def assumptionsX0045 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0045 : List SFact := assumptionsX0045 ++ startingSigns .rightTop true

def deductionsX0045 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,6,7⟩, Bracket.fact (4,2,7) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,3,6,7⟩, Bracket.fact (5,2,7) false),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,2,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,2,5,7⟩, Bracket.fact (6,0,5) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,3,5,9⟩, Bracket.fact (6,0,9) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,0,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨6,0,5,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,2,5,6⟩, Bracket.fact (7,0,5) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,0,3,5,9⟩, Bracket.fact (7,0,9) true),
   (⟨7,0,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,2,3,5,9⟩, Bracket.fact (7,2,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0045 : List SFact := (applyTrace initialX0045 deductionsX0045).getD []

theorem traceX0045_checked : applyTrace initialX0045 deductionsX0045 = some signsX0045 := by
  decide +kernel

def assumptionsX0046 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true]

def initialX0046 : List SFact := assumptionsX0046 ++ startingSigns .rightTop true

def deductionsX0046 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,6,7⟩, Bracket.fact (4,2,7) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0046 : List SFact := (applyTrace initialX0046 deductionsX0046).getD []

theorem traceX0046_checked : applyTrace initialX0046 deductionsX0046 = some signsX0046 := by
  decide +kernel

def assumptionsX0047 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0047 : List SFact := assumptionsX0047 ++ startingSigns .rightTop true

def deductionsX0047 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,4,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0047 : List SFact := (applyTrace initialX0047 deductionsX0047).getD []

theorem traceX0047_checked : applyTrace initialX0047 deductionsX0047 = some signsX0047 := by
  decide +kernel

def assumptionsX0048 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0048 : List SFact := assumptionsX0048 ++ startingSigns .rightTop true

def deductionsX0048 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) true),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,3,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,3,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,5,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,5,9⟩, Bracket.fact (8,2,9) false)]

def signsX0048 : List SFact := (applyTrace initialX0048 deductionsX0048).getD []

theorem traceX0048_checked : applyTrace initialX0048 deductionsX0048 = some signsX0048 := by
  decide +kernel

def assumptionsX0049 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0049 : List SFact := assumptionsX0049 ++ startingSigns .leftTop false

def deductionsX0049 : List (Plucker × SFact) :=
  [(⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,3,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,3,5,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨6,3,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨6,3,1,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0049 : List SFact := (applyTrace initialX0049 deductionsX0049).getD []

theorem traceX0049_checked : applyTrace initialX0049 deductionsX0049 = some signsX0049 := by
  decide +kernel

def assumptionsX0050 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0050 : List SFact := assumptionsX0050 ++ startingSigns .leftTop false

def deductionsX0050 : List (Plucker × SFact) :=
  [(⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,3,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,3,4,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,3,4,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨6,3,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0050 : List SFact := (applyTrace initialX0050 deductionsX0050).getD []

theorem traceX0050_checked : applyTrace initialX0050 deductionsX0050 = some signsX0050 := by
  decide +kernel

def assumptionsX0051 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false]

def initialX0051 : List SFact := assumptionsX0051 ++ startingSigns .leftTop false

def deductionsX0051 : List (Plucker × SFact) :=
  [(⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,0,3,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,2,3,4,7⟩, Bracket.fact (6,2,4) true),
   (⟨6,3,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,3,5,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,3,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨7,0,3,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,2,3,4,6⟩, Bracket.fact (7,2,4) true),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0051 : List SFact := (applyTrace initialX0051 deductionsX0051).getD []

theorem traceX0051_checked : applyTrace initialX0051 deductionsX0051 = some signsX0051 := by
  decide +kernel

def assumptionsX0052 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0052 : List SFact := assumptionsX0052 ++ startingSigns .leftTop false

def deductionsX0052 : List (Plucker × SFact) :=
  [(⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,3,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,3,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,0,3,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,3,5,7⟩, Bracket.fact (6,0,5) true),
   (⟨6,0,3,5,9⟩, Bracket.fact (6,0,9) true),
   (⟨6,0,5,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,3,4,7⟩, Bracket.fact (6,2,4) true),
   (⟨6,2,3,5,7⟩, Bracket.fact (6,2,5) true),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,3,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,3,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨7,0,3,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,3,5,6⟩, Bracket.fact (7,0,5) true),
   (⟨7,0,3,5,9⟩, Bracket.fact (7,0,9) true),
   (⟨7,2,3,4,6⟩, Bracket.fact (7,2,4) true),
   (⟨7,2,3,5,6⟩, Bracket.fact (7,2,5) true),
   (⟨7,2,3,5,9⟩, Bracket.fact (7,2,9) true),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0052 : List SFact := (applyTrace initialX0052 deductionsX0052).getD []

theorem traceX0052_checked : applyTrace initialX0052 deductionsX0052 = some signsX0052 := by
  decide +kernel

def assumptionsX0053 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0053 : List SFact := assumptionsX0053 ++ startingSigns .leftTop true

def deductionsX0053 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,2,3,6,7⟩, Bracket.fact (4,2,7) false),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,3,6,7⟩, Bracket.fact (5,2,7) false),
   (⟨5,2,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,2,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,2,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,2,5,7⟩, Bracket.fact (6,0,5) true),
   (⟨6,0,3,5,9⟩, Bracket.fact (6,0,9) true),
   (⟨6,0,5,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,3,1,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,2,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,2,5,6⟩, Bracket.fact (7,0,5) true),
   (⟨7,0,3,5,9⟩, Bracket.fact (7,0,9) true),
   (⟨7,2,3,5,9⟩, Bracket.fact (7,2,9) true),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0053 : List SFact := (applyTrace initialX0053 deductionsX0053).getD []

theorem traceX0053_checked : applyTrace initialX0053 deductionsX0053 = some signsX0053 := by
  decide +kernel

def assumptionsX0054 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true]

def initialX0054 : List SFact := assumptionsX0054 ++ startingSigns .leftTop true

def deductionsX0054 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,2,3,6,7⟩, Bracket.fact (4,2,7) false),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,3,1,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,2,5,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0054 : List SFact := (applyTrace initialX0054 deductionsX0054).getD []

theorem traceX0054_checked : applyTrace initialX0054 deductionsX0054 = some signsX0054 := by
  decide +kernel

def assumptionsX0055 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0055 : List SFact := assumptionsX0055 ++ startingSigns .leftTop true

def deductionsX0055 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,3,1,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,2,4,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,4,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0055 : List SFact := (applyTrace initialX0055 deductionsX0055).getD []

theorem traceX0055_checked : applyTrace initialX0055 deductionsX0055 = some signsX0055 := by
  decide +kernel

def assumptionsX0057 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0057 : List SFact := assumptionsX0057 ++ startingSigns .leftTop true

def deductionsX0057 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,5,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,2,1,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨3,0,5,8,9⟩, Bracket.fact (3,8,9) false),
   (⟨4,0,3,5,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,3,1,8⟩, Bracket.fact (4,0,8) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,1,8⟩, Bracket.fact (4,2,8) false),
   (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) false),
   (⟨4,3,5,7,9⟩, Bracket.fact (4,7,9) false),
   (⟨5,0,3,1,8⟩, Bracket.fact (5,0,8) false),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) true),
   (⟨5,2,3,1,8⟩, Bracket.fact (5,2,8) false),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) true),
   (⟨5,2,1,6,8⟩, Bracket.fact (5,6,8) false),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) true),
   (⟨5,3,1,7,8⟩, Bracket.fact (5,7,8) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) true),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,5,8,9⟩, Bracket.fact (1,8,9) false),
   (⟨6,2,3,5,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,3,1,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,3,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,4,5,8⟩, Bracket.fact (6,4,8) true),
   (⟨6,2,5,8,9⟩, Bracket.fact (6,8,9) false),
   (⟨7,3,4,5,8⟩, Bracket.fact (7,4,8) true),
   (⟨7,3,5,8,9⟩, Bracket.fact (7,8,9) false),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) true),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) true)]

def signsX0057 : List SFact := (applyTrace initialX0057 deductionsX0057).getD []

theorem traceX0057_checked : applyTrace initialX0057 deductionsX0057 = some signsX0057 := by
  decide +kernel

def assumptionsX0056 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0056 : List SFact := assumptionsX0056 ++ startingSigns .rightLeft false

def deductionsX0056 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,3,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,3,4,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨6,3,1,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0056 : List SFact := (applyTrace initialX0056 deductionsX0056).getD []

theorem traceX0056_checked : applyTrace initialX0056 deductionsX0056 = some signsX0056 := by
  decide +kernel

def assumptionsX0058 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0058 : List SFact := assumptionsX0058 ++ startingSigns .rightLeft false

def deductionsX0058 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,3,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,3,4,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0058 : List SFact := (applyTrace initialX0058 deductionsX0058).getD []

theorem traceX0058_checked : applyTrace initialX0058 deductionsX0058 = some signsX0058 := by
  decide +kernel

def assumptionsX0059 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false]

def initialX0059 : List SFact := assumptionsX0059 ++ startingSigns .rightLeft false

def deductionsX0059 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,3,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,3,4,7⟩, Bracket.fact (6,2,4) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,3,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨6,3,5,7,9⟩, Bracket.fact (6,7,9) false),
   (⟨7,0,3,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,2,3,4,6⟩, Bracket.fact (7,2,4) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0059 : List SFact := (applyTrace initialX0059 deductionsX0059).getD []

theorem traceX0059_checked : applyTrace initialX0059 deductionsX0059 = some signsX0059 := by
  decide +kernel

def assumptionsX0060 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0060 : List SFact := assumptionsX0060 ++ startingSigns .rightLeft false

def deductionsX0060 : List (Plucker × SFact) :=
  [(⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,3,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,3,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,3,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,3,5,7⟩, Bracket.fact (6,0,5) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,3,4,7⟩, Bracket.fact (6,2,4) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,5,7⟩, Bracket.fact (6,2,5) true),
   (⟨6,3,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,3,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,0,3,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,0,3,5,6⟩, Bracket.fact (7,0,5) true),
   (⟨7,2,3,4,6⟩, Bracket.fact (7,2,4) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,2,3,5,6⟩, Bracket.fact (7,2,5) true),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0060 : List SFact := (applyTrace initialX0060 deductionsX0060).getD []

theorem traceX0060_checked : applyTrace initialX0060 deductionsX0060 = some signsX0060 := by
  decide +kernel

def assumptionsX0062 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialX0062 : List SFact := assumptionsX0062 ++ startingSigns .rightLeft true

def deductionsX0062 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,6,7⟩, Bracket.fact (4,2,7) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,2,3,6,7⟩, Bracket.fact (5,2,7) false),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,2,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,2,5,7⟩, Bracket.fact (6,0,5) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,1,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,2,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,2,5,6⟩, Bracket.fact (7,0,5) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0062 : List SFact := (applyTrace initialX0062 deductionsX0062).getD []

theorem traceX0062_checked : applyTrace initialX0062 deductionsX0062 = some signsX0062 := by
  decide +kernel

def assumptionsX0061 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true]

def initialX0061 : List SFact := assumptionsX0061 ++ startingSigns .rightLeft true

def deductionsX0061 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,3,6,7⟩, Bracket.fact (4,2,7) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
   (⟨6,0,3,4,8⟩, Bracket.fact (6,0,8) true),
   (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) false),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,1,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,2,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨6,2,5,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true),
   (⟨7,0,3,4,8⟩, Bracket.fact (7,0,8) true),
   (⟨7,2,3,4,8⟩, Bracket.fact (7,2,8) true),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0061 : List SFact := (applyTrace initialX0061 deductionsX0061).getD []

theorem traceX0061_checked : applyTrace initialX0061 deductionsX0061 = some signsX0061 := by
  decide +kernel

def assumptionsX0064 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0064 : List SFact := assumptionsX0064 ++ startingSigns .rightLeft true

def deductionsX0064 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,1,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,2,4,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0064 : List SFact := (applyTrace initialX0064 deductionsX0064).getD []

theorem traceX0064_checked : applyTrace initialX0064 deductionsX0064 = some signsX0064 := by
  decide +kernel

def assumptionsX0063 : List SFact := [Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (1,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true]

def initialX0063 : List SFact := assumptionsX0063 ++ startingSigns .rightLeft true

def deductionsX0063 : List (Plucker × SFact) :=
  [(⟨2,0,4,1,6⟩, Bracket.fact (2,4,6) true),
   (⟨2,0,5,1,6⟩, Bracket.fact (2,5,6) true),
   (⟨3,0,2,4,8⟩, Bracket.fact (3,0,8) false),
   (⟨3,0,2,1,9⟩, Bracket.fact (3,0,9) false),
   (⟨3,0,4,8,9⟩, Bracket.fact (3,8,9) true),
   (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true),
   (⟨3,0,5,1,7⟩, Bracket.fact (3,5,7) true),
   (⟨4,0,3,5,8⟩, Bracket.fact (4,0,8) true),
   (⟨4,0,3,1,9⟩, Bracket.fact (4,0,9) false),
   (⟨4,0,5,8,9⟩, Bracket.fact (4,8,9) false),
   (⟨4,2,3,5,8⟩, Bracket.fact (4,2,8) true),
   (⟨4,2,3,1,9⟩, Bracket.fact (4,2,9) false),
   (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
   (⟨4,3,5,7,8⟩, Bracket.fact (4,7,8) true),
   (⟨5,0,3,4,8⟩, Bracket.fact (5,0,8) true),
   (⟨5,0,3,1,9⟩, Bracket.fact (5,0,9) false),
   (⟨5,0,4,8,9⟩, Bracket.fact (5,8,9) false),
   (⟨5,2,3,4,8⟩, Bracket.fact (5,2,8) true),
   (⟨5,2,3,1,9⟩, Bracket.fact (5,2,9) false),
   (⟨5,2,4,6,8⟩, Bracket.fact (5,6,8) true),
   (⟨5,2,1,6,9⟩, Bracket.fact (5,6,9) false),
   (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
   (⟨5,3,1,7,9⟩, Bracket.fact (5,7,9) false),
   (⟨1,0,2,3,8⟩, Bracket.fact (1,2,8) true),
   (⟨1,0,2,3,9⟩, Bracket.fact (1,2,9) true),
   (⟨1,0,2,4,6⟩, Bracket.fact (1,4,6) false),
   (⟨1,0,3,4,7⟩, Bracket.fact (1,4,7) false),
   (⟨1,0,4,8,9⟩, Bracket.fact (1,8,9) true),
   (⟨6,2,3,4,8⟩, Bracket.fact (6,2,8) true),
   (⟨6,2,3,1,9⟩, Bracket.fact (6,2,9) true),
   (⟨6,2,3,7,8⟩, Bracket.fact (6,7,8) true),
   (⟨6,2,3,7,9⟩, Bracket.fact (6,7,9) true),
   (⟨6,2,4,5,9⟩, Bracket.fact (6,4,9) true),
   (⟨6,2,4,8,9⟩, Bracket.fact (6,8,9) true),
   (⟨7,3,4,5,9⟩, Bracket.fact (7,4,9) true),
   (⟨7,3,4,8,9⟩, Bracket.fact (7,8,9) true),
   (⟨8,0,3,1,9⟩, Bracket.fact (8,0,9) false),
   (⟨8,2,3,1,9⟩, Bracket.fact (8,2,9) false)]

def signsX0063 : List SFact := (applyTrace initialX0063 deductionsX0063).getD []

theorem traceX0063_checked : applyTrace initialX0063 deductionsX0063 = some signsX0063 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
