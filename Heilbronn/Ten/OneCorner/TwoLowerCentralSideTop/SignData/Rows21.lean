module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathUTLppmmpmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) false]

def stepsUTLppmmpmm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,2,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,4,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,3,9) true)]

def tableUTLppmmpmm : List SFact := conclusions (initial 3 ++ pathUTLppmmpmm) stepsUTLppmmpmm

theorem traceUTLppmmpmm_checked : replay (boundsList 3) (initial 3 ++ pathUTLppmmpmm) stepsUTLppmmpmm = some tableUTLppmmpmm := by decide +kernel

def pathUTLppmmpmpmmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false]

def stepsUTLppmmpmpmmm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLppmmpmpmmm : List SFact := conclusions (initial 3 ++ pathUTLppmmpmpmmm) stepsUTLppmmpmpmmm

theorem traceUTLppmmpmpmmm_checked : replay (boundsList 3) (initial 3 ++ pathUTLppmmpmpmmm) stepsUTLppmmpmpmmm = some tableUTLppmmpmpmmm := by decide +kernel

def pathUTLppmmpmpmmpmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false]

def stepsUTLppmmpmpmmpmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLppmmpmpmmpmm : List SFact := conclusions (initial 3 ++ pathUTLppmmpmpmmpmm) stepsUTLppmmpmpmmpmm

theorem traceUTLppmmpmpmmpmm_checked : replay (boundsList 3) (initial 3 ++ pathUTLppmmpmpmmpmm) stepsUTLppmmpmpmmpmm = some tableUTLppmmpmpmmpmm := by decide +kernel

def pathUTLppmmpmpmmpmp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true]

def stepsUTLppmmpmpmmpmp : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLppmmpmpmmpmp : List SFact := conclusions (initial 3 ++ pathUTLppmmpmpmmpmp) stepsUTLppmmpmpmmpmp

theorem traceUTLppmmpmpmmpmp_checked : replay (boundsList 3) (initial 3 ++ pathUTLppmmpmpmmpmp) stepsUTLppmmpmpmmpmp = some tableUTLppmmpmpmmpmp := by decide +kernel

def pathUTLppmmpmpmmpp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (0,3,5) true]

def stepsUTLppmmpmpmmpp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,7,8) true),
   .plucker ⟨1,0,3,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true),
   .mesh (0,1,3,7,6,5) true,
   .mesh (0,3,1,7,5,6) false,
   .mesh (1,0,3,5,6,7) false,
   .mesh (1,3,0,5,7,6) true,
   .mesh (3,0,1,6,5,7) true,
   .mesh (3,1,0,6,7,5) false,
   .mesh (0,3,9,7,5,6) false,
   .mesh (0,9,3,7,6,5) true,
   .mesh (3,0,9,6,5,7) true,
   .mesh (3,9,0,6,7,5) false,
   .mesh (9,0,3,5,6,7) false,
   .mesh (9,3,0,5,7,6) true]

def tableUTLppmmpmpmmpp : List SFact := conclusions (initial 3 ++ pathUTLppmmpmpmmpp) stepsUTLppmmpmpmmpp

theorem traceUTLppmmpmpmmpp_checked : replay (boundsList 3) (initial 3 ++ pathUTLppmmpmpmmpp) stepsUTLppmmpmpmmpp = some tableUTLppmmpmpmmpp := by decide +kernel

def pathUTLppmmpmpmp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) false,Bracket.fact (1,3,7) true]

def stepsUTLppmmpmpmp : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,1,2,7⟩ (Bracket.fact (3,0,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,1,2,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLppmmpmpmp : List SFact := conclusions (initial 3 ++ pathUTLppmmpmpmp) stepsUTLppmmpmpmp

theorem traceUTLppmmpmpmp_checked : replay (boundsList 3) (initial 3 ++ pathUTLppmmpmpmp) stepsUTLppmmpmpmp = some tableUTLppmmpmpmp := by decide +kernel

def pathUTLppmmpmppm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (2,7,8) false,Bracket.fact (2,7,9) true,Bracket.fact (3,7,9) true,Bracket.fact (2,4,7) false]

def stepsUTLppmmpmppm : List Step :=
  [.plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,4,7,8⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,8,9) true),
   .plucker ⟨3,0,2,7,9⟩ (Bracket.fact (3,0,7) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) false),
   .plucker ⟨3,0,4,8,9⟩ (Bracket.fact (3,8,9) true),
   .plucker ⟨3,0,6,7,9⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,7,9⟩ (Bracket.fact (3,1,7) false),
   .plucker ⟨3,1,4,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,7,9) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableUTLppmmpmppm : List SFact := conclusions (initial 3 ++ pathUTLppmmpmppm) stepsUTLppmmpmppm

theorem traceUTLppmmpmppm_checked : replay (boundsList 3) (initial 3 ++ pathUTLppmmpmppm) stepsUTLppmmpmppm = some tableUTLppmmpmppm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
