module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTULmpmmpmpmmpmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) true,Bracket.fact (0,4,8) true]

def stepsTULmpmmpmpmmpmpp : List Step :=
  [.capacity ⟨(0,1,4),[6,8],5,Bracket.fact (4,0,5) true⟩ false (72039/90700),
   .plucker ⟨0,1,3,4,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,4,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,5,8⟩ (Bracket.fact (4,5,8) false),
   .plucker ⟨4,0,1,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,1,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableTULmpmmpmpmmpmpp : List SFact := conclusions (initial 4 ++ pathTULmpmmpmpmmpmpp) stepsTULmpmmpmpmmpmpp

theorem traceTULmpmmpmpmmpmpp_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmpmmpmpp) stepsTULmpmmpmpmmpmpp = some tableTULmpmmpmpmmpmpp := by decide +kernel

def pathTULmpmmpmpmmpp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) true]

def stepsTULmpmmpmpmmpp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .capacity ⟨(0,3,6),[5],8,Bracket.fact (3,6,8) false⟩ true (101661/147500),
   .mesh (0,1,3,8,6,5) true,
   .mesh (0,3,1,8,5,6) false,
   .mesh (1,0,3,5,6,8) false,
   .mesh (1,3,0,5,8,6) true,
   .mesh (3,0,1,6,5,8) true,
   .mesh (3,1,0,6,8,5) false,
   .mesh (0,3,9,8,5,6) false,
   .mesh (0,9,3,8,6,5) true,
   .mesh (3,0,9,6,5,8) true,
   .mesh (3,9,0,6,8,5) false,
   .mesh (9,0,3,5,6,8) false,
   .mesh (9,3,0,5,8,6) true]

def tableTULmpmmpmpmmpp : List SFact := conclusions (initial 4 ++ pathTULmpmmpmpmmpp) stepsTULmpmmpmpmmpp

theorem traceTULmpmmpmpmmpp_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmpmmpp) stepsTULmpmmpmpmmpp = some tableTULmpmmpmpmmpp := by decide +kernel

def pathTULmpmmpmpmpm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) true,Bracket.fact (2,4,8) false]

def stepsTULmpmmpmpmpm : List Step :=
  [.plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,1,2,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨4,0,1,2,8⟩ (Bracket.fact (4,0,8) true),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableTULmpmmpmpmpm : List SFact := conclusions (initial 4 ++ pathTULmpmmpmpmpm) stepsTULmpmmpmpmpm

theorem traceTULmpmmpmpmpm_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmpmpm) stepsTULmpmmpmpmpm = some tableTULmpmmpmpmpm := by decide +kernel

def pathTULmpmmpmpmppm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) true,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false]

def stepsTULmpmmpmpmppm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false)]

def tableTULmpmmpmpmppm : List SFact := conclusions (initial 4 ++ pathTULmpmmpmpmppm) stepsTULmpmmpmpmppm

theorem traceTULmpmmpmpmppm_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmpmppm) stepsTULmpmmpmpmppm = some tableTULmpmmpmpmppm := by decide +kernel

def pathTULmpmmpmpmppp : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) true,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) true]

def stepsTULmpmmpmpmppp : List Step :=
  [.plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,1,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,3,9,8,5,6) false,
   .mesh (0,9,3,8,6,5) true,
   .mesh (3,0,9,6,5,8) true,
   .mesh (3,9,0,6,8,5) false,
   .mesh (9,0,3,5,6,8) false,
   .mesh (9,3,0,5,8,6) true]

def tableTULmpmmpmpmppp : List SFact := conclusions (initial 4 ++ pathTULmpmmpmpmppp) stepsTULmpmmpmpmppp

theorem traceTULmpmmpmpmppp_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmpmppp) stepsTULmpmmpmpmppp = some tableTULmpmmpmpmppp := by decide +kernel

def pathTULmpmmpmppm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (2,4,8) false]

def stepsTULmpmmpmppm : List Step :=
  [.plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,1,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,6,8,9⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,1,2,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨4,0,1,2,8⟩ (Bracket.fact (4,0,8) true),
   .plucker ⟨4,0,2,5,8⟩ (Bracket.fact (4,5,8) true),
   .plucker ⟨4,0,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨5,0,4,8,9⟩ (Bracket.fact (5,8,9) true),
   .plucker ⟨5,1,2,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false)]

def tableTULmpmmpmppm : List SFact := conclusions (initial 4 ++ pathTULmpmmpmppm) stepsTULmpmmpmppm

theorem traceTULmpmmpmppm_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmppm) stepsTULmpmmpmppm = some tableTULmpmmpmppm := by decide +kernel

def pathTULmpmmpmpppmm : List SFact := [Bracket.fact (2,5,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) true,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,6) false]

def stepsTULmpmmpmpppmm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,6,8⟩ (Bracket.fact (0,4,8) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,8,9⟩ (Bracket.fact (3,1,8) false),
   .plucker ⟨3,0,2,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨3,0,6,8,9⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,0,2,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
   .mesh (0,2,4,8,5,6) false,
   .mesh (0,4,2,8,6,5) true,
   .mesh (2,0,4,6,5,8) true,
   .mesh (2,4,0,6,8,5) false,
   .mesh (4,0,2,5,6,8) false,
   .mesh (4,2,0,5,8,6) true]

def tableTULmpmmpmpppmm : List SFact := conclusions (initial 4 ++ pathTULmpmmpmpppmm) stepsTULmpmmpmpppmm

theorem traceTULmpmmpmpppmm_checked : replay (boundsList 4) (initial 4 ++ pathTULmpmmpmpppmm) stepsTULmpmmpmpppmm = some tableTULmpmmpmpppmm := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
