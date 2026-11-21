module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignReplay

/-! Literal branch paths and determinant deductions. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pathTULpmpmpp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) true]

def stepsTULpmpmpp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,7,8⟩ (Bracket.fact (1,3,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,6,8⟩ (Bracket.fact (3,6,8) false),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,1,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,6,8) false),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false)]

def tableTULpmpmpp : List SFact := conclusions (initial 4 ++ pathTULpmpmpp) stepsTULpmpmpp

theorem traceTULpmpmpp_checked : replay (boundsList 4) (initial 4 ++ pathTULpmpmpp) stepsTULpmpmpp = some tableTULpmpmpp := by decide +kernel

def pathTULpmpp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) false,Bracket.fact (0,5,8) true,Bracket.fact (0,6,8) true]

def stepsTULpmpp : List Step :=
  [.plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,6,7) false),
   .plucker ⟨0,1,5,8,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,6,8,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨0,2,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,1,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,3,8) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,3,8) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false)]

def tableTULpmpp : List SFact := conclusions (initial 4 ++ pathTULpmpp) stepsTULpmpp

theorem traceTULpmpp_checked : replay (boundsList 4) (initial 4 ++ pathTULpmpp) stepsTULpmpp = some tableTULpmpp := by decide +kernel

def pathTULppmmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) false]

def stepsTULppmmm : List Step :=
  [.capacity ⟨(0,1,9),[6],5,Bracket.fact (9,0,5) true⟩ false (3239749/6167600),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,4,6) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,4,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,1,3,7,8⟩ (Bracket.fact (4,7,8) false),
   .plucker ⟨4,1,3,8,9⟩ (Bracket.fact (4,8,9) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,0,2,3,5⟩ (Bracket.fact (8,3,5) false)]

def tableTULppmmm : List SFact := conclusions (initial 4 ++ pathTULppmmm) stepsTULppmmm

theorem traceTULppmmm_checked : replay (boundsList 4) (initial 4 ++ pathTULppmmm) stepsTULppmmm = some tableTULppmmm := by decide +kernel

def pathTULppmmpmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) false]

def stepsTULppmmpmm : List Step :=
  [.plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨1,0,4,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨2,0,4,8,9⟩ (Bracket.fact (2,4,8) true),
   .plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true),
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
   .plucker ⟨8,0,2,3,5⟩ (Bracket.fact (8,3,5) false),
   .plucker ⟨8,0,2,3,9⟩ (Bracket.fact (8,3,9) true)]

def tableTULppmmpmm : List SFact := conclusions (initial 4 ++ pathTULppmmpmm) stepsTULppmmpmm

theorem traceTULppmmpmm_checked : replay (boundsList 4) (initial 4 ++ pathTULppmmpmm) stepsTULppmmpmm = some tableTULppmmpmm := by decide +kernel

def pathTULppmmpmpmmm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) false]

def stepsTULppmmpmpmmm : List Step :=
  [.plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,4,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
   .plucker ⟨3,0,4,7,9⟩ (Bracket.fact (3,7,9) true),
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
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,2,8) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,1,3,5⟩ (Bracket.fact (8,3,5) false)]

def tableTULppmmpmpmmm : List SFact := conclusions (initial 4 ++ pathTULppmmpmpmmm) stepsTULppmmpmpmmm

theorem traceTULppmmpmpmmm_checked : replay (boundsList 4) (initial 4 ++ pathTULppmmpmpmmm) stepsTULppmmpmpmmm = some tableTULppmmpmpmmm := by decide +kernel

def pathTULppmmpmpmmpm : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) false]

def stepsTULppmmpmpmmpm : List Step :=
  [.plucker ⟨0,1,3,4,5⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨0,1,3,5,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,3,8) true),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) true),
   .plucker ⟨1,0,3,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨1,0,4,7,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,7,8) true),
   .plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,7,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,8⟩ (Bracket.fact (3,5,8) false),
   .plucker ⟨3,0,1,7,8⟩ (Bracket.fact (3,7,8) true),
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

def tableTULppmmpmpmmpm : List SFact := conclusions (initial 4 ++ pathTULppmmpmpmmpm) stepsTULppmmpmpmmpm

theorem traceTULppmmpmpmmpm_checked : replay (boundsList 4) (initial 4 ++ pathTULppmmpmpmmpm) stepsTULppmmpmpmmpm = some tableTULppmmpmpmmpm := by decide +kernel

def pathTULppmmpmpmmpp : List SFact := [Bracket.fact (2,5,6) true,Bracket.fact (0,5,7) true,Bracket.fact (0,6,7) false,Bracket.fact (0,6,8) false,Bracket.fact (0,6,9) true,Bracket.fact (1,7,8) false,Bracket.fact (2,8,9) true,Bracket.fact (3,8,9) false,Bracket.fact (1,3,8) false,Bracket.fact (2,4,8) true,Bracket.fact (0,3,5) true]

def stepsTULppmmpmpmmpp : List Step :=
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
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,7,9) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) false),
   .plucker ⟨8,0,2,5,9⟩ (Bracket.fact (8,5,9) false),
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

def tableTULppmmpmpmmpp : List SFact := conclusions (initial 4 ++ pathTULppmmpmpmmpp) stepsTULppmmpmpmmpp

theorem traceTULppmmpmpmmpp_checked : replay (boundsList 4) (initial 4 ++ pathTULppmmpmpmmpp) stepsTULppmmpmpmmpp = some tableTULppmmpmpmmpp := by decide +kernel


end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
