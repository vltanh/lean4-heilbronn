module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Caps

/-! Orientation row `rmmppmpmmpmm` of the six-contact IIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (vertices physical triangleTests_sound)
open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (triangleCost quadCost)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X


namespace rmmppmpmmpmm

def assumptions : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,6) false, Bracket.fact (3,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false]

def starting : List SFact := assumptions ++ startingSigns

def steps0 : List (Plucker × SFact) :=
  [(⟨0,2,5,6,7⟩, Bracket.fact (0,5,6) false), (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false), (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false),
    (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false), (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false), (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false),
    (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false), (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true), (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true),
    (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) true), (⟨5,0,2,3,6⟩, Bracket.fact (5,2,6) true),
    (⟨5,0,3,7,8⟩, Bracket.fact (5,7,8) true), (⟨5,0,3,7,9⟩, Bracket.fact (5,7,9) true),
    (⟨6,0,2,3,7⟩, Bracket.fact (6,2,7) false), (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
    (⟨6,0,2,4,8⟩, Bracket.fact (6,0,8) true), (⟨6,0,2,4,9⟩, Bracket.fact (6,0,9) true),
    (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) true), (⟨6,0,4,7,9⟩, Bracket.fact (6,7,9) true),
    (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true), (⟨7,0,2,4,8⟩, Bracket.fact (7,0,8) true),
    (⟨7,0,2,4,9⟩, Bracket.fact (7,0,9) true), (⟨8,0,2,5,9⟩, Bracket.fact (8,5,9) true),
    (⟨8,0,2,1,9⟩, Bracket.fact (8,1,9) true)]

def signs1 : List SFact :=
  [Bracket.fact (8,1,9) true, Bracket.fact (8,5,9) true, Bracket.fact (7,0,9) true, Bracket.fact (7,0,8) true,
    Bracket.fact (7,0,4) true, Bracket.fact (6,7,9) true, Bracket.fact (6,7,8) true, Bracket.fact (6,0,9) true,
    Bracket.fact (6,0,8) true, Bracket.fact (6,0,4) true, Bracket.fact (6,2,7) false, Bracket.fact (5,7,9) true,
    Bracket.fact (5,7,8) true, Bracket.fact (5,2,6) true, Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,8) false,
    Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false,
    Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false] ++ starting

theorem steps0_checked : applyTrace starting steps0 = some signs1 := by
  decide +kernel


def facts : List SFact :=
  [Bracket.fact (8,1,9) true, Bracket.fact (8,5,9) true, Bracket.fact (7,0,9) true, Bracket.fact (7,0,8) true,
    Bracket.fact (7,0,4) true, Bracket.fact (6,7,9) true, Bracket.fact (6,7,8) true, Bracket.fact (6,0,9) true,
    Bracket.fact (6,0,8) true, Bracket.fact (6,0,4) true, Bracket.fact (6,2,7) false, Bracket.fact (5,7,9) true,
    Bracket.fact (5,7,8) true, Bracket.fact (5,2,6) true, Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,8) false,
    Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false,
    Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (7,8,9) false,
    Bracket.fact (6,8,9) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) false,
    Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,6) false, Bracket.fact (3,5,7) true,
    Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true,
    Bracket.fact (0,2,5) true, Bracket.fact (0,2,1) true, Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true,
    Bracket.fact (0,3,1) true, Bracket.fact (0,4,5) true, Bracket.fact (0,4,1) true, Bracket.fact (0,5,1) true,
    Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true, Bracket.fact (2,3,1) true, Bracket.fact (2,4,5) true,
    Bracket.fact (2,4,1) true, Bracket.fact (2,5,1) true, Bracket.fact (3,4,5) true, Bracket.fact (3,4,1) true,
    Bracket.fact (3,5,1) true, Bracket.fact (4,5,1) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) true,
    Bracket.fact (0,1,6) false, Bracket.fact (2,3,6) true, Bracket.fact (2,1,6) false, Bracket.fact (3,1,6) false,
    Bracket.fact (4,5,6) true, Bracket.fact (4,1,6) true, Bracket.fact (5,1,6) true, Bracket.fact (0,2,7) true,
    Bracket.fact (0,3,7) true, Bracket.fact (0,1,7) false, Bracket.fact (2,3,7) true, Bracket.fact (2,1,7) false,
    Bracket.fact (3,1,7) false, Bracket.fact (4,5,7) true, Bracket.fact (4,1,7) true, Bracket.fact (5,1,7) true,
    Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true, Bracket.fact (0,1,8) false, Bracket.fact (2,3,8) true,
    Bracket.fact (2,1,8) false, Bracket.fact (3,1,8) false, Bracket.fact (4,5,8) true, Bracket.fact (4,1,8) true,
    Bracket.fact (5,1,8) true, Bracket.fact (0,2,9) true, Bracket.fact (0,3,9) true, Bracket.fact (0,1,9) false,
    Bracket.fact (2,3,9) true, Bracket.fact (2,1,9) false, Bracket.fact (3,1,9) false, Bracket.fact (4,5,9) true,
    Bracket.fact (4,1,9) true, Bracket.fact (5,1,9) true, Bracket.fact (3,4,6) true, Bracket.fact (2,4,6) true,
    Bracket.fact (3,4,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,4,8) false, Bracket.fact (0,5,8) false,
    Bracket.fact (2,4,8) false, Bracket.fact (2,5,8) false, Bracket.fact (3,4,8) false, Bracket.fact (3,5,8) false,
    Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false, Bracket.fact (2,4,9) false, Bracket.fact (2,5,9) false,
    Bracket.fact (3,4,9) false, Bracket.fact (3,5,9) false, Bracket.fact (1,6,7) false, Bracket.fact (4,8,9) false,
    Bracket.fact (3,8,9) true, Bracket.fact (2,8,9) true]

theorem facts_checked : signs1 = facts := by decide +kernel

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 steps0_checked
  exact facts_checked ▸ hs1

end rmmppmpmmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
