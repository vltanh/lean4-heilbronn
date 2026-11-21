module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rppm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppm

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) false]

def starting : List SFact := assumptions ++ startingSigns

def initialStep0 : List (Plucker × SFact) :=
  [(⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false),
    (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) false),
    (⟨0,2,5,6,7⟩, Bracket.fact (0,5,6) false),
    (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false),
    (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false),
    (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨4,2,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,4,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false),
    (⟨8,0,2,5,9⟩, Bracket.fact (8,5,9) true),
    (⟨8,0,2,1,9⟩, Bracket.fact (8,1,9) true),
    (⟨8,0,2,6,9⟩, Bracket.fact (8,0,6) true),
    (⟨8,0,2,7,9⟩, Bracket.fact (8,7,9) true),
    (⟨8,0,3,5,6⟩, Bracket.fact (8,5,6) true),
    (⟨8,0,3,1,6⟩, Bracket.fact (8,1,6) true),
    (⟨8,0,3,6,7⟩, Bracket.fact (8,6,7) false),
    (⟨9,0,2,6,8⟩, Bracket.fact (9,0,6) true),
    (⟨9,0,3,5,6⟩, Bracket.fact (9,5,6) true),
    (⟨9,0,3,1,6⟩, Bracket.fact (9,1,6) true),
    (⟨9,0,3,6,7⟩, Bracket.fact (9,6,7) false)]

def initialStep0Signs : List SFact := (applyTrace starting initialStep0).getD []

theorem initialStep0_checked : applyTrace starting initialStep0 = some initialStep0Signs := by
  decide +kernel

def derived : List SFact := initialStep0Signs

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) derived := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 initialStep0_checked
  exact hs1

/-- Inside the actual triangle `ABR`, the two named points violate its area cap. -/
theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hbox := p.initialBox_holds
  have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((91616701979/159355000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hl := p.two_cost 0 2 8 6 9 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 2) (c := 8) (x := 9) hs (by decide +kernel))
  change sarea (V 0) (V 2) (V 8) ≤
    (((91616701979/159355000000) : ℚ) : ℝ) at hu
  norm_num at hu
  linarith only [hl,hu]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppm
