module

public import Heilbronn.Ten.EightBoundary.Tables.ThreeFive
public import Heilbronn.Ten.EightBoundary.Tables.Geometry
public import Heilbronn.Ten.EightBoundary.TriangleCaps
public import Heilbronn.Ten.EightBoundary.ThreeFivePlacement
public import Heilbronn.Common.SignTable

/-!
# Geometry of the ten three-five rows

The base signs of Section 1 of `n10/hand/N8_THREE_FIVE.md` and the
row signs give all directed clearances, occupancies and diagonal
separations in the ten polynomial contradictions.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables.ThreeFive

open Cover (SFact)
open Cert Cert.Expr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def Holds (Q : Fin 10 → Point) (fact : SFact) : Prop :=
  fact.Holds fun i => Q (Fin.ofNat 10 i)

abbrev SignsHold (Q : Fin 10 → Point) (facts : List SFact) : Prop :=
  Cover.AllHold (Holds Q) facts

/-- The base sign catalogue of Section 1, in increasing triangle order. -/
def baseSigns : List SFact := [
  ((0, 1, 2), true),
  ((0, 1, 3), true),
  ((0, 1, 4), true),
  ((0, 1, 5), true),
  ((0, 1, 6), true),
  ((0, 1, 7), true),
  ((0, 1, 8), true),
  ((0, 1, 9), true),
  ((0, 2, 3), true),
  ((0, 2, 4), true),
  ((0, 2, 5), true),
  ((0, 2, 6), true),
  ((0, 2, 7), true),
  ((0, 2, 8), true),
  ((0, 2, 9), true),
  ((0, 3, 4), true),
  ((0, 3, 5), true),
  ((0, 3, 6), true),
  ((0, 3, 7), true),
  ((0, 3, 8), true),
  ((0, 3, 9), true),
  ((0, 4, 5), true),
  ((0, 4, 6), true),
  ((0, 4, 7), true),
  ((0, 4, 8), true),
  ((0, 4, 9), true),
  ((0, 5, 6), true),
  ((0, 5, 7), true),
  ((0, 5, 8), true),
  ((0, 5, 9), false),
  ((0, 6, 7), true),
  ((0, 6, 9), false),
  ((0, 7, 8), false),
  ((0, 7, 9), false),
  ((0, 8, 9), false),
  ((1, 2, 3), true),
  ((1, 2, 4), true),
  ((1, 2, 5), true),
  ((1, 2, 6), true),
  ((1, 2, 7), true),
  ((1, 2, 8), true),
  ((1, 2, 9), true),
  ((1, 3, 4), true),
  ((1, 3, 5), true),
  ((1, 3, 6), true),
  ((1, 3, 7), true),
  ((1, 3, 8), true),
  ((1, 3, 9), true),
  ((1, 4, 5), true),
  ((1, 4, 6), true),
  ((1, 4, 7), true),
  ((1, 4, 8), true),
  ((1, 4, 9), true),
  ((1, 5, 6), true),
  ((1, 5, 7), true),
  ((1, 5, 8), true),
  ((1, 6, 7), true),
  ((1, 6, 9), false),
  ((1, 7, 9), false),
  ((1, 8, 9), false),
  ((2, 3, 4), true),
  ((2, 3, 5), true),
  ((2, 3, 6), true),
  ((2, 3, 7), true),
  ((2, 3, 8), true),
  ((2, 3, 9), true),
  ((2, 4, 5), true),
  ((2, 4, 6), true),
  ((2, 4, 7), true),
  ((2, 4, 8), true),
  ((2, 4, 9), true),
  ((2, 5, 6), true),
  ((2, 5, 7), true),
  ((2, 5, 8), true),
  ((2, 6, 7), true),
  ((2, 7, 9), false),
  ((2, 8, 9), false),
  ((3, 4, 5), true),
  ((3, 4, 6), true),
  ((3, 4, 7), true),
  ((3, 4, 8), true),
  ((3, 4, 9), true),
  ((3, 5, 6), true),
  ((3, 5, 7), true),
  ((3, 5, 8), true),
  ((3, 6, 7), true),
  ((3, 6, 8), true),
  ((3, 8, 9), false),
  ((4, 5, 6), true),
  ((4, 5, 7), true),
  ((4, 5, 8), true),
  ((4, 5, 9), true),
  ((4, 6, 7), true),
  ((4, 6, 8), true),
  ((4, 7, 8), true),
  ((4, 8, 9), false),
  ((5, 6, 7), true),
  ((5, 6, 8), true),
  ((5, 6, 9), true),
  ((5, 7, 8), true),
  ((5, 7, 9), true),
  ((5, 8, 9), true),
  ((6, 7, 8), true),
  ((6, 7, 9), true),
  ((6, 8, 9), true),
  ((7, 8, 9), true)]

private def splitTriples : Fin 8 → ℕ × ℕ × ℕ := ![(1, 7, 8), (3, 7, 8), (4, 7, 9), (0, 6, 8), (1, 6, 8), (2, 7, 8), (2, 5, 9), (1, 5, 9)]

private def branches : Fin 10 → List (Fin 8 × Bool) := ![
  [(0, true)],
  [(0, false), (1, false)],
  [(2, true), (0, false), (1, true)],
  [(2, false), (0, false), (1, true), (3, true)],
  [(2, false), (0, false), (1, true), (3, false), (4, false), (5, true)],
  [(2, false), (0, false), (1, true), (3, false), (4, false), (5, false), (6, true)],
  [(2, false), (0, false), (1, true), (3, false), (4, false), (5, false), (6, false)],
  [(2, false), (0, false), (1, true), (3, false), (4, true), (6, false)],
  [(2, false), (0, false), (1, true), (3, false), (4, true), (6, true), (7, true)],
  [(2, false), (0, false), (1, true), (3, false), (4, true), (6, true), (7, false)]]

private def rowSigns (row : Fin 10) : List SFact :=
  (branches row).map fun (i, s) => (splitTriples i, s)

private theorem branch_cover :
    ∀ w : Fin 8 → Bool, ∃ row : Fin 10, ∀ f ∈ branches row, w f.1 = f.2 := by
  intro w
  cases hw0 : w 0
  case false =>
    cases hw1 : w 1
    case false =>
      refine ⟨1, ?_⟩
      intro f hf
      simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> assumption
    case true =>
      cases hw2 : w 2
      case false =>
        cases hw3 : w 3
        case false =>
          cases hw4 : w 4
          case false =>
            cases hw5 : w 5
            case false =>
              cases hw6 : w 6
              case false =>
                refine ⟨6, ?_⟩
                intro f hf
                simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
              case true =>
                refine ⟨5, ?_⟩
                intro f hf
                simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            case true =>
              refine ⟨4, ?_⟩
              intro f hf
              simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          case true =>
            cases hw6 : w 6
            case false =>
              refine ⟨7, ?_⟩
              intro f hf
              simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            case true =>
              cases hw7 : w 7
              case false =>
                refine ⟨9, ?_⟩
                intro f hf
                simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
              case true =>
                refine ⟨8, ?_⟩
                intro f hf
                simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        case true =>
          refine ⟨3, ?_⟩
          intro f hf
          simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> assumption
      case true =>
        refine ⟨2, ?_⟩
        intro f hf
        simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> assumption
  case true =>
    refine ⟨0, ?_⟩
    intro f hf
    simp only [branches, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl; assumption

section Rows

variable {a b c d e f g h : ℝ} {O P : Point}
local notation "Q" => eightConfig a b c d e f g h O P
local notation "z" => unitCoordinates (literalCoordinates a b c d e f g h O P)

variable (hA : EightAnchors a b c d e f g h)
  (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
  (hO : O ∈ unitSquare) (hP : P ∈ unitSquare)

include hA hmin hO hP

private theorem excludeRow1
    (hs : SignsHold Q (baseSigns ++ rowSigns (0 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row1_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors1, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 7) (k := 8)
      (by apply min_sub hmin _ ![0, 1, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 1, 8), true) (by decide), hs ((1, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 0) (j := 4) (l := 5) (k := 9)
      (by apply min_sub hmin _ ![0, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 5) (Q 9) < 0 := hs ((0, 5, 9), false) (by decide); change 0 < sarea (Q 5) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 4, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((0, 4, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((1, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((2, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((0, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 8, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 8, 9), false) (by decide)).le

private theorem excludeRow2
    (hs : SignsHold Q (baseSigns ++ rowSigns (1 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row2_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors2, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 3) (j := 4) (l := 7) (k := 8)
      (by apply min_sub hmin _ ![3, 4, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((3, 4, 8), true) (by decide), hs ((4, 7, 8), true) (by decide), by have hs' : sarea (Q 3) (Q 7) (Q 8) < 0 := hs ((3, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 3) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 22 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 24 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 3) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 3, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((3, 6, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((4, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((7, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 8, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((3, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 8, 9), false) (by decide)).le

private theorem excludeRow3
    (hs : SignsHold Q (baseSigns ++ rowSigns (2 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (_hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row3_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors3, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangle_occupancyFactor_two_nonneg (i := 0) (j := 4) (l := 7) (k := 8) (m := 9)
      (by apply min_sub hmin _ ![0, 4, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 4, 8), true) (by decide), hs ((4, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((0, 4, 9), true) (by decide), hs ((4, 7, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 9) < 0 := hs ((0, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 13 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 24 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 7, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((7, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 8, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 8, 9), false) (by decide)).le

private theorem excludeRow4
    (hs : SignsHold Q (baseSigns ++ rowSigns (3 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row4_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors4, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact quad_occupancyFactor_one_nonneg (i := 0) (j := 3) (l := 4) (m := 7) (k := 8)
      (by apply min_sub hmin _ ![0, 3, 4, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 3, 8), true) (by decide), hs ((3, 4, 8), true) (by decide), hs ((4, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 0) (j := 6) (l := 7) (k := 8)
      (by apply min_sub hmin _ ![0, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hmin _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((4, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), hs ((6, 7, 9), true) (by decide), by have hs' : sarea (Q 4) (Q 7) (Q 9) < 0 := hs ((4, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 4) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 13 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 24 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 33 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 3) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 3, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 6, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((3, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 6), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((0, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 7, 9), false) (by decide)).le

private theorem excludeRow5
    (hs : SignsHold Q (baseSigns ++ rowSigns (4 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row5_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors5, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 8)
      (by apply min_sub hmin _ ![1, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 5, 8), true) (by decide), hs ((5, 6, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 6) (Q 8) < 0 := hs ((1, 6, 8), false) (by decide); change 0 < sarea (Q 6) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hmin _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((4, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), hs ((6, 7, 9), true) (by decide), by have hs' : sarea (Q 4) (Q 7) (Q 9) < 0 := hs ((4, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 4) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 24 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 33 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · apply spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 4) (c₀ := 5) (d₀ := 7) (i := 4) (j := 7) true (29 / 5)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spread_bd (A := Q 0) (B := Q 4) (C := Q 5) (D := Q 7) (O := O) (P := P) ⟨hs ((0, 4, 5), true) (by decide), hs ((4, 5, 7), true) (by decide), by have hs' : 0 < sarea (Q 0) (Q 5) (Q 7) := hs ((0, 5, 7), true) (by decide); change 0 < sarea (Q 5) (Q 7) (Q 0); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 0) (Q 4) (Q 7) := hs ((0, 4, 7), true) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 4); unfold sarea at hs' ⊢; linarith only [hs']⟩
        ⟨hs ((0, 4, 8), true) (by decide), hs ((4, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((0, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 9) < 0 := hs ((0, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
      (mul_neg_of_pos_of_neg (hs ((4, 7, 8), true) (by decide)) (hs ((4, 7, 9), false) (by decide))) (mul_neg_of_pos_of_neg (hs ((0, 5, 8), true) (by decide)) (hs ((0, 5, 9), false) (by decide))) (by apply min_sub hmin _ ![0, 4, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((2, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 8, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 6, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 7, 9), false) (by decide)).le

private theorem excludeRow6
    (hs : SignsHold Q (baseSigns ++ rowSigns (5 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row6_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors6, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact quad_occupancyFactor_two_nonneg (i := 1) (j := 2) (l := 5) (m := 6) (k := 8) (n := 9)
      (by apply min_sub hmin _ ![1, 2, 5, 6, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 2, 5), true) (by decide), hs ((2, 5, 6), true) (by decide), by have hs' : 0 < sarea (Q 1) (Q 5) (Q 6) := hs ((1, 5, 6), true) (by decide); change 0 < sarea (Q 5) (Q 6) (Q 1); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 1) (Q 2) (Q 6) := hs ((1, 2, 6), true) (by decide); change 0 < sarea (Q 6) (Q 1) (Q 2); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((1, 2, 8), true) (by decide), hs ((2, 5, 8), true) (by decide), hs ((5, 6, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 6) (Q 8) < 0 := hs ((1, 6, 8), false) (by decide); change 0 < sarea (Q 6) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((1, 2, 9), true) (by decide), hs ((2, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), by have hs' : sarea (Q 1) (Q 6) (Q 9) < 0 := hs ((1, 6, 9), false) (by decide); change 0 < sarea (Q 6) (Q 1) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 8)
      (by apply min_sub hmin _ ![1, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 5, 8), true) (by decide), hs ((5, 6, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 6) (Q 8) < 0 := hs ((1, 6, 8), false) (by decide); change 0 < sarea (Q 6) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_two_nonneg (i := 2) (j := 5) (l := 7) (k := 8) (m := 9)
      (by apply min_sub hmin _ ![2, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((2, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 2) (Q 7) (Q 8) < 0 := hs ((2, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 2) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((2, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 2) (Q 7) (Q 9) < 0 := hs ((2, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 2) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 13 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 22 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 33 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · apply spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 4) (c₀ := 5) (d₀ := 7) (i := 4) (j := 7) true (29 / 5)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spread_bd (A := Q 0) (B := Q 4) (C := Q 5) (D := Q 7) (O := O) (P := P) ⟨hs ((0, 4, 5), true) (by decide), hs ((4, 5, 7), true) (by decide), by have hs' : 0 < sarea (Q 0) (Q 5) (Q 7) := hs ((0, 5, 7), true) (by decide); change 0 < sarea (Q 5) (Q 7) (Q 0); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 0) (Q 4) (Q 7) := hs ((0, 4, 7), true) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 4); unfold sarea at hs' ⊢; linarith only [hs']⟩
        ⟨hs ((0, 4, 8), true) (by decide), hs ((4, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((0, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 9) < 0 := hs ((0, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
      (mul_neg_of_pos_of_neg (hs ((4, 7, 8), true) (by decide)) (hs ((4, 7, 9), false) (by decide))) (mul_neg_of_pos_of_neg (hs ((0, 5, 8), true) (by decide)) (hs ((0, 5, 9), false) (by decide))) (by apply min_sub hmin _ ![0, 4, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((2, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((3, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((7, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 8, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 6, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((2, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 7, 9), false) (by decide)).le

private theorem excludeRow7
    (hs : SignsHold Q (baseSigns ++ rowSigns (6 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row7_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors7, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact quad_occupancyFactor_one_nonneg (i := 0) (j := 5) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hmin _ ![0, 5, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 5, 8), true) (by decide), hs ((5, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 8)
      (by apply min_sub hmin _ ![1, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 5, 8), true) (by decide), hs ((5, 6, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 6) (Q 8) < 0 := hs ((1, 6, 8), false) (by decide); change 0 < sarea (Q 6) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hmin _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((4, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), hs ((6, 7, 9), true) (by decide), by have hs' : sarea (Q 4) (Q 7) (Q 9) < 0 := hs ((4, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 4) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 13 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 33 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · apply spreadFactor_nonneg_of_bound (a₀ := 2) (b₀ := 4) (c₀ := 5) (d₀ := 7) (i := 2) (j := 5) true (29 / 5)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spread_ac (A := Q 2) (B := Q 4) (C := Q 5) (D := Q 7) (O := O) (P := P) ⟨hs ((2, 4, 5), true) (by decide), hs ((4, 5, 7), true) (by decide), by have hs' : 0 < sarea (Q 2) (Q 5) (Q 7) := hs ((2, 5, 7), true) (by decide); change 0 < sarea (Q 5) (Q 7) (Q 2); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 2) (Q 4) (Q 7) := hs ((2, 4, 7), true) (by decide); change 0 < sarea (Q 7) (Q 2) (Q 4); unfold sarea at hs' ⊢; linarith only [hs']⟩
        ⟨hs ((2, 4, 8), true) (by decide), hs ((4, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 2) (Q 7) (Q 8) < 0 := hs ((2, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 2) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((2, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 2) (Q 7) (Q 9) < 0 := hs ((2, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 2) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
      (mul_neg_of_pos_of_neg (hs ((4, 7, 8), true) (by decide)) (hs ((4, 7, 9), false) (by decide))) (mul_neg_of_pos_of_neg (hs ((2, 5, 8), true) (by decide)) (hs ((2, 5, 9), false) (by decide))) (by apply min_sub hmin _ ![2, 4, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((0, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((3, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 6, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((2, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((2, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 7, 9), false) (by decide)).le

private theorem excludeRow8
    (hs : SignsHold Q (baseSigns ++ rowSigns (7 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row8_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors8, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hmin _ ![0, 1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 1, 8), true) (by decide), hs ((1, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 0) (j := 5) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hmin _ ![0, 5, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 5, 8), true) (by decide), hs ((5, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 6) (l := 7) (k := 8)
      (by apply min_sub hmin _ ![1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 7) (Q 8) < 0 := hs ((1, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 2) (j := 3) (l := 4) (m := 5) (k := 9)
      (by apply min_sub hmin _ ![2, 3, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((2, 3, 9), true) (by decide), hs ((3, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), by have hs' : sarea (Q 2) (Q 5) (Q 9) < 0 := hs ((2, 5, 9), false) (by decide); change 0 < sarea (Q 5) (Q 2) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hmin _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((4, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), hs ((6, 7, 9), true) (by decide), by have hs' : sarea (Q 4) (Q 7) (Q 9) < 0 := hs ((4, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 4) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 13 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 22 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 33 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · apply spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 4) (c₀ := 5) (d₀ := 7) (i := 0) (j := 5) true (29 / 5)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spread_ac (A := Q 0) (B := Q 4) (C := Q 5) (D := Q 7) (O := O) (P := P) ⟨hs ((0, 4, 5), true) (by decide), hs ((4, 5, 7), true) (by decide), by have hs' : 0 < sarea (Q 0) (Q 5) (Q 7) := hs ((0, 5, 7), true) (by decide); change 0 < sarea (Q 5) (Q 7) (Q 0); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 0) (Q 4) (Q 7) := hs ((0, 4, 7), true) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 4); unfold sarea at hs' ⊢; linarith only [hs']⟩
        ⟨hs ((0, 4, 8), true) (by decide), hs ((4, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((0, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 9) < 0 := hs ((0, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
      (mul_neg_of_pos_of_neg (hs ((4, 7, 8), true) (by decide)) (hs ((4, 7, 9), false) (by decide))) (mul_neg_of_pos_of_neg (hs ((0, 5, 8), true) (by decide)) (hs ((0, 5, 9), false) (by decide))) (by apply min_sub hmin _ ![0, 4, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((1, 6, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((3, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((0, 6, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((0, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((2, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 7, 9), false) (by decide)).le

private theorem excludeRow9
    (hs : SignsHold Q (baseSigns ++ rowSigns (8 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row9_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors9, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 9)
      (by apply min_sub hmin _ ![1, 5, 6, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), by have hs' : sarea (Q 1) (Q 6) (Q 9) < 0 := hs ((1, 6, 9), false) (by decide); change 0 < sarea (Q 6) (Q 1) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_two_nonneg (i := 1) (j := 5) (l := 7) (k := 8) (m := 9)
      (by apply min_sub hmin _ ![1, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 7) (Q 8) < 0 := hs ((1, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((1, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 1) (Q 7) (Q 9) < 0 := hs ((1, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 1) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 6) (l := 7) (k := 8)
      (by apply min_sub hmin _ ![1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 7) (Q 8) < 0 := hs ((1, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hmin _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((4, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), hs ((6, 7, 9), true) (by decide), by have hs' : sarea (Q 4) (Q 7) (Q 9) < 0 := hs ((4, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 4) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 22 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 24 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 33 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · apply spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 5) (d₀ := 6) (i := 1) (j := 6) true (29 / 5)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spread_bd (A := Q 0) (B := Q 1) (C := Q 5) (D := Q 6) (O := O) (P := P) ⟨hs ((0, 1, 5), true) (by decide), hs ((1, 5, 6), true) (by decide), by have hs' : 0 < sarea (Q 0) (Q 5) (Q 6) := hs ((0, 5, 6), true) (by decide); change 0 < sarea (Q 5) (Q 6) (Q 0); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 0) (Q 1) (Q 6) := hs ((0, 1, 6), true) (by decide); change 0 < sarea (Q 6) (Q 0) (Q 1); unfold sarea at hs' ⊢; linarith only [hs']⟩
        ⟨hs ((0, 1, 8), true) (by decide), hs ((1, 5, 8), true) (by decide), hs ((5, 6, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 6) (Q 8) < 0 := hs ((0, 6, 8), false) (by decide); change 0 < sarea (Q 6) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((0, 1, 9), true) (by decide), hs ((1, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 6) (Q 9) < 0 := hs ((0, 6, 9), false) (by decide); change 0 < sarea (Q 6) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
      (mul_neg_of_pos_of_neg (hs ((1, 6, 8), true) (by decide)) (hs ((1, 6, 9), false) (by decide))) (mul_neg_of_pos_of_neg (hs ((0, 5, 8), true) (by decide)) (hs ((0, 5, 9), false) (by decide))) (by apply min_sub hmin _ ![0, 1, 5, 6, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
  · apply spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 4) (c₀ := 5) (d₀ := 7) (i := 4) (j := 7) true (29 / 5)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spread_bd (A := Q 0) (B := Q 4) (C := Q 5) (D := Q 7) (O := O) (P := P) ⟨hs ((0, 4, 5), true) (by decide), hs ((4, 5, 7), true) (by decide), by have hs' : 0 < sarea (Q 0) (Q 5) (Q 7) := hs ((0, 5, 7), true) (by decide); change 0 < sarea (Q 5) (Q 7) (Q 0); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 0) (Q 4) (Q 7) := hs ((0, 4, 7), true) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 4); unfold sarea at hs' ⊢; linarith only [hs']⟩
        ⟨hs ((0, 4, 8), true) (by decide), hs ((4, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((0, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 9) < 0 := hs ((0, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
      (mul_neg_of_pos_of_neg (hs ((4, 7, 8), true) (by decide)) (hs ((4, 7, 9), false) (by decide))) (mul_neg_of_pos_of_neg (hs ((0, 5, 8), true) (by decide)) (hs ((0, 5, 9), false) (by decide))) (by apply min_sub hmin _ ![0, 4, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((1, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((1, 6, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((3, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 8, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((0, 6, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 8, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 7, 9), false) (by decide)).le

private theorem excludeRow10
    (hs : SignsHold Q (baseSigns ++ rowSigns (9 : Fin 10)))
    (hL36 : 0 ≤ (affineFactor .threeFive 36).eval z)
    (hL37 : 0 ≤ (affineFactor .threeFive 37).eval z) : False := by
  have B := boundaryBounds_of_min hA hmin
  have hcap := sarea_symmetry_caps hA hmin
  apply row10_false z (unitCoordinates_mem (literalCoordinates_mem B hmin hO hP))
  simp only [factors10, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hmin _ ![0, 1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 1, 8), true) (by decide), hs ((1, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (k := 8)
      (by apply min_sub hmin _ ![0, 1, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((0, 1, 8), true) (by decide), hs ((1, 6, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 6) (Q 8) < 0 := hs ((0, 6, 8), false) (by decide); change 0 < sarea (Q 6) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 2) (l := 5) (k := 9)
      (by apply min_sub hmin _ ![1, 2, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 2, 9), true) (by decide), hs ((2, 5, 9), true) (by decide), by have hs' : sarea (Q 1) (Q 5) (Q 9) < 0 := hs ((1, 5, 9), false) (by decide); change 0 < sarea (Q 5) (Q 1) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact triangle_occupancyFactor_one_nonneg (i := 1) (j := 6) (l := 7) (k := 8)
      (by apply min_sub hmin _ ![1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((1, 6, 8), true) (by decide), hs ((6, 7, 8), true) (by decide), by have hs' : sarea (Q 1) (Q 7) (Q 8) < 0 := hs ((1, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 1) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hmin _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl) ⟨hs ((4, 5, 9), true) (by decide), hs ((5, 6, 9), true) (by decide), hs ((6, 7, 9), true) (by decide), by have hs' : sarea (Q 4) (Q 7) (Q 9) < 0 := hs ((4, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 4) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 0 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 1 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 10 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 11 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 12 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 13 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 14 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 15 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 16 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 17 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 18 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 19 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 2 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 20 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 21 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 23 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 24 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 25 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 26 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 27 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 28 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 29 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 3 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 30 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 31 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 32 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 33 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 34 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 35 (by decide)
  · exact hL36
  · exact hL37
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 4 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 5 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 6 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 7 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 8 (by decide)
  · exact base_affineFactor_nonneg B hmin hO hP .threeFive 9 (by decide)
  · apply spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 4) (c₀ := 5) (d₀ := 7) (i := 4) (j := 7) true (29 / 5)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      spread_bd (A := Q 0) (B := Q 4) (C := Q 5) (D := Q 7) (O := O) (P := P) ⟨hs ((0, 4, 5), true) (by decide), hs ((4, 5, 7), true) (by decide), by have hs' : 0 < sarea (Q 0) (Q 5) (Q 7) := hs ((0, 5, 7), true) (by decide); change 0 < sarea (Q 5) (Q 7) (Q 0); unfold sarea at hs' ⊢; linarith only [hs'], by have hs' : 0 < sarea (Q 0) (Q 4) (Q 7) := hs ((0, 4, 7), true) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 4); unfold sarea at hs' ⊢; linarith only [hs']⟩
        ⟨hs ((0, 4, 8), true) (by decide), hs ((4, 5, 8), true) (by decide), hs ((5, 7, 8), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 8) < 0 := hs ((0, 7, 8), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 8); unfold sarea at hs' ⊢; linarith only [hs']⟩ ⟨hs ((0, 4, 9), true) (by decide), hs ((4, 5, 9), true) (by decide), hs ((5, 7, 9), true) (by decide), by have hs' : sarea (Q 0) (Q 7) (Q 9) < 0 := hs ((0, 7, 9), false) (by decide); change 0 < sarea (Q 7) (Q 0) (Q 9); unfold sarea at hs' ⊢; linarith only [hs']⟩
      (mul_neg_of_pos_of_neg (hs ((4, 7, 8), true) (by decide)) (hs ((4, 7, 9), false) (by decide))) (mul_neg_of_pos_of_neg (hs ((0, 5, 8), true) (by decide)) (hs ((0, 5, 9), false) (by decide))) (by apply min_sub hmin _ ![0, 4, 5, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 2), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 1, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((0, 5, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hmin true (hs ((1, 2, 3), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((1, 6, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hmin true (hs ((2, 3, 4), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((2, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 5), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((3, 4, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((3, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((4, 5, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 7), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 9) (by decide) (by decide) (by decide) hmin true (hs ((5, 6, 9), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin true (hs ((6, 7, 8), true) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((0, 6, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((0, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((0, 8, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 5) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((1, 5, 9), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hmin false (hs ((1, 7, 8), false) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hmin false (hs ((4, 7, 9), false) (by decide)).le

/-- The ten rows exclude the three-five placement with the base determinant
signs. The signs at the eight branch triangles are split exhaustively. -/
theorem threeFive_false (hBasic : SignsHold Q baseSigns) : False := by
  have B := boundaryBounds_of_min hA hmin
  have h36 := op_horizontal_displacement B hmin
    (by rw [sarea_cycle (0, a) O P]; exact hBasic ((0, 8, 9), false) (by decide))
    (by rw [sarea_cycle (0, h) O P]; exact hBasic ((7, 8, 9), true) (by decide))
  have hL36 : 0 ≤ (affineFactor .threeFive 36).eval z := by
    norm_num [affineFactor, displacementX, literalCoordinates]
    linarith only [h36]
  have h37₁ := sarea_ge_of_le_min_of_pos (by norm_num) hmin 0 4 8
    (hBasic ((0, 4, 8), true) (by decide))
  have h37₂ := sarea_ge_of_le_min_of_pos (by norm_num) hmin 4 7 8
    (hBasic ((4, 7, 8), true) (by decide))
  have h37₃ := sarea_le_of_le_min_of_neg (by norm_num) hmin 0 7 8
    (hBasic ((0, 7, 8), false) (by decide))
  have hsplit := sarea_add_sarea_add_sarea (Q 0) (Q 4) (Q 7) O
  have h37S : sarea (Q 0) (Q 4) (Q 7) = h - a := by
    change sarea (0, a) (1, e) (0, h) = _
    unfold sarea
    ring
  have h37T : sarea (Q 7) (Q 0) O = -sarea (Q 0) (Q 7) O := sarea_swap₁₂ _ _ _
  have hL37 : 0 ≤ (affineFactor .threeFive 37).eval z := by
    norm_num [affineFactor, span, threshold, literalCoordinates]
    change 2 * (93 / 2000) ≤ sarea (Q 0) (Q 4) O at h37₁
    change 2 * (93 / 2000) ≤ sarea (Q 4) (Q 7) O at h37₂
    change sarea (Q 0) (Q 7) O ≤ -(2 * (93 / 2000)) at h37₃
    linarith only [h37₁, h37₂, h37₃, hsplit, h37S, h37T]
  classical
  let D (i : Fin 8) : ℝ :=
    let t := splitTriples i
    sarea (Q (Fin.ofNat 10 t.1)) (Q (Fin.ofNat 10 t.2.1)) (Q (Fin.ofNat 10 t.2.2))
  let w (i : Fin 8) := decide (0 < D i)
  have hD (i : Fin 8) : D i ≠ 0 := by
    have hp : 0 < minTriangleArea Q := lt_of_lt_of_le (by norm_num) hmin
    dsimp [D]
    exact sarea_ne_zero_of_min_pos hp _ _ _
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  obtain ⟨row, hrow⟩ := branch_cover w
  have hbranch : SignsHold Q (rowSigns row) := by
    intro sign hsign
    obtain ⟨⟨i, sg⟩, hi, rfl⟩ := List.mem_map.mp hsign
    have hw := hrow (i, sg) hi
    change decide (0 < D i) = sg at hw
    cases sg
    · have hn := of_decide_eq_false hw
      exact lt_of_le_of_ne (le_of_not_gt hn) (hD i)
    · exact of_decide_eq_true hw
  fin_cases row
  · exact excludeRow1 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow2 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow3 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow4 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow5 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow6 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow7 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow8 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow9 hA hmin hO hP (hBasic.append hbranch) hL36 hL37
  · exact excludeRow10 hA hmin hO hP (hBasic.append hbranch) hL36 hL37

end Rows

/-- All signed factors in the three-five case come from the convex octagon,
its interior points, the two line arcs, and the proved placements. -/
theorem threeFive_excluded {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hline : lineWord (octagon a b c d e f g h) O P = LineClass.threeFive.word) : False := by
  apply threeFive_false hA hmin hO.mem hP.mem
  have placement := threeFivePlacement hA hO hP hmin hline
  have convex := octagon_convex hA
  have Oin := eightConfig_first_inPolygon hA hO hmin
  have Pin := eightConfig_second_inPolygon hA hP hmin
  have hnz := nonzero_line_at_contacts ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin)
  have positiveOP (i : Fin 8) (hi : LineClass.threeFive.word i = true) :
      0 < sarea (octagon a b c d e f g h i) O P := by
    rw [← sarea_cycle]
    exact lineWord_true.1 ((congrFun hline i).trans hi)
  have negativeOP (i : Fin 8) (hi : LineClass.threeFive.word i = false) :
      sarea (octagon a b c d e f g h i) O P < 0 := by
    rw [← sarea_cycle]
    exact (lineWord_false (hnz i)).1 ((congrFun hline i).trans hi)
  intro fact hf
  simp only [baseSigns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact convex 0 1 2 (by decide) (by decide)
  · exact convex 0 1 3 (by decide) (by decide)
  · exact convex 0 1 4 (by decide) (by decide)
  · exact convex 0 1 5 (by decide) (by decide)
  · exact convex 0 1 6 (by decide) (by decide)
  · exact convex 0 1 7 (by decide) (by decide)
  · exact placement.arcO 0 1 (by decide) (by decide)
  · exact placement.arcP 0 1 (by decide) (by decide)
  · exact convex 0 2 3 (by decide) (by decide)
  · exact convex 0 2 4 (by decide) (by decide)
  · exact convex 0 2 5 (by decide) (by decide)
  · exact convex 0 2 6 (by decide) (by decide)
  · exact convex 0 2 7 (by decide) (by decide)
  · exact placement.arcO 0 2 (by decide) (by decide)
  · exact placement.arcP 0 2 (by decide) (by decide)
  · exact convex 0 3 4 (by decide) (by decide)
  · exact convex 0 3 5 (by decide) (by decide)
  · exact convex 0 3 6 (by decide) (by decide)
  · exact convex 0 3 7 (by decide) (by decide)
  · exact placement.arcO 0 3 (by decide) (by decide)
  · exact placement.arcP 0 3 (by decide) (by decide)
  · exact convex 0 4 5 (by decide) (by decide)
  · exact convex 0 4 6 (by decide) (by decide)
  · exact convex 0 4 7 (by decide) (by decide)
  · exact placement.arcO 0 4 (by decide) (by decide)
  · exact placement.arcP 0 4 (by decide) (by decide)
  · exact convex 0 5 6 (by decide) (by decide)
  · exact convex 0 5 7 (by decide) (by decide)
  · exact placement.afo
  · exact placement.afp
  · exact convex 0 6 7 (by decide) (by decide)
  · exact placement.agp
  · change sarea (0, a) (0, h) O < 0
    rw [sarea_swap₁₂ (0, h) (0, a) O]
    exact neg_lt_zero.mpr (Oin 7)
  · change sarea (0, a) (0, h) P < 0
    rw [sarea_swap₁₂ (0, h) (0, a) P]
    exact neg_lt_zero.mpr (Pin 7)
  · exact negativeOP 0 (by decide)
  · exact convex 1 2 3 (by decide) (by decide)
  · exact convex 1 2 4 (by decide) (by decide)
  · exact convex 1 2 5 (by decide) (by decide)
  · exact convex 1 2 6 (by decide) (by decide)
  · exact convex 1 2 7 (by decide) (by decide)
  · exact placement.arcO 1 2 (by decide) (by decide)
  · exact placement.arcP 1 2 (by decide) (by decide)
  · exact convex 1 3 4 (by decide) (by decide)
  · exact convex 1 3 5 (by decide) (by decide)
  · exact convex 1 3 6 (by decide) (by decide)
  · exact convex 1 3 7 (by decide) (by decide)
  · exact placement.arcO 1 3 (by decide) (by decide)
  · exact placement.arcP 1 3 (by decide) (by decide)
  · exact convex 1 4 5 (by decide) (by decide)
  · exact convex 1 4 6 (by decide) (by decide)
  · exact convex 1 4 7 (by decide) (by decide)
  · exact placement.arcO 1 4 (by decide) (by decide)
  · exact placement.arcP 1 4 (by decide) (by decide)
  · exact convex 1 5 6 (by decide) (by decide)
  · exact convex 1 5 7 (by decide) (by decide)
  · exact placement.bfo
  · exact convex 1 6 7 (by decide) (by decide)
  · exact placement.bgp
  · exact placement.bhp
  · exact negativeOP 1 (by decide)
  · exact convex 2 3 4 (by decide) (by decide)
  · exact convex 2 3 5 (by decide) (by decide)
  · exact convex 2 3 6 (by decide) (by decide)
  · exact convex 2 3 7 (by decide) (by decide)
  · exact placement.arcO 2 3 (by decide) (by decide)
  · exact placement.arcP 2 3 (by decide) (by decide)
  · exact convex 2 4 5 (by decide) (by decide)
  · exact convex 2 4 6 (by decide) (by decide)
  · exact convex 2 4 7 (by decide) (by decide)
  · exact placement.arcO 2 4 (by decide) (by decide)
  · exact placement.arcP 2 4 (by decide) (by decide)
  · exact convex 2 5 6 (by decide) (by decide)
  · exact convex 2 5 7 (by decide) (by decide)
  · exact placement.cfo
  · exact convex 2 6 7 (by decide) (by decide)
  · exact placement.chp
  · exact negativeOP 2 (by decide)
  · exact convex 3 4 5 (by decide) (by decide)
  · exact convex 3 4 6 (by decide) (by decide)
  · exact convex 3 4 7 (by decide) (by decide)
  · exact placement.arcO 3 4 (by decide) (by decide)
  · exact placement.arcP 3 4 (by decide) (by decide)
  · exact convex 3 5 6 (by decide) (by decide)
  · exact convex 3 5 7 (by decide) (by decide)
  · exact placement.dfo
  · exact convex 3 6 7 (by decide) (by decide)
  · exact placement.dgo
  · exact negativeOP 3 (by decide)
  · exact convex 4 5 6 (by decide) (by decide)
  · exact convex 4 5 7 (by decide) (by decide)
  · exact Oin 4
  · exact Pin 4
  · exact convex 4 6 7 (by decide) (by decide)
  · exact placement.ego
  · exact placement.eho
  · exact negativeOP 4 (by decide)
  · exact convex 5 6 7 (by decide) (by decide)
  · exact placement.arcO 5 6 (by decide) (by decide)
  · exact placement.arcP 5 6 (by decide) (by decide)
  · exact placement.arcO 5 7 (by decide) (by decide)
  · exact placement.arcP 5 7 (by decide) (by decide)
  · exact positiveOP 5 (by decide)
  · exact placement.arcO 6 7 (by decide) (by decide)
  · exact placement.arcP 6 7 (by decide) (by decide)
  · exact positiveOP 6 (by decide)
  · exact positiveOP 7 (by decide)

end Heilbronn.Ten.EightBoundary.Tables.ThreeFive
