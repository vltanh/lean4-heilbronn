module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.SignCatalogue
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Tables

/-!
# Mechanical checking of signs and interior witnesses in each row
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral

open Nine.TypeII Nine.CornerFamilies

def known (s : List Triple) (t : Triple) : Bool :=
  s.contains t || s.contains (t.2.1, t.2.2, t.1) || s.contains (t.2.2, t.1, t.2.1)

theorem known_positive (F : Frame) (s : List Triple) (h : ∀ t ∈ s, 0 < signedArea F t)
    (t : Triple) (ht : known s t = true) : 0 < signedArea F t := by
  rcases t with ⟨a, b, c⟩
  simp only [known, Bool.or_eq_true, List.contains_iff_mem] at ht
  rcases ht with (ha | hb) | hc
  · exact h _ ha
  · have hp := h _ hb
    change 0 < sarea (vertices F b) (vertices F c) (vertices F a) at hp
    rwa [sarea_cycle] at hp
  · have hp := h _ hc
    change 0 < sarea (vertices F c) (vertices F a) (vertices F b) at hp
    rwa [sarea_cycle (vertices F b) (vertices F c) (vertices F a),
      sarea_cycle (vertices F a) (vertices F b) (vertices F c)] at hp

def triangleEdges (t : Triple) (x : Fin 8) : List Triple :=
  [(t.1, t.2.1, x), (t.2.1, t.2.2, x), (t.2.2, t.1, x)]

def quadTurns (a b c d : Fin 8) : List Triple :=
  [(a, b, c), (b, c, d), (c, d, a), (d, a, b)]

def quadEdges (a b c d x : Fin 8) : List Triple :=
  [(a, b, x), (b, c, x), (c, d, x), (d, a, x)]

def Factor.requirements : Factor → List Triple
  | .triangle p a b c => [oriented p a b c]
  | .oneInside p a b c x => triangleEdges (oriented p a b c) x
  | .twoInside p a b c x y => triangleEdges (oriented p a b c) x ++ triangleEdges (oriented p a b c) y
  | .quadOne a b c d x => quadTurns a b c d ++ quadEdges a b c d x
  | .quadTwo a b c d x y => quadTurns a b c d ++ quadEdges a b c d x ++ quadEdges a b c d y
  | _ => []

def Factor.distinct : Factor → Prop
  | .twoInside _ _ _ _ x y => x ≠ y
  | .quadOne a b c d x => Function.Injective (![a, b, c, d, x] : Fin 5 → Fin 8)
  | .quadTwo a b c d x y => Function.Injective (![a, b, c, d, x, y] : Fin 6 → Fin 8)
  | _ => True

instance (f : Factor) : Decidable f.distinct := by
  cases f <;> unfold Factor.distinct <;> infer_instance

def Factor.admitted (s : Signs) (f : Factor) : Bool :=
  decide f.distinct && f.requirements.all (known (commonSigns ++ leafSigns s))

set_option maxHeartbeats 0 in
theorem coverage (i : Fin 11) : (rowNames i).all (Factor.admitted (rowSigns i)) = true := by
  fin_cases i <;> decide +kernel

theorem triangle_inside (F : Frame) (t : Triple) (x : Fin 8)
    (h : ∀ e ∈ triangleEdges t x, 0 < signedArea F e) :
    InTriangle (vertices F x) (vertices F t.1) (vertices F t.2.1) (vertices F t.2.2) :=
  ⟨h (t.1, t.2.1, x) (by simp [triangleEdges]), h (t.2.1, t.2.2, x) (by simp [triangleEdges]),
    h (t.2.2, t.1, x) (by simp [triangleEdges])⟩

theorem quad_convex (F : Frame) (a b c d : Fin 8)
    (h : ∀ e ∈ quadTurns a b c d, 0 < signedArea F e) :
    Nine.QuadrilateralHull.ConvexQuad (vertices F a) (vertices F b) (vertices F c) (vertices F d) :=
  ⟨h (a, b, c) (by simp [quadTurns]), h (b, c, d) (by simp [quadTurns]),
    h (c, d, a) (by simp [quadTurns]), h (d, a, b) (by simp [quadTurns])⟩

theorem quad_inside (F : Frame) (a b c d x : Fin 8)
    (h : ∀ e ∈ quadEdges a b c d x, 0 < signedArea F e) :
    Nine.QuadrilateralHull.InQuad (vertices F x) (vertices F a) (vertices F b) (vertices F c) (vertices F d) :=
  ⟨h (a, b, x) (by simp [quadEdges]), h (b, c, x) (by simp [quadEdges]),
    h (c, d, x) (by simp [quadEdges]), h (d, a, x) (by simp [quadEdges])⟩

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral
