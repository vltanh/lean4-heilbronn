module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ActualPoints

/-! The three regions cut by the chords BE and AF. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Nine.QuadrilateralHull (InQuad)
open EightBoundary (positive_of_hull)

inductive Region | central | right | left
  deriving DecidableEq

def Region.labels : Region → List (Fin 7)
  | .central => [0,1,4,5]
  | .right => [1,2,4]
  | .left => [0,5,6]

def Region.vertices (r : Region) (V : Fin 7 → Point) : Set Point := {P | ∃ i ∈ r.labels, P = V i}

def Region.Contains (r : Region) (V : Fin 7 → Point) (P : Point) : Prop :=
  match r with
  | .central => InQuad P (V 0) (V 1) (V 4) (V 5)
  | .right => InTriangle P (V 1) (V 2) (V 4)
  | .left => InTriangle P (V 0) (V 5) (V 6)

def interiorPt (X : Fin 4 → Point) (p : Fin 3) : Point := X (p.castLE (by decide))

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X

private theorem hullLabel_injective : Function.Injective hullLabel := by decide

theorem Setting.interior_chord_ne (S : Setting a h b c e f X) (p : Fin 3) {i j : Fin 7} (hij : i ≠ j) :
    sarea (V i) (V j) (interiorPt X p) ≠ 0 := by
  let k : Fin 10 := ⟨p.val+6,by omega⟩
  have ne (i : Fin 7) : hullLabel i ≠ k := by
    fin_cases p <;> fin_cases i <;> decide
  have hz := S.area_ne (hullLabel i) (hullLabel j) k (hullLabel_injective.ne hij) (ne j) (ne i)
  fin_cases p <;> exact hz

theorem Region.to_hull {G : Fin 7 → Point} {P : Point} {r : Region}
    (hP : r.Contains G P) (hne : sarea (G 0) (G 4) P ≠ 0) :
    P ∈ convexHull ℝ (r.vertices G) := by
  cases r
  · obtain ⟨hAB,hBE,hEF,hFA⟩ := hP
    rcases hne.lt_or_gt with hn | hp
    · have ht : InTriangle P (G 0) (G 1) (G 4) := ⟨hAB,hBE,by rwa [sarea_swap₁₂,neg_pos]⟩
      apply convexHull_mono _ (mem_convexHull_of_inTriangle ht)
      rintro T hT
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl | rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨4,by decide,rfl⟩
    · have ht : InTriangle P (G 0) (G 4) (G 5) := ⟨hp,hEF,hFA⟩
      apply convexHull_mono _ (mem_convexHull_of_inTriangle ht)
      rintro T hT
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl | rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨4,by decide,rfl⟩
      · exact ⟨5,by decide,rfl⟩
  · have ht : InTriangle P (G 1) (G 2) (G 4) := hP
    apply convexHull_mono _ (mem_convexHull_of_inTriangle ht)
    intro T hT
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨4,by decide,rfl⟩
  · have ht : InTriangle P (G 0) (G 5) (G 6) := hP
    apply convexHull_mono _ (mem_convexHull_of_inTriangle ht)
    intro T hT
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨5,by decide,rfl⟩
    · exact ⟨6,by decide,rfl⟩

theorem Setting.region_placement (S : Setting a h b c e f X) (p : Fin 3) :
    ∃ r : Region, r.Contains V (interiorPt X p) := by
  let T := interiorPt X p
  have edges (i : Fin 7) : 0 < sarea (V i) (V (i+1)) T := by
    simpa only [finRotate_apply,T,interiorPt] using S.interior_in_hull p i
  have hCE : 0 < sarea (V 2) (V 4) T := by
    fin_cases p
    · exact S.lower_above_CE
    · exact S.upperQ.2.1
    · exact S.upperR.2.1
  rcases (S.interior_chord_ne p (by decide : (1 : Fin 7) ≠ 4)).lt_or_gt with hr | hr
  · exact ⟨.right,edges 1,hCE,by rwa [sarea_swap₁₂,neg_pos]⟩
  rcases (S.interior_chord_ne p (by decide : (0 : Fin 7) ≠ 5)).lt_or_gt with hl | hl
  · exact ⟨.central,edges 0,hr,edges 4,by rwa [sarea_swap₁₂,neg_pos]⟩
  · exact ⟨.left,hl,edges 5,edges 6⟩

theorem Setting.region_chord (S : Setting a h b c e f X) (p : Fin 3) {r : Region}
    (hP : r.Contains V (interiorPt X p)) {i j : Fin 7} (hne : i ≠ j)
    (hr : ∀ k ∈ r.labels, k = i ∨ k = j ∨ cyclic i j k) :
    0 < sarea (V i) (V j) (interiorPt X p) := by
  have hh := Region.to_hull hP (S.interior_chord_ne p (by decide : (0 : Fin 7) ≠ 4))
  apply positive_of_hull hh ?_ (S.interior_chord_ne p hne)
  rintro P ⟨k,hk,rfl⟩
  rcases hr k hk with rfl | rfl | h
  · rw [sarea_self₁₃]
  · rw [sarea_self₂₃]
  · exact (S.cyclic_pos h).le

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
