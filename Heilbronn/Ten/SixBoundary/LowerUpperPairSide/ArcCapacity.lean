module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Projection
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Placements

/-! A triangle with a crossed hull edge cannot contain the farther upper point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace

def beyondPoint (first : Bool) : Fin 3 := if first then 2 else 1

def arcEdge (first : Bool) (u v : Fin 7) : Fin 7 := if first then u else v

def inTriangleLabels (i j k p : Fin 7) : Prop := p = i ∨ p = j ∨ p = k

instance (i j k p : Fin 7) : Decidable (inTriangleLabels i j k p) := by
  unfold inTriangleLabels
  infer_instance

def smallTriangles : List (Fin 7 × Fin 7 × Fin 7) := [(1,2,4),(3,4,5),(0,2,3),(4,5,6)]

private theorem point_between (A B : Point) {l r t : ℝ} (hlr : l < r) (hl : l ≤ t) (hr : t ≤ r) :
    A+t • (B-A) ∈ segment ℝ (A+l • (B-A)) (A+r • (B-A)) := by
  let k := (t-l)/(r-l)
  have hden := sub_pos.mpr hlr
  have hk : k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hden.le,(div_le_one hden).2 (sub_le_sub_right hr l)⟩
  have he : A+t • (B-A) = AffineMap.lineMap (A+l • (B-A)) (A+r • (B-A)) k := by
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,k,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp [hden.ne'] <;> ring
  rw [he]
  exact lineMap_mem_segment ℝ _ _ hk

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "Q" => X 1
local notation "R" => X 2

theorem Setting.small_triangle_ceiling (S : Setting a h b c e f X) {i j k : Fin 7}
    (ht : (i,j,k) ∈ smallTriangles) : sarea (V i) (V j) (V k) < 347/500 := by
  have hc := List.mem_cons.mp ht
  rcases hc with hcase | htail
  · simp only [Prod.mk.injEq] at hcase
    obtain ⟨rfl,rfl,rfl⟩ := hcase
    exact S.right_cap_ceilings.1
  rcases List.mem_cons.mp htail with hcase | htail
  · simp only [Prod.mk.injEq] at hcase
    obtain ⟨rfl,rfl,rfl⟩ := hcase
    exact S.right_cap_ceilings.2
  rcases List.mem_cons.mp htail with hcase | htail
  · simp only [Prod.mk.injEq] at hcase
    obtain ⟨rfl,rfl,rfl⟩ := hcase
    exact S.acs_ceiling
  have heq := List.mem_singleton.mp htail
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl,rfl,rfl⟩ := heq
  obtain ⟨_,_,_,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  change sarea (1,e) (f,1) (0,h) < _
  unfold sarea
  nlinarith only [S.ear_bounds.e_floor,
    mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr heh)]

private theorem cap_left {G : Fin 7 → Point} {i j k p : Fin 7} (hp : inTriangleLabels i j k p) :
    G p ∈ ({G i,G j,G k} : Set Point) := by
  rcases hp with rfl | rfl | rfl <;> simp

private theorem Setting.strict_inside_of_hull (S : Setting a h b c e f X) {i j k : Fin 7}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (p : Fin 3)
    (hΔ : 0 < sarea (V i) (V j) (V k))
    (hp : interiorPt X p ∈ convexHull ℝ ({V i,V j,V k} : Set Point)) :
    InTriangle (interiorPt X p) (V i) (V j) (V k) := by
  obtain ⟨ha,hb,hc,_⟩ := sarea_nonneg_of_mem_convexHull hΔ.le hp
  exact ⟨lt_of_le_of_ne hc (S.interior_chord_ne p hij).symm,
    lt_of_le_of_ne ha (S.interior_chord_ne p hjk).symm,
    lt_of_le_of_ne hb (S.interior_chord_ne p hki).symm⟩

theorem Setting.farther_not_inside (S : Setting a h b c e f X) {u v : Fin 7}
    (hc : Crosses V Q R u v) (first : Bool) {i j k : Fin 7}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hstart : inTriangleLabels i j k (arcEdge first u v))
    (hend : inTriangleLabels i j k (arcEdge first u v+1))
    (hceil : sarea (V i) (V j) (V k) < 347/500) :
    ¬ InTriangle (interiorPt X (beyondPoint first)) (V i) (V j) (V k) := by
  intro hfar
  let triangle : Set Point := {V i,V j,V k}
  have hcvx := convex_convexHull ℝ triangle
  have hs : V (arcEdge first u v) ∈ convexHull ℝ triangle := subset_convexHull ℝ _ (cap_left hstart)
  have ht : V (arcEdge first u v+1) ∈ convexHull ℝ triangle := subset_convexHull ℝ _ (cap_left hend)
  obtain ⟨t₁,t₂,h₁,h₂,hAB,hCD⟩ := S.crossing_parameters hc
  cases first
  · have hf : Q ∈ convexHull ℝ triangle := mem_convexHull_of_inTriangle hfar
    have hv : Q+t₂ • (R-Q) ∈ convexHull ℝ triangle := hcvx.segment_subset hs ht hCD
    have hn := hcvx.segment_subset hf hv (by
      simpa only [zero_smul,add_zero,one_smul,add_sub_cancel] using
        point_between Q R (l := 0) (r := t₂) (t := 1) (by linarith only [h₂]) (by norm_num) h₂.le)
    exact S.two_in_small_triangle hij hjk hik hfar
      (S.strict_inside_of_hull hij hjk hik.symm 2 (inTri_pos hfar) hn) hceil
  · have hf : R ∈ convexHull ℝ triangle := mem_convexHull_of_inTriangle hfar
    have hu : Q+t₁ • (R-Q) ∈ convexHull ℝ triangle := hcvx.segment_subset hs ht hAB
    have hn := hcvx.segment_subset hu hf (by
      simpa only [zero_smul,add_zero,one_smul,add_sub_cancel] using
        point_between Q R (l := t₁) (r := 1) (t := 0) (by linarith only [h₁]) h₁.le (by norm_num))
    exact S.two_in_small_triangle hij hjk hik (S.strict_inside_of_hull hij hjk hik.symm 1 (inTri_pos hfar) hn)
      hfar hceil

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
