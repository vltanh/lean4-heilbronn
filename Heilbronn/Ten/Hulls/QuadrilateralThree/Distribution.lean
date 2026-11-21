module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Geometry
public import Heilbronn.Nine.Corners.CornerFamilies.Stars

/-! Distribution of actual triples is invariant under nondegenerate affine maps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Nine.CornerFamilies (Distributed FanSplit triangleArea_le_half_of_mem_unitSquare)

/-- Every contained triple of distinct actual points is distributed. -/
def DistributedTriples (P : Fin 7 → Point) : Prop :=
  ∀ i j k x y z : Fin 7, Function.Injective ![i,j,k,x,y,z] →
    InsideTriangle (P x) (P i) (P j) (P k) →
    InsideTriangle (P y) (P i) (P j) (P k) →
    InsideTriangle (P z) (P i) (P j) (P k) →
    Distributed (P i) (P j) (P k) (P x) (P y) (P z)

theorem DistributedTriples.comp {P : Fin 7 → Point} (h : DistributedTriples P)
    (g : Fin 7 → Fin 7) (hg : Function.Injective g) : DistributedTriples (P ∘ g) := by
  intro i j k x y z hinj hx hy hz
  have he : ![g i,g j,g k,g x,g y,g z] = g ∘ ![i,j,k,x,y,z] := by
    funext l
    fin_cases l <;> rfl
  exact h (g i) (g j) (g k) (g x) (g y) (g z) (he.symm ▸ hg.comp hinj) hx hy hz

private theorem inside_iff_of_area_scale {F : Point → Point} {m : ℝ} (hm : m ≠ 0)
    (hF : ∀ A B C : Point, sarea (F A) (F B) (F C) = m * sarea A B C)
    (A B C X : Point) : InsideTriangle (F X) (F A) (F B) (F C) ↔ InsideTriangle X A B C := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have neg (U V : Point) : 0 < sarea (F U) (F V) (F X) ↔ 0 < sarea V U X := by
      rw [hF, sarea_swap₁₂ V U X, show m * -sarea V U X = (-m) * sarea V U X by ring,
        mul_pos_iff_of_pos_left (neg_pos.mpr hneg)]
    simp only [InsideTriangle, InTriangle, neg]
    tauto
  · simp only [InsideTriangle, InTriangle, hF, mul_pos_iff_of_pos_left hpos]

theorem DistributedTriples.map {P : Fin 7 → Point} (h : DistributedTriples P)
    (F : Point → Point) {m : ℝ} (hm : m ≠ 0)
    (hF : ∀ A B C : Point, sarea (F A) (F B) (F C) = m * sarea A B C) :
    DistributedTriples (F ∘ P) := by
  intro i j k x y z hi hx hy hz
  have he := inside_iff_of_area_scale hm hF
  have hd := h i j k x y z hi ((he _ _ _ _).mp hx) ((he _ _ _ _).mp hy) ((he _ _ _ _).mp hz)
  simp only [Function.comp_apply, Distributed, FanSplit, he]
  exact hd

/-- In the physical square, competitive triples are distributed before normalization. -/
theorem distributedTriples_of_square {P : Fin 7 → Point}
    (hP : ∀ i, P i ∈ unitSquare) (hm : Clearance P) : DistributedTriples P := by
  intro i j k x y z hinj hx hy hz
  by_contra hd
  have hu := ClusteredTriangle.minTriangleArea_lt_of_clustered hx hy hz hd
  have hl := min_sub (by exact hm : (93 / 2000 : ℝ) ≤ minTriangleArea P)
    ![P i, P j, P k, P x, P y, P z] ![i,j,k,x,y,z] (by decide) hinj
    (fun l => by fin_cases l <;> rfl)
  have hs := triangleArea_le_half_of_mem_unitSquare _ _ _ (hP i) (hP j) (hP k)
  linarith only [hu, hl, hs]

end Heilbronn.Ten.QuadrilateralThree
