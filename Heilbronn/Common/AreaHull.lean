module

public import Heilbronn.Common.Plane

/-!
# Triangle area on a convex hull

A signed doubled area with two vertices fixed is affine in the third
vertex. A uniform bound on its absolute value extends from a set to its
convex hull.
-/

@[expose] public section

noncomputable section
namespace Heilbronn

/-- The absolute signed area with two points fixed is convex in the third point. -/
theorem abs_sarea_le_convexHull {L : Set Point} {a b p : Point} {c : ℝ}
    (hp : p ∈ convexHull ℝ L) (hv : ∀ q ∈ L, |sarea a b q| ≤ c) : |sarea a b p| ≤ c := by
  have hconv : Convex ℝ {x : Point | |sarea a b x| ≤ c} := by
    intro x hx y hy u v hu hv huv
    change |sarea a b x| ≤ c at hx
    change |sarea a b y| ≤ c at hy
    change |sarea a b (u • x + v • y)| ≤ c
    have he : sarea a b (u • x + v • y) = u * sarea a b x + v * sarea a b y := by
      unfold sarea
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (b.1 - a.1) * a.2 * huv - (b.2 - a.2) * a.1 * huv
    rw [he]
    calc
      _ ≤ |u * sarea a b x| + |v * sarea a b y| := abs_add_le _ _
      _ ≤ c := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
          congrArg (fun z : ℝ => z * c) huv]
  exact (convexHull_min (fun p h => hv p h) hconv hp : p ∈ {x : Point | |sarea a b x| ≤ c})

end Heilbronn
