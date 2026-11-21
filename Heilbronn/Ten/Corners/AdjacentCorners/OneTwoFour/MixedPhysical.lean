module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedScalar

/-!
# Tracking both physical orientations through support normalization
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.TypeII (hsMap hsA hsE hsH hsF ptB ptC ptD)
open Nine.OppositeCorners

local notation "σ" => ((93 : ℝ) / 1000)

/-- The mixed support model, tied to actual labels and to its reflection bit. -/
structure PhysicalPair {F : Frame} {S : Support F} (N : Normal S) (mirror : Bool) where
  p : Fin 4
  q : Fin 4
  distinct : p ≠ q
  p_free : p = S.r 2 ∨ p = S.r 3
  q_free : q = S.r 2 ∨ q = S.r 3
  model : MixedPair S.normalized_threshold
  h_eq : model.h = if mirror then 1 - N.f else N.h
  f_eq : model.f = if mirror then 1 - N.h else N.f
  p_eq : model.P = if mirror then rho (S.map (F.right p)) else S.map (F.right p)
  q_eq : model.Q = if mirror then rho (S.map (F.right q)) else S.map (F.right q)

namespace Normal

variable {F : Frame} {S : Support F} (N : Normal S)

def freeIndex (_N : Normal S) (swap : Bool) : Fin 4 := if swap then S.r 3 else S.r 2

theorem freeIndex_cases (swap : Bool) : N.freeIndex swap = S.r 2 ∨ N.freeIndex swap = S.r 3 := by
  cases swap
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem freeIndex_ne (swap : Bool) : N.freeIndex swap ≠ N.freeIndex (!swap) := by
  cases swap
  · exact S.distinct.ne (by decide : (2 : Fin 4) ≠ 3)
  · exact S.distinct.ne (by decide : (3 : Fin 4) ≠ 2)

theorem free_mem (swap : Bool) : S.map (F.right (N.freeIndex swap)) ∈ halfSquare := by
  cases swap
  · exact N.Umem
  · exact N.Vmem

theorem free_floor (swap : Bool) :
    S.normalized_threshold / 2 ≤ minTriangleArea (halfSquareConfig N.h N.f
      (S.map (F.right (N.freeIndex swap))) (S.map (F.right (N.freeIndex (!swap))))) := by
  cases swap
  · exact N.floor
  · change S.normalized_threshold / 2 ≤ minTriangleArea (halfSquareConfig N.h N.f N.Q N.P)
    rw [min_swap]
    exact N.floor

theorem direct_pair (swap : Bool)
    (hP : CellI N.h N.f (S.map (F.right (N.freeIndex swap))))
    (hQ : CellII N.h N.f (S.map (F.right (N.freeIndex (!swap))))) :
    Nonempty (PhysicalPair N false) :=
  ⟨⟨N.freeIndex swap, N.freeIndex (!swap), N.freeIndex_ne swap,
    N.freeIndex_cases swap, N.freeIndex_cases (!swap),
    ⟨N.h, N.f, _, _, N.h0, N.h1, N.f0, N.f1, N.threshold_large.le, N.free_mem swap, N.free_mem (!swap),
      hP, hQ, N.free_floor swap⟩, rfl, rfl, rfl, rfl⟩⟩

theorem reflected_pair (swap : Bool)
    (hP : CellIII N.h N.f (S.map (F.right (N.freeIndex swap))))
    (hQ : CellII N.h N.f (S.map (F.right (N.freeIndex (!swap))))) :
    Nonempty (PhysicalPair N true) := by
  let P := S.map (F.right (N.freeIndex swap))
  let Q := S.map (F.right (N.freeIndex (!swap)))
  have p := rho_symmetry N.h N.f P P Q
  have q := rho_symmetry N.h N.f Q P Q
  refine ⟨⟨N.freeIndex swap, N.freeIndex (!swap), N.freeIndex_ne swap,
    N.freeIndex_cases swap, N.freeIndex_cases (!swap),
    ⟨1 - N.f, 1 - N.h, rho P, rho Q, sub_pos.mpr N.f1, by linarith only [N.f0],
      sub_pos.mpr N.h1, by linarith only [N.h0], N.threshold_large.le,
      p.1.mpr (N.free_mem swap), q.1.mpr (N.free_mem (!swap)),
      p.2.2.2.2.2.1.mp hP, q.2.2.2.2.2.2.1.mp hQ, ?_⟩, rfl, rfl, rfl, rfl⟩⟩
  rw [min_rho]
  exact N.free_floor swap

theorem physical_mixed : Nonempty (PhysicalPair N false) ∨ Nonempty (PhysicalPair N true) := by
  rcases N.mixed with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · exact Or.inl (N.direct_pair false hP hQ)
  · exact Or.inl (N.direct_pair true hQ hP)
  · exact Or.inr (N.reflected_pair false hP hQ)
  · exact Or.inr (N.reflected_pair true hQ hP)

end Normal

namespace PhysicalPair

variable {F : Frame} {S : Support F} {N : Normal S} {mirror : Bool} (M : PhysicalPair N mirror)

def P : Point := F.right M.p
def Q : Point := F.right M.q

@[simp] theorem p_index : F.vertices (Fin.natAdd 6 M.p) = M.P := F.vertices_right _
@[simp] theorem q_index : F.vertices (Fin.natAdd 6 M.q) = M.Q := F.vertices_right _

theorem min_area (M : PhysicalPair N mirror) : (848 / 1000 : ℝ) < S.area := by
  have h := M.model.t_upper
  unfold Support.normalized_threshold at h
  rw [div_le_iff₀ S.area_pos] at h
  linarith only [h]

theorem bottom_small (M : PhysicalPair N mirror) : F.b < 152 / 1000 := by
  have cap : S.area ≤ 1 - F.b := S.cap
  linarith only [M.min_area, cap]

theorem apex_height_small (M : PhysicalPair N mirror) : S.apex.2 < 49 / 897 := by
  have h := M.min_area
  change (848 / 1000 : ℝ) < sarea F.C F.B S.apex at h
  rw [F.right_area] at h
  have v := mul_le_mul_of_nonneg_right
    (show 1 - F.b ≤ (897 / 1000 : ℝ) by linarith only [N.bottom_large]) (sub_nonneg.mpr S.apex_square.2.2.2)
  linarith only [v, h, S.apex_square.2.1]

end PhysicalPair

namespace Support

variable {F : Frame} (S : Support F)

theorem map_physical (T : Point) :
    let x := (S.map T).1
    let z := (S.map T).2 - x
    T.1 = F.b + (1 - F.b) * x + (S.apex.1 - F.b) * z ∧ T.2 = x + S.apex.2 * z := by
  dsimp [Support.map, hsMap]
  constructor <;> field_simp [S.clockwise.ne] <;> unfold Frame.B Frame.C ptB ptC sarea <;> ring

theorem map_D :
    S.map F.D = (1 + S.apex.2 / S.area, -((1 - S.apex.2) / S.area - 1)) := by
  unfold Support.map hsMap
  rw [S.negative_orientation]
  ext <;> simp only
  · field_simp [S.area_pos.ne']
    unfold Support.area Frame.B Frame.C Frame.D ptB ptC ptD sarea
    ring
  · field_simp [S.area_pos.ne']
    unfold Support.area Frame.B Frame.C Frame.D ptB ptC ptD sarea
    ring

end Support

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
