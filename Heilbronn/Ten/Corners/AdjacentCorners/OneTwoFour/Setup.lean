module

public import Heilbronn.Ten.Corners.AdjacentCorners.Counts
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle
public import Heilbronn.Nine.TypeII.Unbalanced.RightHull

/-!
# Actual labels in the (1, 2, 4) configuration
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93073 : ℝ) / 2000000)

def configuration (b l : ℝ) (P Q : Point) (R : Fin 4 → Point) : Fin 10 → Point :=
  Fin.append ![ptD, ptC, ptE l, ptB b, P, Q] R

structure Frame where
  b : ℝ
  l : ℝ
  P : Point
  Q : Point
  right : Fin 4 → Point
  bottom_pos : 0 < b
  bottom_half : b ≤ 1 / 2
  left_pos : 0 < l
  left_lt : l < 1
  p_mem : P ∈ unitSquare
  q_mem : Q ∈ unitSquare
  right_mem : ∀ i, right i ∈ unitSquare
  p_central : IsCentral b P
  q_central : IsCentral b Q
  right_sign : ∀ i, IsRight b (right i)
  floor : τ ≤ minTriangleArea (configuration b l P Q right)

/-- Extract the two central points and four right points at the competitive floor. -/
theorem frame_exists {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hmin : τ ≤ minTriangleArea P) (hcount : typeIICounts P = (1, 2, 4)) : Nonempty Frame := by
  classical
  obtain ⟨⟨l, b, U, V, W, X, Y, Z, hb, hb₁, hl, hl₁, hU, hV, hW, hX, hY, hZ, -, -, rfl⟩, hb₂⟩ := hII
  let Q := typeIIConfig l b U V W X Y Z
  have hCentral : (centralLabels b Q).card = 2 := congrArg (fun u => u.2.1) hcount
  have hRight : (rightLabels b Q).card = 4 := congrArg (fun u => u.2.2) hcount
  have hs (i : Fin 10) : Q i ∈ unitSquare := by
    fin_cases i
    · exact ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, hl.le, hl₁.le⟩
    · exact ⟨hb.le, hb₁.le, le_rfl, zero_le_one⟩
    all_goals assumption
  let a := (centralLabels b Q).orderEmbOfFin hCentral
  let r := (rightLabels b Q).orderEmbOfFin hRight
  have ac (i : Fin 2) : a i ∈ centralLabels b Q := Finset.orderEmbOfFin_mem _ _ i
  have ar (i : Fin 4) : r i ∈ rightLabels b Q := Finset.orderEmbOfFin_mem _ _ i
  have asg (i : Fin 2) : IsCentral b (Q (a i)) := (Finset.mem_filter.mp (ac i)).2
  have rsg (i : Fin 4) : IsRight b (Q (r i)) := (Finset.mem_filter.mp (ar i)).2
  have ca (i : Fin 2) : a i ≠ 3 ∧ a i ≠ 1 ∧ a i ≠ 0 := by
    simpa [otherLabels] using (Finset.mem_filter.mp (ac i)).1
  have cr (i : Fin 4) : r i ≠ 3 ∧ r i ≠ 1 ∧ r i ≠ 0 := by
    simpa [otherLabels] using (Finset.mem_filter.mp (ar i)).1
  have EB : sarea ptD (ptB b) (Q 2) < 0 := by
    change sarea ptD (ptB b) (ptE l) < 0
    rw [show sarea ptD (ptB b) (ptE l) = -(b * (1 - l)) by unfold ptD ptB ptE sarea; ring]
    exact neg_neg_of_pos (mul_pos hb (sub_pos.mpr hl₁))
  have ca₂ (i : Fin 2) : a i ≠ 2 := by
    intro e
    have hh := (asg i).1
    rw [e] at hh
    exact lt_asymm hh EB
  have cr₂ (i : Fin 4) : r i ≠ 2 := by
    intro e
    have hh := rsg i
    rw [e] at hh
    change sarea (ptB b) ptC (ptE l) < 0 at hh
    have er : sarea (ptB b) ptC (ptE l) = b + l * (1 - b) := by unfold ptB ptC ptE sarea; ring
    linarith only [hh, er, hb, mul_nonneg hl.le (sub_nonneg.mpr hb₁.le)]
  have car (i : Fin 2) (j : Fin 4) : a i ≠ r j := by
    intro e
    have hh := (asg i).2.1
    rw [e] at hh
    exact lt_asymm hh (rsg j)
  let left : Fin 6 → Fin 10 := ![0, 1, 2, 3, a 0, a 1]
  let indices := Fin.append left r
  have hi : Function.Injective indices := by
    apply Fin.append_injective_iff.mpr
    refine ⟨?_, r.injective, ?_⟩
    · rw [← List.nodup_ofFn]
      simp [left, List.ofFn_succ, (ca _).1.symm, (ca _).2.1.symm, (ca _).2.2.symm, (ca₂ _).symm, a.injective.eq_iff]
    · intro i j
      fin_cases i
      exacts [(cr j).2.2.symm, (cr j).2.1.symm, (cr₂ j).symm, (cr j).1.symm, car 0 j, car 1 j]
  have hq (i : Fin 10) : configuration b l (Q (a 0)) (Q (a 1)) (Q ∘ r) i = Q (indices i) := by
    refine Fin.addCases (m := 6) (n := 4) (fun k => ?_) (fun k => ?_) i
    · fin_cases k <;> rfl
    · simp [configuration, indices]
  exact ⟨⟨b, l, Q (a 0), Q (a 1), Q ∘ r, hb, hb₂, hl, hl₁,
    hs _, hs _, fun i => hs _, asg 0, asg 1, rsg, min_sub hmin _ indices (by decide) hi hq⟩⟩

namespace Frame

variable (F : Frame)

def C (_F : Frame) : Point := ptC
def D (_F : Frame) : Point := ptD
def B : Point := ptB F.b
def E : Point := ptE F.l
def vertices : Fin 10 → Point := configuration F.b F.l F.P F.Q F.right

theorem bottom_lt : F.b < 1 := by linarith only [F.bottom_half]

theorem ordinary_floor : 93 / 2000 ≤ minTriangleArea F.vertices :=
  (by norm_num : (93 / 2000 : ℝ) ≤ τ).trans F.floor

theorem nonzero (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (F.vertices i) (F.vertices j) (F.vertices k) ≠ 0 :=
  sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) i j k hij hjk hik

theorem signed (i j k : Fin 10) (h : 0 < sarea (F.vertices i) (F.vertices j) (F.vertices k)) :
    σ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) := by
  have hij : i ≠ j := by rintro rfl; rw [sarea_self₁₂] at h; exact h.false
  have hjk : j ≠ k := by rintro rfl; rw [sarea_self₂₃] at h; exact h.false
  have hik : i ≠ k := by rintro rfl; rw [sarea_self₁₃] at h; exact h.false
  have h₀ := two_le_abs (area_of_le_min F.ordinary_floor i j k hij hjk hik)
  rw [abs_of_pos h] at h₀
  linarith only [h₀]

@[simp] theorem vertices_right (i : Fin 4) : F.vertices (Fin.natAdd 6 i) = F.right i := by
  simp [vertices, configuration]

theorem dEB : 0 < sarea F.D F.E F.B := by
  rw [show sarea F.D F.E F.B = F.b * (1 - F.l) by unfold D E B ptD ptE ptB sarea; ring]
  exact mul_pos F.bottom_pos (sub_pos.mpr F.left_lt)

theorem bq_floor : σ ≤ F.b * (1 - F.l) := by
  have h := F.signed 0 2 3 F.dEB
  change σ ≤ sarea F.D F.E F.B at h
  rwa [show sarea F.D F.E F.B = F.b * (1 - F.l) by unfold D E B ptD ptE ptB sarea; ring] at h

theorem bottom_floor : σ ≤ F.b := by
  linarith only [F.bq_floor, mul_nonneg F.bottom_pos.le F.left_pos.le]

theorem right_area (T : Point) : sarea F.C F.B T = T.1 - F.b - (1 - F.b) * T.2 := by
  unfold C B ptC ptB sarea
  ring

theorem right_ccw (i : Fin 4) : 0 < sarea F.C F.B (F.right i) := by
  rw [sarea_swap₁₂ F.B F.C]
  exact neg_pos.mpr (F.right_sign i)

theorem right_x (i : Fin 4) : F.b < (F.right i).1 := by
  have h := F.right_ccw i
  rw [F.right_area] at h
  linarith only [h, mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (F.right_mem i).2.2.1]

theorem right_subset (i : Fin 4) : F.right i ∈ convexHull ℝ ({F.C, F.B, (1, 0)} : Set Point) :=
  right_mem_TR F.bottom_lt (F.right_mem i) (F.right_sign i)

end Frame

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
