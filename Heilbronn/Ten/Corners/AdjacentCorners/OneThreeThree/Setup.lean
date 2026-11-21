module

public import Heilbronn.Ten.Corners.AdjacentCorners.Counts
public import Heilbronn.Ten.Hulls.ClusteredTriangle
public import Heilbronn.Ten.Hulls.DistributedMesh
public import Heilbronn.Ten.Hulls.QuadrilateralThree.Geometry

/-!
# The labeled (1,3,3) adjacent-corner configuration
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)

def configuration (b l : ℝ) (center right : Fin 3 → Point) : Fin 10 → Point :=
  Fin.append ![ptD, ptE l, ptB b, ptC, center 0, center 1, center 2] right

/-- The ten actual points, with the central mesh already in its prescribed order. -/
structure Frame where
  b : ℝ
  l : ℝ
  center : Fin 3 → Point
  right : Fin 3 → Point
  bottom_pos : 0 < b
  bottom_half : b ≤ 1 / 2
  left_pos : 0 < l
  left_lt : l < 1
  center_mem : ∀ i, center i ∈ unitSquare
  right_mem : ∀ i, right i ∈ unitSquare
  center_sign : ∀ i, IsCentral b (center i)
  right_sign : ∀ i, IsRight b (right i)
  floor : τ ≤ minTriangleArea (configuration b l center right)
  mesh : MeshLabelled ptD (ptB b) ptC (center 0) (center 1) (center 2)

theorem frame_exists {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hmin : τ ≤ minTriangleArea P) (hcount : typeIICounts P = (1, 3, 3)) : Nonempty Frame := by
  classical
  obtain ⟨⟨l, b, U, V, W, X, Y, Z, hb, hb₁, hl, hl₁, hU, hV, hW, hX, hY, hZ, -, -, rfl⟩, hb₂⟩ := hII
  let Q := typeIIConfig l b U V W X Y Z
  have nC : (centralLabels b Q).card = 3 := congrArg (fun u => u.2.1) hcount
  have nR : (rightLabels b Q).card = 3 := congrArg (fun u => u.2.2) hcount
  have sq (i : Fin 10) : Q i ∈ unitSquare := by
    fin_cases i
    · exact ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, hl.le, hl₁.le⟩
    · exact ⟨hb.le, hb₁.le, le_rfl, zero_le_one⟩
    all_goals assumption
  let c := (centralLabels b Q).orderEmbOfFin nC
  let r := (rightLabels b Q).orderEmbOfFin nR
  have mc (i : Fin 3) : c i ∈ centralLabels b Q := Finset.orderEmbOfFin_mem _ _ i
  have mr (i : Fin 3) : r i ∈ rightLabels b Q := Finset.orderEmbOfFin_mem _ _ i
  have cs (i : Fin 3) : IsCentral b (Q (c i)) := (Finset.mem_filter.mp (mc i)).2
  have rs (i : Fin 3) : IsRight b (Q (r i)) := (Finset.mem_filter.mp (mr i)).2
  have cn (i : Fin 3) : c i ≠ 3 ∧ c i ≠ 1 ∧ c i ≠ 0 := by
    simpa [otherLabels] using (Finset.mem_filter.mp (mc i)).1
  have rn (i : Fin 3) : r i ≠ 3 ∧ r i ≠ 1 ∧ r i ≠ 0 := by
    simpa [otherLabels] using (Finset.mem_filter.mp (mr i)).1
  have ec : sarea ptD (ptB b) (Q 2) < 0 := by
    change sarea ptD (ptB b) (ptE l) < 0
    rw [show sarea ptD (ptB b) (ptE l) = -(b * (1 - l)) by unfold ptD ptB ptE sarea; ring]
    exact neg_neg_of_pos (mul_pos hb (sub_pos.mpr hl₁))
  have ce (i : Fin 3) : c i ≠ 2 := by
    intro h
    have e := (cs i).1
    rw [h] at e
    exact lt_asymm e ec
  have re (i : Fin 3) : r i ≠ 2 := by
    intro h
    have e := rs i
    rw [h] at e
    change sarea (ptB b) ptC (ptE l) < 0 at e
    have eq : sarea (ptB b) ptC (ptE l) = b + (1 - b) * l := by unfold ptB ptC ptE sarea; ring
    linarith only [e, eq, hb, mul_nonneg (sub_nonneg.mpr hb₁.le) hl.le]
  have cr (i j : Fin 3) : c i ≠ r j := by
    intro e
    have hh := (cs i).2.1
    rw [e] at hh
    exact lt_asymm hh (rs j)
  let M : Fin 3 → Point := Q ∘ c
  have dbc : sarea ptD (ptB b) ptC = 1 := by unfold ptD ptB ptC sarea; ring
  have sub : τ ≤ minTriangleArea ![ptD, ptB b, ptC, M 0, M 1, M 2] := by
    apply min_sub hmin _ ![0, 3, 1, c 0, c 1, c 2] (by decide) _ (fun i => by fin_cases i <;> rfl)
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, (cn _).1.symm, (cn _).2.1.symm, (cn _).2.2.symm, c.injective.eq_iff]
  have dist : Distributed ptD (ptB b) ptC (M 0) (M 1) (M 2) := by
    by_contra h
    have cc := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl (cs 0)) (Or.inl (cs 1))
      (Or.inl (cs 2)) h
    rw [triangleArea_eq, dbc, abs_one] at cc
    change minTriangleArea ![ptD, ptB b, ptC, M 0, M 1, M 2] < _ at cc
    linarith only [cc, sub]
  obtain ⟨e, emesh⟩ := DistributedMesh.exists_labelled (X := M) (by rw [dbc]; norm_num) dist
    (lt_of_lt_of_le (by norm_num) sub)
  let L : Fin 7 → Fin 10 := ![0, 2, 3, 1, c (e 0), c (e 1), c (e 2)]
  let indices : Fin 10 → Fin 10 := Fin.append L r
  have inj : Function.Injective indices := by
    refine Fin.append_injective_iff.mpr ⟨?_, r.injective, ?_⟩
    · rw [← List.nodup_ofFn]
      simp [L, List.ofFn_succ, (cn _).1.symm, (cn _).2.1.symm, (cn _).2.2.symm, (ce _).symm,
        c.injective.eq_iff, e.injective.eq_iff]
    · intro i j
      fin_cases i
      · exact (rn j).2.2.symm
      · exact (re j).symm
      · exact (rn j).1.symm
      · exact (rn j).2.1.symm
      · exact cr (e 0) j
      · exact cr (e 1) j
      · exact cr (e 2) j
  have fl : τ ≤ minTriangleArea (configuration b l (M ∘ e) (Q ∘ r)) := by
    apply min_sub hmin _ indices (by decide) inj
    intro i
    refine Fin.addCases (m := 7) (n := 3) (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> rfl
    · simp [configuration, indices, Q]
  exact ⟨⟨b, l, M ∘ e, Q ∘ r, hb, hb₂, hl, hl₁, fun i => sq _, fun i => sq _, fun i => cs (e i),
    rs, fl, emesh⟩⟩

namespace Frame

variable (F : Frame)

def D (_F : Frame) : Point := ptD
def E : Point := ptE F.l
def B : Point := ptB F.b
def C (_F : Frame) : Point := ptC
def X : Point := F.center 0
def Y : Point := F.center 1
def Z : Point := F.center 2
def H : Point := F.right 0
def G : Point := F.right 1
def R : Point := F.right 2

def vertices : Fin 10 → Point := configuration F.b F.l F.center F.right

theorem bottom_lt : F.b < 1 := by linarith only [F.bottom_half]

theorem d_b_c : sarea F.D F.B F.C = 1 := by unfold D B C ptD ptB ptC sarea; ring

theorem d_b_c_pos : 0 < sarea F.D F.B F.C := by rw [F.d_b_c]; norm_num

theorem nonzero (i j k : Fin 10) (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide)
    (hik : i ≠ k := by decide) : sarea (F.vertices i) (F.vertices j) (F.vertices k) ≠ 0 :=
  sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) i j k hij hjk hik

theorem signed (i j k : Fin 10) (h : 0 < sarea (F.vertices i) (F.vertices j) (F.vertices k)) :
    σ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) := by
  have hij : i ≠ j := by rintro rfl; rw [sarea_self₁₂] at h; exact h.false
  have hjk : j ≠ k := by rintro rfl; rw [sarea_self₂₃] at h; exact h.false
  have hik : i ≠ k := by rintro rfl; rw [sarea_self₁₃] at h; exact h.false
  have a := sarea_ge_of_le_min_of_pos (by norm_num : 0 < τ) F.floor i j k h hij hjk hik
  change 2 * τ ≤ sarea (F.vertices i) (F.vertices j) (F.vertices k) at a
  linarith only [a]

theorem d_e_b : 0 < sarea F.D F.E F.B := by
  rw [show sarea F.D F.E F.B = F.b * (1 - F.l) by unfold D E B ptD ptE ptB sarea; ring]
  exact mul_pos F.bottom_pos (sub_pos.mpr F.left_lt)

theorem bq_floor : σ ≤ F.b * (1 - F.l) := by
  have h := F.signed 0 1 2 F.d_e_b
  change σ ≤ sarea F.D F.E F.B at h
  rwa [show sarea F.D F.E F.B = F.b * (1 - F.l) by unfold D E B ptD ptE ptB sarea; ring] at h

theorem bottom_floor : σ ≤ F.b := by
  linarith only [F.bq_floor, mul_nonneg F.bottom_pos.le F.left_pos.le]

@[simp] theorem vertices_right (i : Fin 3) : F.vertices (Fin.natAdd 7 i) = F.right i := by
  simp [vertices, configuration]

theorem right_ccw (i : Fin 3) : 0 < sarea F.C F.B (F.right i) := by
  rw [sarea_swap₁₂ F.B F.C]
  exact neg_pos.mpr (F.right_sign i)

theorem right_area (T : Point) : sarea F.C F.B T = T.1 - F.b - (1 - F.b) * T.2 := by
  unfold C B ptC ptB sarea
  ring

theorem right_x (i : Fin 3) : F.b < (F.right i).1 := by
  have h := F.right_ccw i
  rw [F.right_area] at h
  linarith only [h, mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (F.right_mem i).2.2.1]

theorem right_subset (i : Fin 3) : F.right i ∈ convexHull ℝ ({F.C, F.B, (1, 0)} : Set Point) :=
  right_mem_TR F.bottom_lt (F.right_mem i) (F.right_sign i)

theorem square (i : Fin 10) : F.vertices i ∈ unitSquare := by
  refine Fin.addCases (m := 7) (n := 3) (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · exact ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, F.left_pos.le, F.left_lt.le⟩
    · exact ⟨F.bottom_pos.le, F.bottom_lt.le, le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    exacts [F.center_mem 0, F.center_mem 1, F.center_mem 2]
  · rw [F.vertices_right]; exact F.right_mem j

/-- Right labels may be permuted independently of the central mesh. -/
def reorder (r : Fin 3 → Fin 3) (hr : Function.Injective r) : Frame :=
  { F with
    right := F.right ∘ r
    right_mem := fun i => F.right_mem (r i)
    right_sign := fun i => F.right_sign (r i)
    floor := by
      let g : Fin 10 → Fin 10 := Fin.append (Fin.castAdd 3) (Fin.natAdd 7 ∘ r)
      have hg : Function.Injective g := by
        refine Fin.append_injective_iff.mpr
          ⟨Fin.castAdd_injective 7 3, (Fin.natAdd_injective 3 7).comp hr, ?_⟩
        intro i j hn
        have e := congrArg Fin.val hn
        simp at e
        omega
      apply min_sub F.floor _ g (by decide) hg
      intro i
      refine Fin.addCases (m := 7) (n := 3) (fun j => ?_) (fun j => ?_) i
      · simp [configuration, g]
      · simp [configuration, g] }

end Frame

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
