module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.SignGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Boxes

/-!
# The complete orientation catalogue for the eleven certificate leaves
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral

open Nine.TypeII Nine.CornerFamilies

/-- Actual labels in the certificate order D, E, P, B, C, X, Y, Z. -/
def vertices (F : Frame) : Fin 8 → Point := ![ptD, F.E, F.P, F.B, ptC, F.X, F.Y, F.Z]

def signedArea (F : Frame) (t : Triple) : ℝ := sarea (vertices F t.1) (vertices F t.2.1) (vertices F t.2.2)

def commonSigns : List Triple :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4),
    (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4), (0, 1, 5), (0, 2, 5),
    (0, 3, 5), (4, 0, 5), (1, 2, 5), (1, 3, 5), (2, 3, 5), (3, 4, 5),
    (0, 1, 6), (0, 2, 6), (0, 3, 6), (4, 0, 6), (1, 2, 6), (1, 3, 6),
    (2, 3, 6), (3, 4, 6), (0, 1, 7), (0, 2, 7), (0, 3, 7), (4, 0, 7),
    (1, 2, 7), (1, 3, 7), (2, 3, 7), (3, 4, 7), (1, 4, 6), (4, 1, 5),
    (2, 4, 6), (2, 4, 7), (0, 5, 6), (0, 7, 5), (0, 7, 6), (1, 5, 6),
    (2, 5, 6), (2, 5, 7), (3, 5, 6), (3, 5, 7), (3, 6, 7), (4, 6, 5),
    (4, 7, 5), (4, 6, 7), (5, 6, 7)]

def leafSigns (s : Signs) : List Triple :=
  [oriented s.epsilon 1 4 7, oriented s.eta 4 2 5,
    oriented s.xi 1 (if s.epsilon then 6 else 5) 7, oriented s.delta 2 6 7,
    if s.epsilon then (1, 5, 7) else (1, 7, 6)]

/-- The four determinant signs distinguishing all sixteen leaves. -/
structure Signs.Realized (s : Signs) (F : Frame) : Prop where
  epsilon : realizes s.epsilon (sarea F.E ptC F.Z)
  eta : realizes s.eta (sarea ptC F.P F.X)
  xi : realizes s.xi (if s.epsilon then sarea F.E F.Y F.Z else sarea F.E F.X F.Z)
  delta : realizes s.delta (sarea F.P F.Y F.Z)

theorem common_positive (F : Frame) (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B)
    (H : LeftBounds F) (G : QuadCuts F) :
    ∀ t ∈ commonSigns, 0 < signedArea F t := by
  obtain ⟨_, _, _, dzy, bxz, cyx, zxy, dzx, bxy, cyz, dxy, byz, czx⟩ := mesh_ccw F.dbc_pos F.mesh
  have DEP := shape.1
  have DEB := F.dEB
  have DEC := F.dEC_pos
  have DPB : 0 < sarea ptD F.P F.B := by rw [sarea_swap₂₃]; exact neg_pos.mpr F.left
  have DPC := F.dPC
  have DBC := F.dbc_pos
  have EPB := shape.2.1
  have EPC : 0 < sarea F.E F.P ptC := by rw [sarea_swap₂₃]; exact neg_pos.mpr (F.p_below_EC H)
  have EBC := F.eBC_pos
  have PBC : 0 < sarea F.P F.B ptC := by rw [sarea_cycle ptC F.P F.B, sarea_cycle F.B ptC F.P]; exact F.bCP
  have TYPES (T : Point) (h : IsCentral F.b T) :
      0 < sarea ptD F.E T ∧ 0 < sarea ptD F.P T ∧ 0 < sarea ptD F.B T ∧ 0 < sarea ptC ptD T ∧
      0 < sarea F.E F.P T ∧ 0 < sarea F.E F.B T ∧ 0 < sarea F.P F.B T ∧ 0 < sarea F.B ptC T :=
    ⟨F.dE_central h, F.dP_central h, h.1, h.2.2, F.eP_central shape H h, F.eB_central h, F.pB_central h, h.2.1⟩
  obtain ⟨DEX, DPX, DBX, CDX, EPX, EBX, PBX, BCX⟩ := TYPES F.X F.centralX
  obtain ⟨DEY, DPY, DBY, CDY, EPY, EBY, PBY, BCY⟩ := TYPES F.Y F.centralY
  obtain ⟨DEZ, DPZ, DBZ, CDZ, EPZ, EBZ, PBZ, BCZ⟩ := TYPES F.Z F.centralZ
  have ECY := G.ecY
  have CEX : 0 < sarea ptC F.E F.X := by rw [sarea_swap₁₂]; exact neg_pos.mpr G.ecX
  have PCY : 0 < sarea F.P ptC F.Y := by rw [sarea_swap₁₂]; exact neg_pos.mpr G.cpY
  have PCZ : 0 < sarea F.P ptC F.Z := by rw [sarea_swap₁₂]; exact neg_pos.mpr G.cpZ
  have EXY := F.e_ray_comparison F.centralX F.Y_square G.ecX G.ecY
  have PXY := F.pXY
  have PXZ := F.pXZ G
  have XYZ : 0 < sarea F.X F.Y F.Z := by rw [sarea_cycle F.Z F.X F.Y]; exact zxy
  intro t ht
  simp only [commonSigns, List.mem_cons, List.not_mem_nil, or_false] at ht
  repeat' rcases ht with rfl | ht
  all_goals simpa [signedArea, vertices] using ‹0 < sarea _ _ _›

theorem realized_positive (F : Frame) (s : Bool) (a b c : Fin 8)
    (h : realizes s (signedArea F (a, b, c))) : 0 < signedArea F (oriented s a b c) := by
  cases s
  · unfold realizes at h
    simp only [oriented, signedArea, Bool.false_eq_true, ite_false] at h ⊢
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  · exact h

theorem leaf_positive (F : Frame) (G : QuadCuts F) (s : Signs) (h : s.Realized F) :
    ∀ t ∈ leafSigns s, 0 < signedArea F t := by
  intro t ht
  simp only [leafSigns, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact realized_positive F _ 1 4 7 h.epsilon
  · exact realized_positive F _ 4 2 5 h.eta
  · apply realized_positive
    cases he : s.epsilon
    · simpa [he, signedArea, vertices] using h.xi
    · simpa [he, signedArea, vertices] using h.xi
  · exact realized_positive F _ 2 6 7 h.delta
  · cases he : s.epsilon
    · have ez : sarea F.E ptC F.Z < 0 := by simpa [he, realizes] using h.epsilon
      simpa [he, signedArea, vertices] using F.e_ray_comparison F.centralZ F.Y_square ez G.ecY
    · have ez : 0 < sarea F.E ptC F.Z := by simpa [he, realizes] using h.epsilon
      simpa [he, signedArea, vertices] using F.e_ray_comparison F.centralX F.Z_square G.ecX ez

theorem sign_catalogue (F : Frame) (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B)
    (H : LeftBounds F) (G : QuadCuts F) (s : Signs) (h : s.Realized F) :
    ∀ t ∈ commonSigns ++ leafSigns s, 0 < signedArea F t := by
  intro t ht
  exact (List.mem_append.mp ht).elim (common_positive F shape H G t) (leaf_positive F G s h t)

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral
