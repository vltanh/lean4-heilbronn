module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.OuterFans
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.FanCaps

/-!
# The one possible fan placement
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame}

/-- The mesh and the forced occupancies in the three fans from D. -/
structure Placement (F : Frame) : Prop where
  mesh : Mesh F
  lower : InTriangle F.P F.D F.B (Y F)
  middle : InTriangle (Z F) F.D (Y F) (X F)
  upper : InTriangle F.Q F.D (X F) F.C

private theorem central_swapped_floor (F : Frame) :
    (93073 : ℝ) / 2000000 ≤ minTriangleArea (configuration F.b F.l F.Q F.P F.right) := by
  let r : Fin 6 → Fin 10 := ![0, 1, 2, 3, 5, 4]
  let g : Fin 10 → Fin 10 := Fin.append (m := 6) (n := 4) r (Fin.natAdd 6)
  have h : Function.Injective g := by
    apply Fin.append_injective_iff.mpr
    refine ⟨by decide +kernel, Fin.natAdd_injective 4 6, ?_⟩
    intro i j e
    have e' := congrArg Fin.val e
    fin_cases i <;> simp [r] at e' <;> omega
  apply min_sub F.floor _ g (by decide) h
  intro i
  refine Fin.addCases (m := 6) (n := 4) (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> rfl
  · simp only [configuration, g, Fin.append_right]

private def swapCentral (F : Frame) : Frame :=
  { F with
    P := F.Q
    Q := F.P
    p_mem := F.q_mem
    q_mem := F.p_mem
    p_central := F.q_central
    q_central := F.p_central
    floor := central_swapped_floor F }

/-- Relabel the central pair so the lower and upper fans have fixed names. -/
theorem placement_exists (M : Mesh F) : ∃ G : Frame, Placement G := by
  have caps := fan_caps M
  have z : InTriangle (Z F) F.D (Y F) (X F) := by
    rcases z_fan_cases M with hl | hm | hu
    · exact (z_not_lower M hl).elim
    · exact hm
    · exact (z_not_upper M hu).elim
  have p := central_fan_cases M F.p_central (F.nonzero 0 8 4 (by decide) (by decide) (by decide))
    (F.nonzero 0 7 4 (by decide) (by decide) (by decide))
  have q := central_fan_cases M F.q_central (F.nonzero 0 8 5 (by decide) (by decide) (by decide))
    (F.nonzero 0 7 5 (by decide) (by decide) (by decide))
  have p' : InTriangle F.P F.D F.B (Y F) ∨ InTriangle F.P F.D (X F) F.C := by
    rcases p with pl | pm | pu
    · exact Or.inl pl
    · exact (two_in_fan_impossible F 0 8 7 4 9 caps.2.1 (by decide) pm z).elim
    · exact Or.inr pu
  have q' : InTriangle F.Q F.D F.B (Y F) ∨ InTriangle F.Q F.D (X F) F.C := by
    rcases q with ql | qm | qu
    · exact Or.inl ql
    · exact (two_in_fan_impossible F 0 8 7 5 9 caps.2.1 (by decide) qm z).elim
    · exact Or.inr qu
  rcases p' with pl | pu <;> rcases q' with ql | qu
  · exact (two_in_fan_impossible F 0 3 8 4 5 caps.1 (by decide) pl ql).elim
  · exact ⟨F, M, pl, z, qu⟩
  · exact ⟨swapCentral F, M, ql, z, pu⟩
  · exact (two_in_fan_impossible F 0 7 1 4 5 caps.2.2 (by decide) pu qu).elim

/-- Every competitive triangular right hull admits the prescribed labels. -/
theorem right_triangle_placement (T : RightTriangle F) : ∃ G : Frame, Placement G := by
  obtain ⟨G, M⟩ := mesh_exists F T
  exact placement_exists M

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
