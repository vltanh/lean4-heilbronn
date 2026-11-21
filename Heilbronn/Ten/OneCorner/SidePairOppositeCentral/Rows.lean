module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Traces

/-! Checking the nonnegative factors for the three opposite side cap rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Cert Expr Cover SignTrace
open Nine.QuadrilateralHull (ConvexQuad InQuad)
open Nine.OppositeCorners (abs_sarea_ge ge_of_abs_ge)

local notation "s" => (93 / 1000 : ℝ)

set_option maxRecDepth 4096
set_option maxHeartbeats 0


theorem C0_impossible {x : ℕ → ℝ} (p : Placement false x)
    (hInitial : AllHold (SFact.Holds (physicalPoint x)) initialC0) : False := by
  obtain ⟨hx, hAffine⟩ := p.box_and_affine
  have signs := traceC0 p hx hInitial
  apply rowC0_false x hx
  simp only [factorsC0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orientation_nonnegative p (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 3) (b := 4) (c := 9)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (3, 4, 9)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 2) (c := 6)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (1, 2, 6)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 4) (c := 9)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (1, 4, 9)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (1, 6, 9)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 2) (c := 4)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 2, 4)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 2) (c := 7)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 2, 7)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 4, 6)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 7, 8)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 2) (b := 3) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (2, 3, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 3) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (3, 7, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (1, 4, 6)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 1) (c := 3)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (0, 1, 3)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 1) (c := 9)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (0, 1, 9)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (0, 1, 6)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (0, 6, 8)) (sg := false) signs (by decide +kernel)).le
  · have h := occupied_triangle_cost p (by decide : (2 : Fin 10) ≠ 7) (by decide : (7 : Fin 10) ≠ 3) (by decide : (2 : Fin 10) ≠ 3) (by decide : (2 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) (by decide : (3 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have e : sarea (cloud x 2) (cloud x 7) (cloud x 3) = -(sarea (cloud x 2) (cloud x 3) (cloud x 7)) := by unfold sarea; ring
    rw [e] at h
    simp only [eval_minus, eval_zero, zero_sub, eval_tri, eval_k, threshold, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div]
    exact sub_nonneg.mpr h
  · exact affine_nonnegative p hx hAffine 0
  · exact affine_nonnegative p hx hAffine 1
  · exact affine_nonnegative p hx hAffine 12
  · exact affine_nonnegative p hx hAffine 13
  · exact affine_nonnegative p hx hAffine 14
  · exact affine_nonnegative p hx hAffine 15
  · exact affine_nonnegative p hx hAffine 16
  · exact affine_nonnegative p hx hAffine 17
  · exact affine_nonnegative p hx hAffine 18
  · exact affine_nonnegative p hx hAffine 19
  · exact affine_nonnegative p hx hAffine 2
  · exact affine_nonnegative p hx hAffine 20
  · exact affine_nonnegative p hx hAffine 21
  · exact affine_nonnegative p hx hAffine 22
  · exact affine_nonnegative p hx hAffine 23
  · exact affine_nonnegative p hx hAffine 24
  · exact affine_nonnegative p hx hAffine 25
  · exact affine_nonnegative p hx hAffine 26
  · exact affine_nonnegative p hx hAffine 27
  · exact affine_nonnegative p hx hAffine 28
  · exact affine_nonnegative p hx hAffine 29
  · exact affine_nonnegative p hx hAffine 3
  · exact affine_nonnegative p hx hAffine 30
  · exact affine_nonnegative p hx hAffine 31
  · exact affine_nonnegative p hx hAffine 32
  · exact affine_nonnegative p hx hAffine 33
  · exact affine_nonnegative p hx hAffine 4
  · exact affine_nonnegative p hx hAffine 5
  · exact affine_nonnegative p hx hAffine 6
  · exact affine_nonnegative p hx hAffine 7
  · simpa [threshold] using sub_nonneg.mpr (p.left_cap_factors).1
  · simpa [threshold] using sub_nonneg.mpr (p.left_cap_factors).2
  · have hq : ConvexQuad (cloud x 3) (cloud x 4) (cloud x 2) (cloud x 7) := ⟨(Bracket.read_sound (b := (3, 4, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 4)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 5) (cloud x 3) (cloud x 4) (cloud x 2) (cloud x 7) := ⟨(Bracket.read_sound (b := (3, 4, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 5)) (sg := true) signs (by decide +kernel))⟩
    have hi1 : InQuad (cloud x 8) (cloud x 3) (cloud x 4) (cloud x 2) (cloud x 7) := ⟨(Bracket.read_sound (b := (3, 4, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.two_support (by norm_num : 0 < s) hq hi0 hi1 (Heilbronn.min_sub p.doubled ![(cloud x 3), (cloud x 4), (cloud x 7), (cloud x 2), (cloud x 5), (cloud x 8)] ![3, 4, 7, 2, 5, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper0_DFP hx
    have h := support_from_upperY (Bracket.read_sound (b := (3, 4, 2)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 3) (cloud x 4) (cloud x 0) (cloud x 8) := ⟨(Bracket.read_sound (b := (3, 4, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 0, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 8, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 3, 4)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 5) (cloud x 3) (cloud x 4) (cloud x 0) (cloud x 8) := ⟨(Bracket.read_sound (b := (3, 4, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 8, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 3, 5)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 3), (cloud x 4), (cloud x 8), (cloud x 0), (cloud x 5)] ![3, 4, 8, 0, 5] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper0_DFQ hx
    have h := support_from_upperY (Bracket.read_sound (b := (3, 4, 0)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 3) (cloud x 9) (cloud x 0) (cloud x 7) := ⟨(Bracket.read_sound (b := (3, 9, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 0, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 9)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (3 : Fin 10) ≠ 0) (by decide : (0 : Fin 10) ≠ 7) (by decide : (3 : Fin 10) ≠ 7) (by decide : (3 : Fin 10) ≠ 8) (by decide : (0 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (3, 0, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := ge_of_abs_ge (abs_sarea_ge p.doubled 9 0 7 (by decide : (9 : Fin 10) ≠ 0) (by decide : (0 : Fin 10) ≠ 7) (by decide : (9 : Fin 10) ≠ 7)) (Bracket.read_sound (b := (9, 0, 7)) (sg := true) signs (by decide +kernel)).le
    have hs := QuadrilateralSupport.one_opposite_support (by norm_num : 0 < s) hq (Or.inl ⟨ho0, ho1⟩)
    have hu := upper0_DRO hx
    have h := support_from_upperX (Bracket.read_sound (b := (3, 9, 7)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 4) (cloud x 9) (cloud x 1) (cloud x 0) := ⟨(Bracket.read_sound (b := (4, 9, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 1, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 4)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 4, 9)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (4 : Fin 10) ≠ 1) (by decide : (1 : Fin 10) ≠ 0) (by decide : (4 : Fin 10) ≠ 0) (by decide : (4 : Fin 10) ≠ 6) (by decide : (1 : Fin 10) ≠ 6) (by decide : (0 : Fin 10) ≠ 6) ⟨(Bracket.read_sound (b := (4, 1, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 4, 6)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := ge_of_abs_ge (abs_sarea_ge p.doubled 9 1 0 (by decide : (9 : Fin 10) ≠ 1) (by decide : (1 : Fin 10) ≠ 0) (by decide : (9 : Fin 10) ≠ 0)) (Bracket.read_sound (b := (9, 1, 0)) (sg := true) signs (by decide +kernel)).le
    have hs := QuadrilateralSupport.one_opposite_support (by norm_num : 0 < s) hq (Or.inl ⟨ho0, ho1⟩)
    have hu := upper0_FRO hx
    have h := support_from_upperY (Bracket.read_sound (b := (4, 9, 1)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 0) (cloud x 4) (cloud x 9) (cloud x 1) := ⟨(Bracket.read_sound (b := (0, 4, 9)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 9, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 1, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 4)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 6) (cloud x 0) (cloud x 4) (cloud x 9) (cloud x 1) := ⟨(Bracket.read_sound (b := (0, 4, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 9, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 1, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 6)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 0), (cloud x 4), (cloud x 1), (cloud x 9), (cloud x 6)] ![0, 4, 1, 9, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper0_OFR hx
    have h := support_from_upperX (Bracket.read_sound (b := (0, 4, 1)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 0) (cloud x 7) (cloud x 3) (cloud x 1) := ⟨(Bracket.read_sound (b := (0, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 1, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 7)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 8) (cloud x 0) (cloud x 7) (cloud x 3) (cloud x 1) := ⟨(Bracket.read_sound (b := (0, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 1, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 0), (cloud x 7), (cloud x 1), (cloud x 3), (cloud x 8)] ![0, 7, 1, 3, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper0_OPH hx
    have h := support_from_upperY (Bracket.read_sound (b := (0, 7, 3)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 7) (cloud x 3) (cloud x 6) (cloud x 2) := ⟨(Bracket.read_sound (b := (7, 3, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 6, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (6, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 8) (cloud x 7) (cloud x 3) (cloud x 6) (cloud x 2) := ⟨(Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 6, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (6, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 7), (cloud x 3), (cloud x 2), (cloud x 6), (cloud x 8)] ![7, 3, 2, 6, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper0_PDC hx
    have h := support_from_upperY (Bracket.read_sound (b := (7, 3, 6)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 9) (cloud x 1) (cloud x 2) (cloud x 4) := ⟨(Bracket.read_sound (b := (9, 1, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 4)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 4, 9)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 9, 1)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := ge_of_abs_ge (abs_sarea_ge p.doubled 9 2 4 (by decide : (9 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 4) (by decide : (9 : Fin 10) ≠ 4)) (Bracket.read_sound (b := (9, 2, 4)) (sg := true) signs (by decide +kernel)).le
    have ho1 := occupied_triangle_cost p (by decide : (1 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 4) (by decide : (1 : Fin 10) ≠ 4) (by decide : (1 : Fin 10) ≠ 6) (by decide : (2 : Fin 10) ≠ 6) (by decide : (4 : Fin 10) ≠ 6) ⟨(Bracket.read_sound (b := (1, 2, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 4, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 1, 6)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_opposite_support (by norm_num : 0 < s) hq (Or.inr ⟨ho0, ho1⟩)
    have hu := upper0_RHF hx
    have h := support_from_upperY (Bracket.read_sound (b := (9, 1, 2)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 4) := ⟨(Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 4)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 7)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 5) (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 4) := ⟨(Bracket.read_sound (b := (2, 7, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 5)) (sg := true) signs (by decide +kernel))⟩
    have hi1 : InQuad (cloud x 8) (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 4) := ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have hv := two_quad_cost hq hi0 hi1 (Heilbronn.min_sub p.doubled ![(cloud x 2), (cloud x 7), (cloud x 3), (cloud x 4), (cloud x 5), (cloud x 8)] ![2, 7, 3, 4, 5, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    norm_num at hv ⊢
    exact hv
  · have hi0 : InQuad (cloud x 6) (cloud x 0) (cloud x 4) (cloud x 9) (cloud x 1) := ⟨(Bracket.read_sound (b := (0, 4, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 9, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 1, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 6)) (sg := true) signs (by decide +kernel))⟩
    have hv := one_quad_cost hi0 (Heilbronn.min_sub p.doubled ![(cloud x 0), (cloud x 4), (cloud x 9), (cloud x 1), (cloud x 6)] ![0, 4, 9, 1, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    norm_num at hv ⊢
    exact hv
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 7) (by decide) p.pCell).1
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 8) (by decide) p.qCell).1
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 7) (by decide) p.pCell).2
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 8) (by decide) p.qCell).2

theorem C1m_impossible {x : ℕ → ℝ} (p : Placement true x)
    (hInitial : AllHold (SFact.Holds (physicalPoint x)) initialC1m) : False := by
  obtain ⟨hx, hAffine⟩ := p.box_and_affine
  have signs := traceC1m p hx hInitial
  apply rowC1m_false x hx
  simp only [factorsC1m, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orientation_nonnegative p (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 4) (c := 9)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (1, 4, 9)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (1, 7, 9)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 2) (c := 7)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 2, 7)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 7, 8)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 2) (b := 3) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (2, 3, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 2) (b := 5) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (2, 5, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 3) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (3, 7, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 4) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (4, 7, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 4) (c := 5)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (1, 4, 5)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (1, 7, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 1) (c := 3)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (0, 1, 3)) (sg := false) signs (by decide +kernel)).le
  · have h : 347 / 500 < sarea (cloud x 1) (cloud x 0) (cloud x 7) := pair_triangle_cost ⟨(Bracket.read_sound (b := (1, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 7, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 1, 5)) (sg := true) signs (by decide +kernel))⟩ ⟨(Bracket.read_sound (b := (1, 0, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 1, 8)) (sg := true) signs (by decide +kernel))⟩ (Heilbronn.min_sub p.minArea ![(cloud x 1), (cloud x 0), (cloud x 7), (cloud x 5), (cloud x 8)] ![1, 0, 7, 5, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have e : sarea (cloud x 1) (cloud x 0) (cloud x 7) = x 0 * x 8 := by simp [cloud, physicalPoint, sarea]
    rw [e] at h
    have hH := p.anchors.2.2.1.le
    have hX : 0 ≤ x 8 := (p.inSquare 7).1
    norm_num
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hH) hX]
  · have h := occupied_triangle_cost p (by decide : (1 : Fin 10) ≠ 0) (by decide : (0 : Fin 10) ≠ 8) (by decide : (1 : Fin 10) ≠ 8) (by decide : (1 : Fin 10) ≠ 5) (by decide : (0 : Fin 10) ≠ 5) (by decide : (8 : Fin 10) ≠ 5) ⟨(Bracket.read_sound (b := (1, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 8, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 1, 5)) (sg := true) signs (by decide +kernel))⟩
    have e : sarea (cloud x 1) (cloud x 0) (cloud x 8) = x 0 * x 10 := by simp [cloud, physicalPoint, sarea]
    rw [e] at h
    have hH := p.anchors.2.2.1.le
    have hX : 0 ≤ x 10 := (p.inSquare 8).1
    norm_num
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hH) hX]
  · exact affine_nonnegative p hx hAffine 0
  · exact affine_nonnegative p hx hAffine 1
  · exact affine_nonnegative p hx hAffine 10
  · exact affine_nonnegative p hx hAffine 11
  · exact affine_nonnegative p hx hAffine 12
  · exact affine_nonnegative p hx hAffine 13
  · exact affine_nonnegative p hx hAffine 16
  · exact affine_nonnegative p hx hAffine 17
  · exact affine_nonnegative p hx hAffine 18
  · exact affine_nonnegative p hx hAffine 19
  · exact affine_nonnegative p hx hAffine 2
  · exact affine_nonnegative p hx hAffine 20
  · exact affine_nonnegative p hx hAffine 21
  · exact affine_nonnegative p hx hAffine 22
  · exact affine_nonnegative p hx hAffine 23
  · exact affine_nonnegative p hx hAffine 24
  · exact affine_nonnegative p hx hAffine 27
  · exact affine_nonnegative p hx hAffine 28
  · exact affine_nonnegative p hx hAffine 29
  · exact affine_nonnegative p hx hAffine 3
  · exact affine_nonnegative p hx hAffine 30
  · exact affine_nonnegative p hx hAffine 31
  · exact affine_nonnegative p hx hAffine 32
  · exact affine_nonnegative p hx hAffine 33
  · exact affine_nonnegative p hx hAffine 4
  · exact affine_nonnegative p hx hAffine 5
  · exact affine_nonnegative p hx hAffine 6
  · exact affine_nonnegative p hx hAffine 7
  · exact affine_nonnegative p hx hAffine 8
  · exact affine_nonnegative p hx hAffine 9
  · simpa [leftSupportFactor, threshold] using sub_nonneg.mpr p.leftCost
  · simpa [threshold] using sub_nonneg.mpr (p.left_cap_factors).1
  · simpa [threshold] using sub_nonneg.mpr (p.left_cap_factors).2
  · have hq : ConvexQuad (cloud x 2) (cloud x 3) (cloud x 4) (cloud x 1) := ⟨(Bracket.read_sound (b := (2, 3, 4)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 1, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 3)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 6) (cloud x 2) (cloud x 3) (cloud x 4) (cloud x 1) := ⟨(Bracket.read_sound (b := (2, 3, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 1, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 6)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 2), (cloud x 3), (cloud x 1), (cloud x 4), (cloud x 6)] ![2, 3, 1, 4, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_CDF hx
    have h := support_from_upperX (Bracket.read_sound (b := (2, 3, 1)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 2) (cloud x 3) (cloud x 9) (cloud x 0) := ⟨(Bracket.read_sound (b := (2, 3, 9)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 9, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 0, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 3)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (2 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 0) (by decide : (2 : Fin 10) ≠ 0) (by decide : (2 : Fin 10) ≠ 5) (by decide : (9 : Fin 10) ≠ 5) (by decide : (0 : Fin 10) ≠ 5) ⟨(Bracket.read_sound (b := (2, 9, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := occupied_triangle_cost p (by decide : (3 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 0) (by decide : (3 : Fin 10) ≠ 0) (by decide : (3 : Fin 10) ≠ 5) (by decide : (9 : Fin 10) ≠ 5) (by decide : (0 : Fin 10) ≠ 5) ⟨(Bracket.read_sound (b := (3, 9, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 3, 5)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.both_opposite_support (by norm_num : 0 < s) hq ho0 ho1
    have hu := upper1_CDR hx
    have h := support_from_upperX (Bracket.read_sound (b := (2, 3, 0)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 4) := ⟨(Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 4)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 7)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 8) (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 4) := ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 2), (cloud x 7), (cloud x 4), (cloud x 3), (cloud x 8)] ![2, 7, 4, 3, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_CPF hx
    have h := support_from_upperY (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 1) := ⟨(Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 1, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 7)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 8) (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 1) := ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 1, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 2), (cloud x 7), (cloud x 1), (cloud x 3), (cloud x 8)] ![2, 7, 1, 3, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_CPH hx
    have h := support_from_upperY (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 6) := ⟨(Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 6, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (6, 2, 7)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 8) (cloud x 2) (cloud x 7) (cloud x 3) (cloud x 6) := ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 6, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (6, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 2), (cloud x 7), (cloud x 6), (cloud x 3), (cloud x 8)] ![2, 7, 6, 3, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_CPZ hx
    have h := support_from_upperY (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 2) (cloud x 7) (cloud x 9) (cloud x 1) := ⟨(Bracket.read_sound (b := (2, 7, 9)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 9, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 1, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 7)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 8) (cloud x 2) (cloud x 7) (cloud x 9) (cloud x 1) := ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 9, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (9, 1, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 2), (cloud x 7), (cloud x 1), (cloud x 9), (cloud x 8)] ![2, 7, 1, 9, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_CPH hx
    have h := support_from_upperY (Bracket.read_sound (b := (2, 7, 9)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 2) (cloud x 8) (cloud x 1) (cloud x 0) := ⟨(Bracket.read_sound (b := (2, 8, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 1, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (2 : Fin 10) ≠ 1) (by decide : (1 : Fin 10) ≠ 0) (by decide : (2 : Fin 10) ≠ 0) (by decide : (2 : Fin 10) ≠ 5) (by decide : (1 : Fin 10) ≠ 5) (by decide : (0 : Fin 10) ≠ 5) ⟨(Bracket.read_sound (b := (2, 1, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := occupied_triangle_cost p (by decide : (8 : Fin 10) ≠ 1) (by decide : (1 : Fin 10) ≠ 0) (by decide : (8 : Fin 10) ≠ 0) (by decide : (8 : Fin 10) ≠ 5) (by decide : (1 : Fin 10) ≠ 5) (by decide : (0 : Fin 10) ≠ 5) ⟨(Bracket.read_sound (b := (8, 1, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 8, 5)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.both_opposite_support (by norm_num : 0 < s) hq ho0 ho1
    have hu := upper1_CQO hx
    have h := support_from_upperY (Bracket.read_sound (b := (2, 8, 1)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 3) (cloud x 4) (cloud x 1) (cloud x 8) := ⟨(Bracket.read_sound (b := (3, 4, 1)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 1, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 8, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 3, 4)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 6) (cloud x 3) (cloud x 4) (cloud x 1) (cloud x 8) := ⟨(Bracket.read_sound (b := (3, 4, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 1, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 8, 6)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 3, 6)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 3), (cloud x 4), (cloud x 8), (cloud x 1), (cloud x 6)] ![3, 4, 8, 1, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_DFH hx
    have h := support_from_upperX (Bracket.read_sound (b := (3, 4, 8)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 3) (cloud x 5) (cloud x 2) (cloud x 7) := ⟨(Bracket.read_sound (b := (3, 5, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (5, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 5)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (3 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 7) (by decide : (3 : Fin 10) ≠ 7) (by decide : (3 : Fin 10) ≠ 8) (by decide : (2 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (3, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := ge_of_abs_ge (abs_sarea_ge p.doubled 5 2 7 (by decide : (5 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 7) (by decide : (5 : Fin 10) ≠ 7)) (Bracket.read_sound (b := (5, 2, 7)) (sg := true) signs (by decide +kernel)).le
    have hs := QuadrilateralSupport.one_opposite_support (by norm_num : 0 < s) hq (Or.inl ⟨ho0, ho1⟩)
    have hu := upper1_DYC hx
    have h := support_from_upperX (Bracket.read_sound (b := (3, 5, 7)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 3) (cloud x 6) (cloud x 2) (cloud x 7) := ⟨(Bracket.read_sound (b := (3, 6, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (6, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 6)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (3 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 7) (by decide : (3 : Fin 10) ≠ 7) (by decide : (3 : Fin 10) ≠ 8) (by decide : (2 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (3, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := occupied_triangle_cost p (by decide : (6 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 7) (by decide : (6 : Fin 10) ≠ 7) (by decide : (6 : Fin 10) ≠ 8) (by decide : (2 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (6, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 6, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.both_opposite_support (by norm_num : 0 < s) hq ho0 ho1
    have hu := upper1_DZC hx
    have h := support_from_upperX (Bracket.read_sound (b := (3, 6, 7)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 4) (cloud x 0) (cloud x 2) (cloud x 7) := ⟨(Bracket.read_sound (b := (4, 0, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 4)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 4, 0)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (4 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 7) (by decide : (4 : Fin 10) ≠ 7) (by decide : (4 : Fin 10) ≠ 8) (by decide : (2 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (4, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 4, 8)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := ge_of_abs_ge (abs_sarea_ge p.doubled 0 2 7 (by decide : (0 : Fin 10) ≠ 2) (by decide : (2 : Fin 10) ≠ 7) (by decide : (0 : Fin 10) ≠ 7)) (Bracket.read_sound (b := (0, 2, 7)) (sg := true) signs (by decide +kernel)).le
    have hs := QuadrilateralSupport.one_opposite_support (by norm_num : 0 < s) hq (Or.inl ⟨ho0, ho1⟩)
    have hu : sarea (cloud x 4) (cloud x 0) (cloud x 2) ≤ 1 := by
      have c := p.anchors.2.2.2.2.2.le
      change sarea (x 3, 1) (0, 0) (x 1, 0) ≤ 1
      simp [sarea]
      linarith only [c]
    have h := support_from_upperX (Bracket.read_sound (b := (4, 0, 7)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 0) (cloud x 2) (cloud x 7) (cloud x 3) := ⟨(Bracket.read_sound (b := (0, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 0, 2)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := occupied_triangle_cost p (by decide : (0 : Fin 10) ≠ 7) (by decide : (7 : Fin 10) ≠ 3) (by decide : (0 : Fin 10) ≠ 3) (by decide : (0 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) (by decide : (3 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (0, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 0, 8)) (sg := true) signs (by decide +kernel))⟩
    have ho1 := occupied_triangle_cost p (by decide : (2 : Fin 10) ≠ 7) (by decide : (7 : Fin 10) ≠ 3) (by decide : (2 : Fin 10) ≠ 3) (by decide : (2 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) (by decide : (3 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.both_opposite_support (by norm_num : 0 < s) hq ho0 ho1
    have hu := upper1_OCD hx
    have h := support_from_upperY (Bracket.read_sound (b := (0, 2, 7)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 7) (cloud x 3) (cloud x 5) (cloud x 2) := ⟨(Bracket.read_sound (b := (7, 3, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 5, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (5, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 8) (cloud x 7) (cloud x 3) (cloud x 5) (cloud x 2) := ⟨(Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 5, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (5, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 7), (cloud x 3), (cloud x 2), (cloud x 5), (cloud x 8)] ![7, 3, 2, 5, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_PDY hx
    have h := support_from_upperX (Bracket.read_sound (b := (7, 3, 2)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 8) (cloud x 1) (cloud x 0) (cloud x 2) := ⟨(Bracket.read_sound (b := (8, 1, 0)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 2)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 8, 1)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := ge_of_abs_ge (abs_sarea_ge p.doubled 8 0 2 (by decide : (8 : Fin 10) ≠ 0) (by decide : (0 : Fin 10) ≠ 2) (by decide : (8 : Fin 10) ≠ 2)) (Bracket.read_sound (b := (8, 0, 2)) (sg := true) signs (by decide +kernel)).le
    have ho1 := occupied_triangle_cost p (by decide : (1 : Fin 10) ≠ 0) (by decide : (0 : Fin 10) ≠ 2) (by decide : (1 : Fin 10) ≠ 2) (by decide : (1 : Fin 10) ≠ 5) (by decide : (0 : Fin 10) ≠ 5) (by decide : (2 : Fin 10) ≠ 5) ⟨(Bracket.read_sound (b := (1, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 1, 5)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_opposite_support (by norm_num : 0 < s) hq (Or.inr ⟨ho0, ho1⟩)
    have hu := upper1_QHO hx
    have h := support_from_upperX (Bracket.read_sound (b := (8, 1, 2)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 9) (cloud x 0) (cloud x 8) (cloud x 4) := ⟨(Bracket.read_sound (b := (9, 0, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 8, 4)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 4, 9)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 9, 0)) (sg := true) signs (by decide +kernel))⟩
    have hi0 : InQuad (cloud x 5) (cloud x 9) (cloud x 0) (cloud x 8) (cloud x 4) := ⟨(Bracket.read_sound (b := (9, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 8, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 4, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (4, 9, 5)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_support (by norm_num : 0 < s) hq hi0 (Heilbronn.min_sub p.doubled ![(cloud x 9), (cloud x 0), (cloud x 4), (cloud x 8), (cloud x 5)] ![9, 0, 4, 8, 5] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    have hu := upper1_ROF hx
    have h := support_from_upperY (Bracket.read_sound (b := (9, 0, 8)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hq : ConvexQuad (cloud x 5) (cloud x 2) (cloud x 7) (cloud x 3) := ⟨(Bracket.read_sound (b := (5, 2, 7)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 3)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 5, 2)) (sg := true) signs (by decide +kernel))⟩
    have ho0 := ge_of_abs_ge (abs_sarea_ge p.doubled 5 7 3 (by decide : (5 : Fin 10) ≠ 7) (by decide : (7 : Fin 10) ≠ 3) (by decide : (5 : Fin 10) ≠ 3)) (Bracket.read_sound (b := (5, 7, 3)) (sg := true) signs (by decide +kernel)).le
    have ho1 := occupied_triangle_cost p (by decide : (2 : Fin 10) ≠ 7) (by decide : (7 : Fin 10) ≠ 3) (by decide : (2 : Fin 10) ≠ 3) (by decide : (2 : Fin 10) ≠ 8) (by decide : (7 : Fin 10) ≠ 8) (by decide : (3 : Fin 10) ≠ 8) ⟨(Bracket.read_sound (b := (2, 7, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (7, 3, 8)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (3, 2, 8)) (sg := true) signs (by decide +kernel))⟩
    have hs := QuadrilateralSupport.one_opposite_support (by norm_num : 0 < s) hq (Or.inr ⟨ho0, ho1⟩)
    have hu := upper1_YCD hx
    have h := support_from_upperY (Bracket.read_sound (b := (5, 2, 7)) (sg := true) signs (by decide +kernel)).le hu hs
    norm_num [threshold] at h ⊢
    exact h
  · have hi0 : InQuad (cloud x 5) (cloud x 0) (cloud x 2) (cloud x 8) (cloud x 1) := ⟨(Bracket.read_sound (b := (0, 2, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (2, 8, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 1, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (1, 0, 5)) (sg := true) signs (by decide +kernel))⟩
    have hv := one_quad_cost hi0 (Heilbronn.min_sub p.doubled ![(cloud x 0), (cloud x 2), (cloud x 8), (cloud x 1), (cloud x 5)] ![0, 2, 8, 1, 5] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    norm_num at hv ⊢
    exact hv
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 7) (by decide) p.pCell).1
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 8) (by decide) p.qCell).1
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 7) (by decide) p.pCell).2
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 8) (by decide) p.qCell).2

theorem C1p_impossible {x : ℕ → ℝ} (p : Placement true x)
    (hInitial : AllHold (SFact.Holds (physicalPoint x)) initialC1p) : False := by
  obtain ⟨hx, hAffine⟩ := p.box_and_affine
  have signs := traceC1p p hx hInitial
  apply rowC1p_false x hx
  simp only [factorsC1p, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orientation_nonnegative p (a := 3) (b := 4) (c := 9)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (3, 4, 9)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 4) (c := 9)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (1, 4, 9)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (1, 7, 8)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 2) (c := 4)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 2, 4)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 2) (c := 7)
      (by decide) (by decide) (by decide) true (Bracket.read_sound (b := (0, 2, 7)) (sg := true) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 2) (b := 3) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (2, 3, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 3) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (3, 7, 8)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 1) (c := 3)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (0, 1, 3)) (sg := false) signs (by decide +kernel)).le
  · exact orientation_nonnegative p (a := 0) (b := 1) (c := 9)
      (by decide) (by decide) (by decide) false (Bracket.read_sound (b := (0, 1, 9)) (sg := false) signs (by decide +kernel)).le
  · have h := occupied_triangle_cost p (by decide : (1 : Fin 10) ≠ 0) (by decide : (0 : Fin 10) ≠ 8) (by decide : (1 : Fin 10) ≠ 8) (by decide : (1 : Fin 10) ≠ 5) (by decide : (0 : Fin 10) ≠ 5) (by decide : (8 : Fin 10) ≠ 5) ⟨(Bracket.read_sound (b := (1, 0, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (0, 8, 5)) (sg := true) signs (by decide +kernel)), (Bracket.read_sound (b := (8, 1, 5)) (sg := true) signs (by decide +kernel))⟩
    have e : sarea (cloud x 1) (cloud x 0) (cloud x 8) = x 0 * x 10 := by simp [cloud, physicalPoint, sarea]
    rw [e] at h
    have hH := p.anchors.2.2.1.le
    have hX : 0 ≤ x 10 := (p.inSquare 8).1
    norm_num
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hH) hX]
  · exact affine_nonnegative p hx hAffine 0
  · exact affine_nonnegative p hx hAffine 1
  · exact affine_nonnegative p hx hAffine 14
  · exact affine_nonnegative p hx hAffine 15
  · exact affine_nonnegative p hx hAffine 16
  · exact affine_nonnegative p hx hAffine 17
  · exact affine_nonnegative p hx hAffine 18
  · exact affine_nonnegative p hx hAffine 19
  · exact affine_nonnegative p hx hAffine 2
  · exact affine_nonnegative p hx hAffine 20
  · exact affine_nonnegative p hx hAffine 21
  · exact affine_nonnegative p hx hAffine 22
  · exact affine_nonnegative p hx hAffine 23
  · exact affine_nonnegative p hx hAffine 24
  · exact affine_nonnegative p hx hAffine 25
  · exact affine_nonnegative p hx hAffine 27
  · exact affine_nonnegative p hx hAffine 28
  · exact affine_nonnegative p hx hAffine 29
  · exact affine_nonnegative p hx hAffine 3
  · exact affine_nonnegative p hx hAffine 30
  · exact affine_nonnegative p hx hAffine 31
  · exact affine_nonnegative p hx hAffine 32
  · exact affine_nonnegative p hx hAffine 33
  · exact affine_nonnegative p hx hAffine 4
  · exact affine_nonnegative p hx hAffine 5
  · exact affine_nonnegative p hx hAffine 6
  · exact affine_nonnegative p hx hAffine 7
  · simpa [threshold] using sub_nonneg.mpr (p.left_cap_factors).1
  · simpa [threshold] using sub_nonneg.mpr (p.left_cap_factors).2
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 8) (by decide) p.qCell).1
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 7) (by decide) p.pCell).2
  · simpa [threshold, cloud, physicalPoint] using sub_nonneg.mpr (p.right_caps_factors (i := 8) (by decide) p.qCell).2

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
