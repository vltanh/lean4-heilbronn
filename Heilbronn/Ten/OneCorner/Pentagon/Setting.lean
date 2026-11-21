module

public import Heilbronn.Ten.OneCorner.Counts
public import Heilbronn.Ten.Hulls.DistributedMesh

/-! The exact-pentagon counts and the lower distributed mesh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Heilbronn.Nine.CornerFamilies (Distributed MeshLabelled inTri_rot)
open Heilbronn.Nine.QuadrilateralHull (InQuad quadArea)

theorem reindex_free {h c d f : ℝ} {X : Fin 5 → Point} (r : Fin 5 → Fin 5)
    (hr : Function.Injective r) : minTriangleArea (config h c d f X) ≤
      minTriangleArea (config h c d f (X ∘ r)) := by
  let fixed : Fin 5 → Fin 10 := Fin.castLE (by decide)
  let changed : Fin 5 → Fin 10 := freeIndex ∘ r
  have hinj : Function.Injective (Fin.append fixed changed) := Fin.append_injective_iff.mpr
    ⟨Fin.castLE_injective _, (Fin.natAdd_injective 5 5).comp hr, fun i j h => by
      have hval := congrArg Fin.val h
      change i.val = 5 + (r j).val at hval
      omega⟩
  apply min_sub (le_refl _) _ (Fin.append fixed changed) (by decide) hinj
  intro i
  refine Fin.addCases (m := 5) (n := 5) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    change config h c d f (X ∘ r) (Fin.castAdd 5 j) = config h c d f X (Fin.castAdd 5 j)
    simp only [config, Fin.append_left]
  · simp only [Fin.append_right, changed, config, Function.comp_apply]

/-- When no free point is in an exterior cap, three are in `OCH` and two in `HCDF`. -/
theorem exact_counts {h c d f : ℝ} {X : Fin 5 → Point} (hA : C1Anchors h c d f)
    (hX : ∀ i, X i ∈ unitSquare) (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (hR : cellCount h c d f X .right = 0) (hT : cellCount h c d f X .top = 0)
    (hL : cellCount h c d f X .left = 0) :
    cellCount h c d f X .lower = 3 ∧ cellCount h c d f X .central = 2 := by
  have h := count_sum hA hX hmin
  have hl := lower_capacity hA hX hmin
  have hc := central_capacity hA hmin
  omega

private theorem exact_order {h c d f : ℝ} {X : Fin 5 → Point} {cell : Cell}
    (hne : Cell.lower ≠ cell) (hA : C1Anchors h c d f)
    (hX : ∀ i, X i ∈ unitSquare) (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (hl : cellCount h c d f X .lower = 3) (hc : cellCount h c d f X cell = 2) :
    ∃ L M N P Q : Point,
      InTriangle L (0,0) (c,0) (0,h) ∧ InTriangle M (0,0) (c,0) (0,h) ∧
      InTriangle N (0,0) (c,0) (0,h) ∧ InCell h c d f P cell ∧
      InCell h c d f Q cell ∧ P ∈ unitSquare ∧ Q ∈ unitSquare ∧
      (93 / 2000 : ℝ) ≤ minTriangleArea (config h c d f ![L,M,N,P,Q]) := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,hlbl⟩ := Finset.card_eq_three.mp hl
  obtain ⟨l,m,hlm,hclbl⟩ := Finset.card_eq_two.mp hc
  have hm₁ : ∀ x ∈ ({i,j,k} : Finset (Fin 5)), InCell h c d f (X x) .lower := by
    intro x hx
    exact mem_cellLabels.mp (hlbl ▸ hx)
  have hm₂ : ∀ x ∈ ({l,m} : Finset (Fin 5)), InCell h c d f (X x) cell := by
    intro x hx
    exact mem_cellLabels.mp (hclbl ▸ hx)
  have hlower (x : Fin 5) (hx : x ∈ ({i,j,k} : Finset (Fin 5))) :
      x ≠ l ∧ x ≠ m := by
    have he (y : Fin 5) (hy : y ∈ ({l,m} : Finset (Fin 5))) : x ≠ y := by
      intro hh
      subst y
      obtain ⟨u, hu, hunique⟩ := placement hA hX hmin x
      have e := (hunique _ (hm₁ x hx)).trans (hunique _ (hm₂ x hy)).symm
      exact hne e
    exact ⟨he l (by simp), he m (by simp)⟩
  obtain ⟨hil, him⟩ := hlower i (by simp)
  obtain ⟨hjl, hjm⟩ := hlower j (by simp)
  obtain ⟨hkl, hkm⟩ := hlower k (by simp)
  let r : Fin 5 → Fin 5 := ![i,j,k,l,m]
  have hr : Function.Injective r := by
    rw [← List.nodup_ofFn]
    simp [r, List.ofFn_succ, hij, hik, hjk, hlm, hil, him, hjl, hjm, hkl, hkm]
  have heq : X ∘ r = ![X i,X j,X k,X l,X m] := by funext i; fin_cases i <;> rfl
  have hmin' := hmin.trans (reindex_free r hr)
  rw [heq] at hmin'
  exact ⟨X i,X j,X k,X l,X m, hm₁ i (by simp), hm₁ j (by simp), hm₁ k (by simp),
    hm₂ l (by simp), hm₂ m (by simp), hX l, hX m, hmin'⟩

/-- The ordered lower mesh and the ordered upper pair of the exact-pentagon setting. -/
structure Core (h c d f : ℝ) (X Y Z P Q : Point) : Prop where
  anchors : C1Anchors h c d f
  clearance : (93 / 2000 : ℝ) ≤ minTriangleArea (config h c d f ![X,Y,Z,P,Q])
  lower_mesh : MeshLabelled (0,h) (0,0) (c,0) X Y Z
  upper_left : InQuad P (0,h) (c,0) (1,d) (f,1)
  upper_right : InQuad Q (0,h) (c,0) (1,d) (f,1)
  upper_order : sarea (0,h) P Q < 0

/-- Label a lower triple and order the two remaining labels by the line through H. -/
theorem label_mesh_pair {h c d f : ℝ} {L M N P Q : Point} (hA : C1Anchors h c d f)
    (hL : InTriangle L (0,0) (c,0) (0,h)) (hM : InTriangle M (0,0) (c,0) (0,h))
    (hN : InTriangle N (0,0) (c,0) (0,h))
    (hm : 93 / 2000 ≤ minTriangleArea (config h c d f ![L,M,N,P,Q])) :
    ∃ U Y Z : Point, MeshLabelled (0,h) (0,0) (c,0) U Y Z ∧
      (((93 / 2000 : ℝ) ≤ minTriangleArea (config h c d f ![U,Y,Z,P,Q])) ∧ sarea (0,h) P Q < 0 ∨
       ((93 / 2000 : ℝ) ≤ minTriangleArea (config h c d f ![U,Y,Z,Q,P])) ∧ sarea (0,h) Q P < 0) := by
  let W : Fin 5 → Point := ![L,M,N,P,Q]
  let T : Fin 3 → Point := ![L,M,N]
  have hp : 0 < sarea (0,h) (0,0) (c,0) := inTri_pos (inTri_rot (inTri_rot hL))
  have hLt : InTriangle L (0,h) (0,0) (c,0) := inTri_rot (inTri_rot hL)
  have hMt : InTriangle M (0,h) (0,0) (c,0) := inTri_rot (inTri_rot hM)
  have hNt : InTriangle N (0,h) (0,0) (c,0) := inTri_rot (inTri_rot hN)
  have hold : (93 / 2000 : ℝ) ≤ minTriangleArea ![(0,h),(0,0),(c,0),L,M,N] :=
    min_sub hm _ ![4,0,1,5,6,7] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have hdist : Distributed (0,h) (0,0) (c,0) (T 0) (T 1) (T 2) := by
    by_contra hn
    have hsmall := ClusteredTriangle.minTriangleArea_lt_of_clustered
      (Or.inl hLt) (Or.inl hMt) (Or.inl hNt) hn
    have hdata := hA
    obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hdata
    have harea : triangleArea (0,h) (0,0) (c,0) ≤ 1 / 2 := by
      rw [triangleArea_eq, abs_of_pos hp, show sarea (0,h) (0,0) (c,0) = h*c by unfold sarea; ring]
      have he := mul_le_mul hh.le hc.le (hf.trans_le hfc).le (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [he]
    linarith only [hsmall, hold, harea]
  obtain ⟨σ,hmesh⟩ := DistributedMesh.exists_labelled hp hdist
    ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hold)
  have hminPos := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  have hn := sarea_ne_zero_of_min_pos hminPos 4 8 9 (by decide) (by decide) (by decide)
  change sarea (0,h) P Q ≠ 0 at hn
  have perm (r : Equiv.Perm (Fin 2)) : (93 / 2000 : ℝ) ≤ minTriangleArea
      (config h c d f ![T (σ 0),T (σ 1),T (σ 2),![P,Q] (r 0),![P,Q] (r 1)]) := by
    let x : Fin 3 → Fin 5 := Fin.castLE (by decide) ∘ σ
    let y : Fin 2 → Fin 5 := Fin.natAdd 3 ∘ r
    let e : Fin 5 → Fin 5 := Fin.append x y
    have hinj : Function.Injective e := Fin.append_injective_iff.mpr
      ⟨(Fin.castLE_injective _).comp σ.injective, (Fin.natAdd_injective 2 3).comp r.injective, fun i j he => by
        have hv := congrArg Fin.val he
        change (σ i).val = 3 + (r j).val at hv
        omega⟩
    have hall (i : Fin 3) : W (Fin.castLE (by decide) i) = T i := by fin_cases i <;> rfl
    have htop (i : Fin 2) : W (Fin.natAdd 3 i) = ![P,Q] i := by fin_cases i <;> rfl
    have heq : W ∘ e = ![T (σ 0),T (σ 1),T (σ 2),![P,Q] (r 0),![P,Q] (r 1)] := by
      funext i
      refine Fin.addCases (m := 3) (n := 2) (fun j => ?_) (fun j => ?_) i
      · simp only [e, x, Fin.append_left, Function.comp_apply, hall]
        fin_cases j <;> rfl
      · simp only [e, y, Fin.append_right, Function.comp_apply, htop]
        fin_cases j <;> rfl
    have ht := hm.trans (reindex_free (X := W) e hinj)
    rwa [heq] at ht
  rcases lt_or_gt_of_ne hn with hn | hpq
  · exact ⟨_,_,_,hmesh,Or.inl ⟨perm 1,hn⟩⟩
  · refine ⟨_,_,_,hmesh,Or.inr ⟨perm (Equiv.swap 0 1),?_⟩⟩
    rw [sarea_swap₂₃, neg_lt_zero]
    exact hpq

/-- Choose the seven-face lower mesh and order the two points of the other cell by `HPQ`. -/
theorem exists_mesh_pair {h c d f : ℝ} {X : Fin 5 → Point} {cell : Cell}
    (hne : Cell.lower ≠ cell) (hA : C1Anchors h c d f)
    (hX : ∀ i, X i ∈ unitSquare) (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (hl : cellCount h c d f X .lower = 3) (hc : cellCount h c d f X cell = 2) :
    ∃ L M N P Q, (93 / 2000 : ℝ) ≤ minTriangleArea (config h c d f ![L,M,N,P,Q]) ∧
      MeshLabelled (0,h) (0,0) (c,0) L M N ∧ InCell h c d f P cell ∧ InCell h c d f Q cell ∧
      P ∈ unitSquare ∧ Q ∈ unitSquare ∧ sarea (0,h) P Q < 0 := by
  obtain ⟨L,M,N,P,Q,hL,hM,hN,hP,hQ,hsP,hsQ,hm⟩ := exact_order hne hA hX hmin hl hc
  obtain ⟨U,Y,Z,hmesh,hm | hm⟩ := label_mesh_pair hA hL hM hN hm
  · exact ⟨U,Y,Z,P,Q,hm.1,hmesh,hP,hQ,hsP,hsQ,hm.2⟩
  · exact ⟨U,Y,Z,Q,P,hm.1,hmesh,hQ,hP,hsQ,hsP,hm.2⟩

/-- Choose the seven-face mesh in the lower triangle and order the upper pair by `HPQ`. -/
theorem exists_core {h c d f : ℝ} {X : Fin 5 → Point} (hA : C1Anchors h c d f)
    (hX : ∀ i, X i ∈ unitSquare) (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (hR : cellCount h c d f X .right = 0) (hT : cellCount h c d f X .top = 0)
    (hL : cellCount h c d f X .left = 0) : ∃ L M N P Q, Core h c d f L M N P Q := by
  obtain ⟨hl, hc⟩ := exact_counts hA hX hmin hR hT hL
  obtain ⟨L,M,N,P,Q,hm,hmesh,hP,hQ,-,-,ho⟩ := exists_mesh_pair (by decide) hA hX hmin hl hc
  exact ⟨L,M,N,P,Q,hA,hm,hmesh,hP,hQ,ho⟩

end Heilbronn.Ten.OneCorner.Pentagon
