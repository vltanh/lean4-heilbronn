module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain
public import Heilbronn.Ten.OneCorner.TopPair.Geometry
public import Heilbronn.Ten.OneCorner.Pentagon.Rays

/-! The top points ordered by their rays from the right contact. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Domain)
open Nine.SixBoundary (transpose)
open Pentagon (atLabels)

local notation "s" => (93/1000 : ℝ)

structure Frame (h c d f : ℝ) (Y Z P Q R : Point) : Prop where
  anchors : C1Anchors h c d f
  square : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare
  clearance : (93/2000 : ℝ) ≤ minTriangleArea (config h c d f ![Y,Z,P,Q,R])
  centralZ : InCell h c d f Z .central
  topP : InCell h c d f P .top
  topQ : InCell h c d f Q .top
  topR : InCell h c d f R .top
  rayPQ : 0 < sarea (1,d) P Q
  rayPR : 0 < sarea (1,d) P R
  rayQR : 0 < sarea (1,d) Q R

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Frame.domain (S : Frame h c d f Y Z P Q R) : Domain V := by
  constructor
  · refine min_sub' S.clearance _ (![0,4,1,2,3,5,6,7,8,9] : Fin 10 → Fin 10)
      ![0,2,3,4,1,5,6,7,8,9] (by decide) (by intro i; fin_cases i <;> rfl) ?_
    intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact ⟨le_rfl,zero_le_one,le_rfl,zero_le_one⟩
    · exact ⟨le_rfl,zero_le_one,S.anchors.1.le.trans S.anchors.2.1,S.anchors.2.2.1.le⟩
    · exact ⟨S.anchors.2.2.2.1.le.trans S.anchors.2.2.2.2.1,S.anchors.2.2.2.2.2.le,le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl,S.anchors.1.le,S.anchors.2.1.trans S.anchors.2.2.1.le⟩
    · exact ⟨S.anchors.2.2.2.1.le,S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le,zero_le_one,le_rfl⟩
    · exact S.square 0
    · exact S.square 1
    · exact S.square 2
    · exact S.square 3
    · exact S.square 4

theorem Frame.top_selection (S : Frame h c d f Y Z P Q R) :
    (93/2000 : ℝ) ≤ minTriangleArea ![D,P,Q,R,F] := by
  have h := S.domain.selection [3,7,8,9,4] (by decide) (by decide) (by decide)
  have e : atLabels V [3,7,8,9,4] = ![D,P,Q,R,F] := by
    funext i; fin_cases i <;> rfl
  rwa [e] at h

theorem Frame.area_floor (S : Frame h c d f Y Z P Q R) (i j k : ℕ)
    (hi : i < 10 := by decide) (hj : j < 10 := by decide) (hk : k < 10 := by decide)
    (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) (hik : i ≠ k := by decide)
    (positive : 0 < sarea (V i) (V j) (V k)) : s ≤ sarea (V i) (V j) (V k) := by
  simpa only [abs_of_pos positive] using S.domain.abs_clearance hi hj hk hij hjk hik

end

private theorem ray_trans {d : ℝ} {A B C : Point}
    (hA : d < A.2) (hB : d < B.2) (hC : d < C.2)
    (hAB : 0 < sarea (1,d) A B) (hBC : 0 < sarea (1,d) B C) :
    0 < sarea (1,d) A C := by
  let r (T : Point) : Point := (T.2-d,1-T.1)
  have e (S T : Point) : sarea (0,0) (r S) (r T) = sarea (1,d) S T := by
    dsimp [r,sarea]
    ring
  rw [← e]
  apply Pentagon.ray_trans (A := r A) (B := r B) (T := r C)
    (sub_pos.mpr hA) (sub_nonneg.mpr hB.le) (sub_nonneg.mpr hC.le) <;> rwa [e]

section

variable {h c d f : ℝ} {X : Fin 5 → Point}

theorem exists_frame (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (config h c d f X))
    {first : Cell} (hf : first ≠ .top) (hfc : first ≠ .central)
    (hy : 0 < cellCount h c d f X first) (hz : 0 < cellCount h c d f X .central)
    (ht : 3 ≤ cellCount h c d f X .top) :
    ∃ Y Z P Q R, Frame h c d f Y Z P Q R ∧ InCell h c d f Y first := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hy
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hz
  obtain ⟨a,haT,b,hbT,g,hgT,nab,ng,ncg⟩ := Finset.two_lt_card.mp ht
  have hy := mem_cellLabels.mp hy
  have hz := mem_cellLabels.mp hz
  have haT := mem_cellLabels.mp haT
  have hbT := mem_cellLabels.mp hbT
  have hgT := mem_cellLabels.mp hgT
  have sep := @TopPair.different_cells h c d f X ha hs hm
  have nyz := sep hfc hy hz
  let D : Point := (1,d)
  have neg {i j : Fin 5} (sg : sarea D (X i) (X j) < 0) : 0 < sarea D (X j) (X i) := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr sg
  have nz {i j : Fin 5} (hn : i ≠ j) : sarea D (X i) (X j) ≠ 0 := by
    have hn' := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le hm)
      2 (freeIndex i) (freeIndex j) (anchor_ne_free _ (by decide) _)
      (freeIndex_ne hn) (anchor_ne_free _ (by decide) _)
    rwa [config_freeIndex,config_freeIndex] at hn'
  have trans {i j k : Fin 5} (hi : InCell h c d f (X i) .top)
      (hj : InCell h c d f (X j) .top) (hk : InCell h c d f (X k) .top)
      (hij : 0 < sarea D (X i) (X j)) (hjk : 0 < sarea D (X j) (X k)) :
      0 < sarea D (X i) (X k) :=
    ray_trans (TopPair.top_position ha (hs i) hi).2 (TopPair.top_position ha (hs j) hj).2
      (TopPair.top_position ha (hs k) hk).2 hij hjk
  have make {i j k : Fin 5} (hi : InCell h c d f (X i) .top)
      (hj : InCell h c d f (X j) .top) (hk : InCell h c d f (X k) .top)
      (hij : 0 < sarea D (X i) (X j)) (hjk : 0 < sarea D (X j) (X k)) :
      ∃ Y Z P Q R, Frame h c d f Y Z P Q R ∧ InCell h c d f Y first := by
    have hik := trans hi hj hk hij hjk
    have distinct {u v : Fin 5} (hp : 0 < sarea D (X u) (X v)) : u ≠ v := by
      rintro rfl
      rw [sarea_self₂₃] at hp
      exact (lt_irrefl 0) hp
    have nij := distinct hij
    have nik := distinct hik
    have njk := distinct hjk
    have nyi := sep hf hy hi
    have nyj := sep hf hy hj
    have nyk := sep hf hy hk
    have nzi := sep (by decide : Cell.central ≠ .top) hz hi
    have nzj := sep (by decide : Cell.central ≠ .top) hz hj
    have nzk := sep (by decide : Cell.central ≠ .top) hz hk
    let sel : Fin 5 → Fin 5 := ![y,z,i,j,k]
    have inj : Function.Injective sel := by
      intro u v he
      fin_cases u <;> fin_cases v <;>
        simp [sel,nyz,nyi,nyj,nyk,nzi,nzj,nzk,nij,nik,njk,Ne.symm nyz,Ne.symm nyi,Ne.symm nyj,
          Ne.symm nyk,Ne.symm nzi,Ne.symm nzj,Ne.symm nzk,Ne.symm nij,Ne.symm nik,Ne.symm njk] at he ⊢
    refine ⟨X y,X z,X i,X j,X k,⟨ha,?_,?_,hz,hi,hj,hk,hij,hik,hjk⟩,hy⟩
    · intro i
      fin_cases i
      exacts [hs y,hs z,hs _,hs _,hs _]
    · have h := hm.trans (Pentagon.reindex_free sel inj)
      have eq : X ∘ sel = ![X y,X z,X i,X j,X k] := by
        funext u
        fin_cases u <;> rfl
      rw [eq] at h
      exact h
  rcases lt_or_gt_of_ne (nz nab) with hba | hab <;>
    rcases lt_or_gt_of_ne (nz ng) with hga | hag <;>
    rcases lt_or_gt_of_ne (nz ncg) with hgb | hbg
  all_goals
    first
    | exact make haT hbT hgT hab hbg
    | exact make haT hgT hbT hag (neg hgb)
    | exact make hbT haT hgT (neg hba) hag
    | exact make hbT hgT haT hbg (neg hga)
    | exact make hgT haT hbT (neg hga) hab
    | exact make hgT hbT haT (neg hgb) (neg hba)

end

end Heilbronn.Ten.OneCorner.TopTriple
