module

public import Heilbronn.Ten.OneCorner.Pentagon.LowerBounds
public import Heilbronn.Ten.OneCorner.Pentagon.Factors
public import Heilbronn.Ten.SignTrace.Interpolation
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry
import Heilbronn.Nine.C1.Setting

/-! The nine anchor-line roots of the exact pentagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace
open Nine.QuadrilateralHull (InQuad)
open SidePairOppositeCentral (anchorSigns)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => config h c d f ![X,Y,Z,P,Q]
local notation "T" => (physicalPoint (coordinates h c d f X Y Z P Q))

def manuscriptOrder : Fin 10 → Fin 10 := ![0,4,1,2,3,6,7,5,8,9]

private theorem manuscriptOrder_injective : Function.Injective manuscriptOrder := by decide

theorem physicalPoint_core (i : Fin 10) :
    T i.val = V (manuscriptOrder i) := by
  fin_cases i <;> simp [physicalPoint, coordinates, manuscriptOrder] <;> rfl

/-- The manuscript's labels are distinct actual points at the working clearance. -/
theorem LowerCore.min_physical (S : LowerCore h c d f X Y Z P Q) :
    93 / 2000 ≤ minTriangleArea (fun i : Fin 10 => T i.val) :=
  min_sub S.clearance _ manuscriptOrder (by decide) manuscriptOrder_injective physicalPoint_core

theorem LowerCore.square_physical (S : LowerCore h c d f X Y Z P Q) (i : Fin 10) : T i.val ∈ unitSquare := by
  rw [physicalPoint_core]
  exact S.square _

theorem LowerCore.nonzero (S : LowerCore h c d f X Y Z P Q) {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (T i) (T j) (T k) ≠ 0 :=
  sarea_ne_zero_of_min_pos ((by norm_num : (0 : ℝ) < 93/2000).trans_le S.min_physical)
    ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (fun e => hij (congrArg Fin.val e)) (fun e => hjk (congrArg Fin.val e))
    (fun e => hik (congrArg Fin.val e))


theorem Core.min_physical (S : Core h c d f X Y Z P Q) :
    93 / 2000 ≤ minTriangleArea (fun i : Fin 10 => T i.val) :=
  S.lowerCore.min_physical

theorem Core.square_physical (S : Core h c d f X Y Z P Q) (i : Fin 10) : T i.val ∈ unitSquare :=
  S.lowerCore.square_physical i

theorem Core.nonzero (S : Core h c d f X Y Z P Q) {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (T i) (T j) (T k) ≠ 0 :=
  S.lowerCore.nonzero hi hj hk hij hjk hik


private theorem anchors_convex (ha : C1Anchors h c d f) :
    IsConvexPolygon (Nine.C1.anchor h c d f) := by
  have a := anchorSigns ha
  have o (D : Point) (hp : sarea (0,0) (0,h) D < 0) : 0 < sarea (0,0) D (0,h) := by
    rw [sarea_swap₂₃]; exact neg_pos.mpr hp
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
  | exact a.ocd
  | exact a.ocf
  | exact a.odf
  | exact o _ a.ohc
  | exact o _ a.ohd
  | exact o _ a.ohf
  | exact a.cdf
  | exact (sarea_cycle (0,h) (c,0) (1,d)).symm ▸ a.hcd
  | exact (sarea_cycle (0,h) (c,0) (f,1)).symm ▸ a.hcf
  | exact (sarea_cycle (0,h) (1,d) (f,1)).symm ▸ a.hdf
  | exfalso; first | exact (by decide : ¬ _ ) hij | exact (by decide : ¬ _ ) hjk

theorem LowerCore.positive_upper_anchor (S : LowerCore h c d f X Y Z P Q)
    {R : Point} (hR : R = P ∨ R = Q) (hI : InQuad R (0,h) (c,0) (1,d) (f,1)) :
    0 < sarea P Q (c,0) ∨ 0 < sarea P Q (1,d) ∨ 0 < sarea P Q (f,1) := by
  let H : Point := (0,h)
  let C : Point := (c,0)
  let D : Point := (1,d)
  let F : Point := (f,1)
  by_contra! hg
  have hneg : sarea P Q H < 0 := by rw [sarea_cycle]; exact S.upper_order
  have negC : sarea P Q C < 0 := by
    apply lt_of_le_of_ne hg.1
    rw [sarea_cycle]
    exact S.nonzero (i := 2) (j := 8) (k := 9) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have negD : sarea P Q D < 0 := by
    apply lt_of_le_of_ne hg.2.1
    rw [sarea_cycle]
    exact S.nonzero (i := 3) (j := 8) (k := 9) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have negF : sarea P Q F < 0 := by
    apply lt_of_le_of_ne hg.2.2
    rw [sarea_cycle]
    exact S.nonzero (i := 4) (j := 8) (k := 9) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hn : sarea H D R ≠ 0 := by
    rcases hR with rfl | rfl
    · exact S.nonzero (i := 1) (j := 3) (k := 8) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact S.nonzero (i := 1) (j := 3) (k := 9) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  have hh : 0 < sgArea false (sarea P Q H) := neg_pos.mpr hneg
  have hc : 0 < sgArea false (sarea P Q C) := neg_pos.mpr negC
  have hd : 0 < sgArea false (sarea P Q D) := neg_pos.mpr negD
  have hf : 0 < sgArea false (sarea P Q F) := neg_pos.mpr negF
  have hbad : OrientHolds false (sarea P Q R) := by
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hT : InTriangle R H C D := ⟨hI.1,hI.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
      exact interpolate hT hh.le hc.le hd.le (Or.inl hh)
    · have hT : InTriangle R H D F := ⟨hn,hI.2.2.1,hI.2.2.2⟩
      exact interpolate hT hh.le hd.le hf.le (Or.inl hh)
  rcases hR with rfl | rfl <;> simp [OrientHolds,sarea_self₁₃,sarea_self₂₃] at hbad

end

private def Nonalternating (w : Fin 5 → Bool) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → w i = w k → w j = w l → w i = w j

private theorem anchor_nonalternating {V : Fin 5 → Point} (hV : IsConvexPolygon V) (P Q : Point) :
    Nonalternating (fun i => decide (0 < sarea P Q (V i))) := by
  intro i j k l hij hjk hkl hik hjl
  have h :=
    show sarea (V j) (V k) (V l)*sarea P Q (V i) -
      sarea (V i) (V k) (V l)*sarea P Q (V j) +
      sarea (V i) (V j) (V l)*sarea P Q (V k) -
      sarea (V i) (V j) (V k)*sarea P Q (V l) = 0 by unfold sarea; ring
  have h₁ := hV j k l hjk hkl
  have h₂ := hV i k l (hij.trans hjk) hkl
  have h₃ := hV i j l hij (hjk.trans hkl)
  have h₄ := hV i j k hij hjk
  by_contra hne
  by_cases hp : 0 < sarea P Q (V i)
  · have hj : sarea P Q (V j) ≤ 0 := by by_contra! he; simp [hp,he] at hne
    have hk : 0 < sarea P Q (V k) := by simpa [hp,eq_comm] using hik
    have hl : sarea P Q (V l) ≤ 0 := by simpa [hj.not_gt,eq_comm] using hjl
    linarith only [h,mul_pos h₁ hp,mul_nonpos_of_nonneg_of_nonpos h₂.le hj,
      mul_pos h₃ hk,mul_nonpos_of_nonneg_of_nonpos h₄.le hl]
  · have hj : 0 < sarea P Q (V j) := by by_contra! he; simp [hp,he.not_gt] at hne
    have hk : sarea P Q (V k) ≤ 0 := by simpa [hp,eq_comm] using hik
    have hl : 0 < sarea P Q (V l) := by simpa [hj,eq_comm] using hjl
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos h₁.le (le_of_not_gt hp),mul_pos h₂ hj,
      mul_nonpos_of_nonneg_of_nonpos h₃.le hk,mul_pos h₄ hl]

/-- The literal signs of OPQ, CPQ, DPQ, FPQ, HPQ in the nine roots. -/
def rootWord : Fin 9 → Fin 5 → Bool := ![
  ![true,true,false,false,false],
  ![true,true,true,false,false],
  ![true,true,true,true,false],
  ![false,true,false,false,false],
  ![false,true,true,false,false],
  ![false,true,true,true,false],
  ![false,false,true,false,false],
  ![false,false,true,true,false],
  ![false,false,false,true,false]]

set_option maxSynthPendingDepth 64 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
private theorem root_cover (w : Fin 5 → Bool) (hn : Nonalternating w) (hh : w 4 = false)
    (hp : w 1 = true ∨ w 2 = true ∨ w 3 = true) : ∃ root : Fin 9, ∀ i, w i = rootWord root i := by
  have he : (![w 0,w 1,w 2,w 3,w 4] : Fin 5 → Bool) = w := by funext i; fin_cases i <;> rfl
  have hc : ∀ b₀ b₁ b₂ b₃ b₄ : Bool, Nonalternating ![b₀,b₁,b₂,b₃,b₄] → b₄ = false →
      (b₁ = true ∨ b₂ = true ∨ b₃ = true) →
      ∃ root : Fin 9, ∀ i, (![b₀,b₁,b₂,b₃,b₄] : Fin 5 → Bool) i = rootWord root i := by
    intro b₀ b₁ b₂ b₃ b₄
    unfold Nonalternating
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide +kernel
  rw [← he] at hn
  rw [← he]
  exact hc _ _ _ _ _ hn hh hp

def rootSigns (root : Fin 9) : List SFact :=
  List.ofFn fun i : Fin 5 => orient ((![0,2,3,4,1] : Fin 5 → ℕ) i) 8 9 (rootWord root i)

/-- Every ordered upper pair has one of the nine root sign patterns. -/
theorem LowerCore.exists_root {h c d f : ℝ} {X Y Z P Q : Point} (S : LowerCore h c d f X Y Z P Q)
    (hp : 0 < sarea P Q (c,0) ∨ 0 < sarea P Q (1,d) ∨ 0 < sarea P Q (f,1)) :
    ∃ root : Fin 9, AllHold (SFact.Holds (physicalPoint (coordinates h c d f X Y Z P Q))) (rootSigns root) := by
  let V := Nine.C1.anchor h c d f
  let w (i : Fin 5) : Bool := decide (0 < sarea P Q (V i))
  have hneg : sarea P Q (V 4) < 0 := by
    change sarea P Q (0,h) < 0
    rw [sarea_cycle]
    exact S.upper_order
  have hpos : w 1 = true ∨ w 2 = true ∨ w 3 = true := by
    rcases hp with h | h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (Or.inl (decide_eq_true h))
    · exact Or.inr (Or.inr (decide_eq_true h))
  obtain ⟨root,hr⟩ := root_cover w (anchor_nonalternating (anchors_convex S.anchors) P Q)
    (decide_eq_false hneg.not_gt) hpos
  use root
  intro fact hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  let k := (![0,2,3,4,1] : Fin 5 → ℕ) i
  have hv : physicalPoint (coordinates h c d f X Y Z P Q) k = V i := by
    fin_cases i <;> rfl
  apply Bracket.fact_intro (k,8,9)
  change OrientHolds (rootWord root i) (sarea (physicalPoint (coordinates h c d f X Y Z P Q) k) P Q)
  rw [hv,← sarea_cycle (V i) P Q,← hr]
  by_cases hsg : 0 < sarea P Q (V i)
  · simp [w,hsg,OrientHolds]
  · have hn : sarea P Q (V i) ≠ 0 := by
      rw [sarea_cycle,← hv]
      exact S.nonzero (i := k) (j := 8) (k := 9) (by fin_cases i <;> decide)
        (by decide) (by decide) (by fin_cases i <;> decide) (by decide) (by fin_cases i <;> decide)
    simp [w,hsg,OrientHolds,lt_of_le_of_ne (le_of_not_gt hsg) hn]

theorem Core.exists_root {h c d f : ℝ} {X Y Z P Q : Point} (S : Core h c d f X Y Z P Q) :
    ∃ root : Fin 9, AllHold (SFact.Holds (physicalPoint (coordinates h c d f X Y Z P Q))) (rootSigns root) :=
  S.lowerCore.exists_root (S.lowerCore.positive_upper_anchor (Or.inl rfl) S.upper_left)

end Heilbronn.Ten.OneCorner.Pentagon
