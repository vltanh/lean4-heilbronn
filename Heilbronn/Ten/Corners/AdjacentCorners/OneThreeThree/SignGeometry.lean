module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Setup
public import Heilbronn.Ten.SignTrace

/-!
# Actual point access for the finite geometric deductions
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)

/-- The common table order D, E, B, H, F, C, X, Y, Z, R. -/
def proofOrder : Fin 10 → Fin 10 := ![0, 1, 2, 7, 8, 3, 4, 5, 6, 9]

theorem proofOrder_injective : Function.Injective proofOrder := by
  rw [← List.nodup_ofFn]
  simp [proofOrder, List.ofFn_succ]

def Frame.proofConfig (F : Frame) : Fin 10 → Point := F.vertices ∘ proofOrder

def Frame.cloud (F : Frame) (i : ℕ) : Point := F.proofConfig (Fin.ofNat 10 i)

theorem Frame.proof_floor (F : Frame) : τ ≤ minTriangleArea F.proofConfig :=
  min_sub F.floor _ proofOrder (by decide) proofOrder_injective (fun _ => rfl)

theorem Frame.cloud_square (F : Frame) (i : ℕ) : F.cloud i ∈ unitSquare :=
  F.square (proofOrder (Fin.ofNat 10 i))

theorem Frame.cloud_clearance (F : Frame) (i j k : ℕ) (h : 0 < sarea (F.cloud i) (F.cloud j) (F.cloud k)) :
    σ ≤ sarea (F.cloud i) (F.cloud j) (F.cloud k) :=
  F.signed _ _ _ h

theorem Frame.cloud_nonzero (F : Frame) (i j k : ℕ)
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (F.cloud i) (F.cloud j) (F.cloud k) ≠ 0 := by
  have distinct {a b : ℕ} (ha : a < 10) (hb : b < 10) (hab : a ≠ b) :
      (Fin.ofNat 10 a : Fin 10) ≠ Fin.ofNat 10 b := by
    intro e
    apply hab
    simpa [Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg Fin.val e
  exact F.nonzero _ _ _ (proofOrder_injective.ne (distinct hi hj hij))
    (proofOrder_injective.ne (distinct hj hk hjk)) (proofOrder_injective.ne (distinct hi hk hik))

theorem Frame.cloud_pos_floor (F : Frame) (t : Bracket) (sg : Bool)
    (h : OrientHolds sg (t.eval F.cloud)) : σ ≤ sgArea sg (t.eval F.cloud) := by
  cases sg
  · change sarea (F.cloud t.1) (F.cloud t.2.1) (F.cloud t.2.2) < 0 at h
    simp only [sgArea, ite_false, Bool.false_eq_true, Bracket.eval]
    rw [← sarea_swap₁₂]
    exact F.cloud_clearance _ _ _ (by rw [sarea_swap₁₂]; exact neg_pos.mpr h)
  · exact F.cloud_clearance _ _ _ h

def hasSign (tb : List SFact) (t : Bracket) (sg : Bool) : Bool := t.read tb == some sg

theorem hasSign_sound {P : ℕ → Point} {tb : List SFact} (H : AllHold (SFact.Holds P) tb)
    {t : Bracket} {sg : Bool} (h : hasSign tb t sg = true) : OrientHolds sg (t.eval P) :=
  Bracket.read_sound H (beq_iff_eq.mp h)

def inTriangleCheck (tb : List SFact) (t : Bracket) (i : ℕ) (sg : Bool) : Bool :=
  hasSign tb (t.1, t.2.1, i) sg && hasSign tb (t.2.1, t.2.2, i) sg && hasSign tb (t.2.2, t.1, i) sg

theorem inTriangleCheck_sound {P : ℕ → Point} {tb : List SFact} (H : AllHold (SFact.Holds P) tb)
    {t : Bracket} {i : ℕ} (h : inTriangleCheck tb t i true = true) :
    InTriangle (P i) (P t.1) (P t.2.1) (P t.2.2) := by
  simp only [inTriangleCheck, Bool.and_eq_true] at h
  exact ⟨hasSign_sound H h.1.1, hasSign_sound H h.1.2, hasSign_sound H h.2⟩

theorem insideTriangleCheck_sound {P : ℕ → Point} {tb : List SFact} (H : AllHold (SFact.Holds P) tb)
    {t : Bracket} {i : ℕ} {sg : Bool} (h : inTriangleCheck tb t i sg = true) :
    InsideTriangle (P i) (P t.1) (P t.2.1) (P t.2.2) := by
  simp only [inTriangleCheck, Bool.and_eq_true] at h
  exact inTriangle_of_orient (hasSign_sound H h.1.1) (hasSign_sound H h.1.2) (hasSign_sound H h.2)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
