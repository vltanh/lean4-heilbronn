module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalPolynomials
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ContactBounds
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarIntervals

/-! Exact physical-coordinate bounds and their checked endpoint refinements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cert Expr IntervalCertificate
open TwoLowerSideTop (Endpoints coordinates coord unitCoordinates unit_mem)
open LowerCentralSidePair (polynomialMaximum polynomialMaximum_sound)

def normalizedEndpoints (b : Box) : Endpoints := fun i => b[i]?.getD (0,1)

def strictBox (b : Box) : Bool := b.all (fun (lo,hi) => decide (lo < hi))

theorem strictBox_sound {b : Box} (hc : strictBox b = true) :
    ∀ i, (normalizedEndpoints b i).1 < (normalizedEndpoints b i).2 := by
  intro i
  rcases he : b[i]? with _ | ⟨lo,hi⟩
  · norm_num [normalizedEndpoints,he]
  · have hh := List.all_eq_true.mp hc (lo,hi) (List.mem_of_getElem? he)
    simpa [normalizedEndpoints,he] using hh

theorem normalizedEndpoints_box {b : Box} {x : ℕ → ℝ} (h : b.Holds x) :
    TwoLowerSideTop.Box (normalizedEndpoints b) x := by
  intro i
  have hbase := h i
  rcases he : b[i]? with _ | ⟨lo,hi⟩
  · simp only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,he,Option.getD_none,Rat.cast_zero] at hbase
    have : x i = 0 := le_antisymm hbase.2 hbase.1
    simp [normalizedEndpoints,he,this]
  · simpa only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,normalizedEndpoints,he,Option.getD_some] using hbase

theorem Core.physical_box {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R) :
    Box.Holds boundsList (coordinates h c d f Y Z P Q R) := by
  intro i
  by_cases hindex : i < 14
  · have hi : i < boundsList.length := by exact hindex
    simpa [bounds,Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using S.base_box i
  · have hi : boundsList.length ≤ i := by exact Nat.le_of_not_gt hindex
    have hx : coordinates h c d f Y Z P Q R i = 0 := by
      rcases i with _|_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | omega | rfl
    simp only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_eq_none hi,Option.getD_none,hx,Rat.cast_zero,le_refl,and_self]

def emptyBox (p : Polynomial) (b : Box) : Bool :=
  p.multiaffine && (endpoints b.lower b.upper p.support).all (fun w => decide (p.cornerValue w < 0))

theorem emptyBox_sound {p : Polynomial} {b : Box} {x : ℕ → ℝ} (hc : emptyBox p b = true)
    (hb : b.Holds x) (hp : 0 ≤ p.eval x) : False := by
  simp only [emptyBox,Bool.and_eq_true] at hc
  exact p.false_of_corners hc.1 b.lower b.upper x (fun i _ => hb i) hp hc.2

def unitMax (p : Polynomial) : ℚ := polynomialMaximum p (fun _ => 0,fun _ => 1)

theorem unitMax_sound (p : Polynomial) {x : ℕ → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : p.eval x ≤ (unitMax p : ℝ) := by
  exact polynomialMaximum_sound (b := (fun _ => 0,fun _ => 1))
    (fun i => by simpa using hx i) (fun _ _ => le_rfl)

structure CoordinateBound where
  axis : ℕ
  lower : Bool
  bound : ℚ

def CoordinateBound.Holds (u : CoordinateBound) (x : ℕ → ℝ) : Prop :=
  if u.lower then (u.bound : ℝ) ≤ x u.axis else x u.axis ≤ (u.bound : ℝ)

def CoordinateBound.result (u : CoordinateBound) (b : Box) : Box :=
  b.set u.axis (if u.lower then (max (b.lower u.axis) u.bound,b.upper u.axis)
    else (b.lower u.axis,min (b.upper u.axis) u.bound))

theorem CoordinateBound.result_sound {u : CoordinateBound} {b : Box} {x : ℕ → ℝ}
    (hb : b.Holds x) (hu : u.Holds x) : (u.result b).Holds x := by
  intro i
  by_cases h : i < b.length
  · by_cases he : i = u.axis
    · subst i
      have hd := hb u.axis
      cases hl : u.lower
      · simp only [CoordinateBound.Holds,hl,Bool.false_eq_true,ite_false] at hu
        simp only [CoordinateBound.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
          List.getElem?_set_self h,hl,Bool.false_eq_true,ite_false,Option.getD_some,Rat.cast_min]
        exact ⟨hd.1,le_min hd.2 hu⟩
      · simp only [CoordinateBound.Holds,hl,ite_true] at hu
        simp only [CoordinateBound.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
          List.getElem?_set_self h,hl,ite_true,Option.getD_some,Rat.cast_max]
        exact ⟨max_le hd.1 hu,hd.2⟩
    · simpa only [CoordinateBound.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm he)] using hb i
  · have h' : b.length ≤ i := Nat.le_of_not_gt h
    have h'' : (u.result b).length ≤ i := by simpa [CoordinateBound.result] using h'
    simpa only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_eq_none h',
      List.getElem?_eq_none h'',Option.getD_none] using hb i

def CoordinateBound.weaken (u w : CoordinateBound) : Bool :=
  u.axis == w.axis && u.lower == w.lower &&
    (if u.lower then decide (w.bound ≤ u.bound) else decide (u.bound ≤ w.bound))

theorem CoordinateBound.weaken_sound {u w : CoordinateBound} {x : ℕ → ℝ}
    (h : u.Holds x) (hc : u.weaken w = true) : w.Holds x := by
  simp only [CoordinateBound.weaken,Bool.and_eq_true,beq_iff_eq] at hc
  rcases u with ⟨i,sg,a⟩
  rcases w with ⟨j,sg',b⟩
  obtain ⟨⟨rfl,rfl⟩,hle⟩ := hc
  cases sg
  · simp [CoordinateBound.Holds] at h ⊢
    exact h.trans (by exact_mod_cast (by simpa using hle : a ≤ b))
  · simp [CoordinateBound.Holds] at h ⊢
    exact (by exact_mod_cast (by simpa using hle : b ≤ a) : (b : ℝ) ≤ a).trans h

structure GlobalCut where
  ref : ℕ
  out : CoordinateBound

def applyGlobals (bs : List CoordinateBound) (b : Box) : List GlobalCut → Option Box
  | [] => some b
  | u::us => do
    let src ← bs[u.ref]?
    if src.weaken u.out then applyGlobals bs (u.out.result b) us else none

theorem applyGlobals_sound {bs : List CoordinateBound} {b final : Box} {x : ℕ → ℝ}
    {cs : List GlobalCut} (hb : b.Holds x) (hs : ∀ u ∈ bs, u.Holds x)
    (hc : applyGlobals bs b cs = some final) : final.Holds x := by
  induction cs generalizing b with
  | nil =>
    have : b = final := Option.some.inj hc
    exact this ▸ hb
  | cons u us ih =>
    rcases he : bs[u.ref]? with _ | src
    · simp [applyGlobals,he] at hc
    by_cases hw : src.weaken u.out = true
    · have hu := CoordinateBound.weaken_sound (hs src (List.mem_of_getElem? he)) hw
      exact ih (CoordinateBound.result_sound hb hu) (by simpa [applyGlobals,he,hw] using hc)
    · simp [applyGlobals,he,hw] at hc

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
