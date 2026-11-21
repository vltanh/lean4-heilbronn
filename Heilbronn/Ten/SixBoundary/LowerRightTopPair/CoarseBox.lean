module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopBounds
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.CoarseBox
import Mathlib.Data.List.GetD

/-! The two versions of the rational initial coordinate box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open Cover IntervalCertificate
open LowerUpperPairSide (physical refine_floor)

structure CoarseParameters (K : Type*) where
  U : K
  B : K
  C : K
  E : K
  a₀ : K
  c₀ : K
  h₀ : K
  f₁ : K

def coarseParameters {K : Type*} [Field K] [LinearOrder K] (τ ρ : K) (versionTwo : Bool) :
    CoarseParameters K :=
  let s : K := 93/1000
  let α : K := 1037/10000
  let U := 1-τ/(1-α)
  let B := if versionTwo then min U (min (1-4*s/U) (1-4*s-τ)) else min U (1-4*s/U)
  let C := 1-s/U
  let E := 4*s/(1-α)
  ⟨U,B,C,E,max α (s/(C-α)),max ρ (α+s/U),max ρ (max E (α+s/B)),
    if versionTwo then min U (1-τ/(1-E)) else U⟩

def pFloor {K : Type*} [Field K] [LinearOrder K] (p : CoarseParameters K) (central : Bool) : K :=
  let s : K := 93/1000
  let α : K := 1037/10000
  let x := s/(1-p.a₀)
  if central then max x (s*(p.C+α)/(p.C-α)) else x

def qFloor {K : Type*} [Field K] [LinearOrder K] (p : CoarseParameters K) (central : Bool) : K :=
  let s : K := 93/1000
  let α : K := 1037/10000
  let y := s/(p.C-α)
  if central then max y (s*(1+p.a₀)/(p.C*(1-p.a₀))) else y

def coordinateIntervals {K : Type*} [Field K] [LinearOrder K] (τ ρ : K)
    (positive versionTwo central : Bool) : List (K × K) :=
  let s : K := 93/1000
  let α : K := 1037/10000
  let p := coarseParameters τ ρ versionTwo
  let x := s/(1-p.a₀)
  let y := s/(p.C-α)
  let V := 1-s/p.C
  let px := pFloor p central
  let py := qFloor p central
  let t := if positive then s else 3*s
  [(p.a₀,p.U),(α,p.B),(p.c₀,p.C),(p.E,p.U),(α,p.f₁),(p.h₀,1),
    (px,min (p.C-s) (V-py)),(py,min V (V-px)),(p.c₀+s/p.U,1),(y,p.U-s/(1-p.c₀)),
    (max x (α+t/(1-p.E)),1),(max y (p.E+t/(1-α)),1),
    (max x (α+s/(1-p.E)),if positive then 1 else 1-s/(1-p.E)),
    (max y (p.E+s/(1-α)),if positive then 1 else 1-s/(1-α))]

def lowerCost {K : Type*} [Field K] (ear : Bool) : K :=
  if ear then (149/20)*(93/1000) else (1457/250)*(93/1000)

def coarseBox (positive versionTwo ear central : Bool) : Box :=
  coordinateIntervals (if positive then 4*(93/1000) else 3*(93/1000)) (lowerCost ear) positive versionTwo central

set_option maxHeartbeats 0 in
private theorem cast_coarseBox (positive versionTwo ear central : Bool) :
    (coarseBox positive versionTwo ear central).map (fun p => ((p.1 : ℝ),(p.2 : ℝ))) =
      coordinateIntervals (topCost positive) (lowerCost ear) positive versionTwo central := by
  cases positive <;> cases versionTwo <;> cases ear <;> cases central <;>
    norm_num [coarseBox,coordinateIntervals,coarseParameters,pFloor,qFloor,topCost,lowerCost,
      Rat.cast_min,Rat.cast_max,min_def,max_def]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)
local notation "F" => ((f,1) : Point)
local notation "P" => X 0
local notation "R" => X 2
local notation "T" => X 3
local notation "phys" => physical a h b c e f X

theorem Setting.coarse_box (S : Setting a h b c e f X) (positive versionTwo ear central : Bool)
    (htop : OrientHolds positive (sarea F R T))
    (hear : ear = true → sarea (0,a) (c,0) P < 0 ∨ sarea (0,h) (b,0) P < 0)
    (hcentral : central = true → 0 < sarea (0,a) (c,0) P ∧ 0 < sarea (0,h) (b,0) P) :
    Box.Holds (coarseBox positive versionTwo ear central) phys := by
  let τ := topCost positive
  let ρ : ℝ := lowerCost ear
  let p := coarseParameters τ ρ versionTwo
  have hρ : ρ ≤ h*c := by
    cases he : ear
    · simpa only [ρ,lowerCost,he,Bool.false_eq_true,ite_false] using S.lower_cost
    · simpa only [ρ,lowerCost,he,ite_true] using S.ear_cost (hear he)
  have hb := S.contact_bounds (S.top_cost positive htop) hρ
  obtain ⟨haα,hbα⟩ := lower_contacts_gt S.anchors S.clearance
  obtain ⟨_,hah,hh,hb₀,hbc,_,_,heh,hbf,_⟩ := S.anchors
  have ha : p.a₀ ≤ a := max_le haα.le hb.a_floor
  have hU : a ≤ p.U := hb.a_cap
  have he₀ : p.E ≤ e := hb.e_floor
  have he₁ : e ≤ p.U := hb.e_cap
  have hf₀ : α ≤ f := hbα.le.trans hbf
  have hc₀ : p.c₀ ≤ c := hb.c_floor
  have hc₁ : c ≤ p.C := hb.c_cap
  have hb₁ : b ≤ p.B := by
    change b ≤ (if versionTwo then lowerContactCeiling τ else min (exteriorCeiling τ) (1-4*s/exteriorCeiling τ))
    cases versionTwo
    · exact le_min (hb.b_cap.trans (min_le_left _ _))
        (hb.b_cap.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hb.b_cap
  have hf₁ : f ≤ p.f₁ := by
    change f ≤ (if versionTwo then min (exteriorCeiling τ) (1-τ/(1-rightFloor)) else exteriorCeiling τ)
    cases versionTwo
    · exact hb.f_cap.trans (min_le_left _ _)
    · exact hb.f_cap
  have hh₀ : p.h₀ ≤ h := by
    have hgap := (lower_ear_bounds S.anchors S.clearance).2
    have h₁ := refine_floor (hb₀.trans_le hb₁) hb₁ (sub_pos.mpr hah).le hgap
    have h₂ : α+s/p.B ≤ h := by linarith only [h₁,haα]
    exact max_le ((le_max_left _ _).trans hb.h_floor) (max_le (he₀.trans heh) h₂)
  have spans (i : Fin 4) : s/(1-p.a₀) ≤ (X i).1 ∧ s/(p.C-α) ≤ (X i).2 :=
    S.span_floors i ha hc₁ hbα.le
  have hpq : pFloor p central ≤ P.1 ∧ qFloor p central ≤ P.2 := by
    cases he : central
    · exact spans 0
    · obtain ⟨ha',hb'⟩ := hcentral he
      have hc := S.central_floors ((by norm_num : (0:ℝ) ≤ α).trans (le_max_left _ _))
        (by norm_num : (0:ℝ) ≤ α) ha hbα.le hc₁ ha' hb'
      exact ⟨max_le (spans 0).1 hc.1,max_le (spans 0).2 hc.2⟩
  have hsum := S.lower_caps hc₁
  have hp₁ : P.1 ≤ min (p.C-s) (1-s/p.C-qFloor p central) :=
    le_min hsum.1 (by linarith only [hsum.2,hpq.2])
  have hq₁ : P.2 ≤ min (1-s/p.C) (1-s/p.C-pFloor p central) :=
    le_min (by linarith only [hsum.2,(S.free_open 0).1]) (by linarith only [hsum.2,hpq.1])
  have hQ := S.right_caps hc₀ he₁
  have hRarea : (if positive then s else 3*s) ≤ sarea F (1,e) R := by
    cases positive
    · exact S.topR_occupied htop
    · exact S.topR_clearance
  have hτR : 0 < (if positive then s else 3*s) := by cases positive <;> norm_num
  have hR := S.top_floors (S.free_open 2).mem hτR hRarea hf₀ he₀
  have hT := S.top_floors (S.free_open 3).mem (by norm_num : 0 < s) S.topS_clearance hf₀ he₀
  have hT₁ : T.1 ≤ (if positive then 1 else 1-s/(1-p.E)) ∧
      T.2 ≤ (if positive then 1 else 1-s/(1-α)) := by
    cases positive
    · exact S.inner_caps (S.top_inner htop) he₀ hf₀
    · exact ⟨(S.free_open 3).2.1.le,(S.free_open 3).2.2.2.le⟩
  intro i
  have hlist (j : ℕ) : (((coarseBox positive versionTwo ear central).lower j : ℝ),
      ((coarseBox positive versionTwo ear central).upper j : ℝ)) =
      (coordinateIntervals τ ρ positive versionTwo central).getD j (0,0) := by
    have hh := congrArg (fun q : List (ℝ × ℝ) => q.getD j (0,0))
      (cast_coarseBox positive versionTwo ear central)
    let castPair (u : ℚ × ℚ) : ℝ × ℝ := (u.1,u.2)
    have he := List.getD_map (coarseBox positive versionTwo ear central) (0,0) castPair (n := j)
    have he' : ((coarseBox positive versionTwo ear central).map castPair).getD j (0,0) =
        castPair ((coarseBox positive versionTwo ear central).getD j (0,0)) := by
      simpa only [castPair,Prod.fst_zero,Prod.snd_zero,Rat.cast_zero] using he
    exact he'.symm.trans hh
  change ((coarseBox positive versionTwo ear central).lower i : ℝ) ≤ phys i ∧
    phys i ≤ ((coarseBox positive versionTwo ear central).upper i : ℝ)
  rw [show ((coarseBox positive versionTwo ear central).lower i : ℝ) =
    ((coordinateIntervals τ ρ positive versionTwo central).getD i (0,0)).1 from congrArg Prod.fst (hlist i),
    show ((coarseBox positive versionTwo ear central).upper i : ℝ) =
    ((coordinateIntervals τ ρ positive versionTwo central).getD i (0,0)).2 from congrArg Prod.snd (hlist i)]
  by_cases hi : i < 14
  · interval_cases i
    · exact ⟨ha,hU⟩
    · exact ⟨hbα.le,hb₁⟩
    · exact ⟨hc₀,hc₁⟩
    · exact ⟨he₀,he₁⟩
    · exact ⟨hf₀,hf₁⟩
    · exact ⟨hh₀,hh.le⟩
    · exact ⟨hpq.1,hp₁⟩
    · exact ⟨hpq.2,hq₁⟩
    · exact ⟨hQ.1,(S.free_open 1).2.1.le⟩
    · exact ⟨(spans 1).2,hQ.2⟩
    · exact ⟨max_le (spans 2).1 hR.1,(S.free_open 2).2.1.le⟩
    · exact ⟨max_le (spans 2).2 hR.2,(S.free_open 2).2.2.2.le⟩
    · exact ⟨max_le (spans 3).1 hT.1,hT₁.1⟩
    · exact ⟨max_le (spans 3).2 hT.2,hT₁.2⟩
  · have hs : phys i = 0 := by
      obtain ⟨n,rfl⟩ : ∃ n, i = n+14 := ⟨i-14,by omega⟩
      simp [physical]
    have hbox : (coordinateIntervals τ ρ positive versionTwo central).getD i (0,0) = (0,0) := by
      apply List.getD_eq_default
      simpa [coordinateIntervals] using (Nat.le_of_not_lt hi)
    rw [hs,hbox]
    exact ⟨le_rfl,le_rfl⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
