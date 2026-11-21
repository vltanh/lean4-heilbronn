module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Replay

/-! Sign replay for the side-cap rows and their geometric closures. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon Cover SignTrace

inductive Closure
  | geometric (g : GeometricClosure)
  | rays (t : Bracket) (positive : Bool)
  | mesh (l : MeshLabels) (positive : Bool)

def derivationOK (tb : List SFact) : Derivation → Bool
  | .implication t sg .cluster => heavyImpOK tb t sg .cluster
  | d => ThreeLowerTwoTop.derivationOK tb d

def rayLabels (l : ℕ) : Bool := l == 3 || l == 4 || l == 8 || l == 9

def Closure.ok (tb : List SFact) : Closure → Bool
  | .geometric g => geometricOK tb g
  | .rays (a,b,c) sg =>
    rayLabels a && rayLabels b && rayLabels c &&
      hasSign tb (0,a,b) sg && hasSign tb (0,b,c) sg && hasSign tb (0,c,a) sg
  | .mesh l sg =>
    meshOK tb l sg && (meshFacts l sg).any (fun f => lookup tb f.1 == some (!f.2))

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => physicalPoint (coordinates h c d f X Y Z P Q)

theorem derivation_sound (S : LowerCore h c d f X Y Z P Q)
    {tb : List SFact} {d : Derivation} (hc : derivationOK tb d = true) : geometricPremise V tb d := by
  cases d with
  | implication t sg r =>
    cases r
    case cluster =>
      intro ht
      simp only [derivationOK,heavyImpOK,Bool.or_eq_true] at hc
      rcases hc with h | h
      · exact S.upperHeavy_sound ht 0 h
      · exact S.upperHeavy_sound ht 1 h
    all_goals exact ThreeLowerTwoTop.derivation_sound S hc
  | mesh l sg => exact ThreeLowerTwoTop.derivation_sound S hc
  | via r => trivial

private theorem ray_x_pos (S : LowerCore h c d f X Y Z P Q) {i : ℕ}
    (hi : rayLabels i = true) : 0 < (V i).1 := by
  simp only [rayLabels,Bool.or_eq_true,beq_iff_eq] at hi
  rcases hi with ((rfl | rfl) | rfl) | rfl
  · norm_num [physicalPoint]
  · exact S.anchors.2.2.2.1
  · exact (by norm_num : (0 : ℝ) < 93/1000).trans_le (S.free_coords 3).1
  · exact (by norm_num : (0 : ℝ) < 93/1000).trans_le (S.free_coords 4).1

theorem closure_false (S : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {c : Closure} (hc : c.ok tb = true) : False := by
  cases c with
  | geometric g => exact S.geometric_false huv ht hc
  | mesh l sg =>
    simp only [Closure.ok,Bool.and_eq_true] at hc
    obtain ⟨f,hf,hn⟩ := List.any_eq_true.mp hc.2
    have he := beq_iff_eq.mp hn
    have hm := S.mesh_sound ht hc.1 f hf
    have hg := lookup_sound ht he
    obtain ⟨t,b⟩ := f
    cases b <;> simp [SFact.Holds,OrientHolds] at hm hg <;> linarith
  | rays t sg =>
    rcases t with ⟨a,b,c⟩
    simp only [Closure.ok,Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hab⟩,hbc⟩,hca⟩ := hc
    have pa := ray_x_pos S ha
    have pb := ray_x_pos S hb
    have pc := ray_x_pos S hc
    have hab := hasSign_sound ht hab
    have hbc := hasSign_sound ht hbc
    have hca := hasSign_sound ht hca
    have e : (V a).1*sarea (V 0) (V b) (V c)+(V b).1*sarea (V 0) (V c) (V a)+
        (V c).1*sarea (V 0) (V a) (V b) = 0 := by
      have hO : V 0 = (0,0) := rfl
      rw [hO]
      simp only [sarea]
      ring
    cases sg
    · exact (add_neg (add_neg (mul_neg_of_pos_of_neg pa hbc) (mul_neg_of_pos_of_neg pb hca))
        (mul_neg_of_pos_of_neg pc hab)).ne e
    · exact (add_pos (add_pos (mul_pos pa hbc) (mul_pos pb hca)) (mul_pos pc hab)).ne' e

end

end Heilbronn.Ten.OneCorner.ThreeLowerSide
