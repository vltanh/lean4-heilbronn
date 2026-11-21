module

public import Heilbronn.Ten.OneCorner.Pentagon.HeavyReplay
public import Heilbronn.Ten.OneCorner.Pentagon.ElementaryReplay
public import Heilbronn.Ten.OneCorner.Pentagon.MeshReplay
public import Heilbronn.Ten.OneCorner.Pentagon.GeometricLeaves

/-! The sign rules used in the exterior top-cap tree. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Pentagon Cover SignTrace

def rayOK (tb : List SFact) (t : Bracket) (sg : Bool) (r : ℕ) : Bool :=
  (t == (0,7,r) && sg == true && hasSign tb (0,5,r) true) ||
    (t == (0,6,r) && sg == false && hasSign tb (0,5,r) false)

def derivationOK (tb : List SFact) : Derivation → Bool
  | .implication t sg .ray => rayOK tb t sg 8 || rayOK tb t sg 9
  | .implication t sg .beyond => heavyImpOK tb t sg .beyond
  | .implication t sg .lower => simpleImpOK tb t sg .lower
  | .implication _ _ _ => false
  | .mesh l sg => meshOK tb l sg
  | .via r => r.check tb

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => physicalPoint (coordinates h c d f X Y Z P Q)
local notation "W" => config h c d f ![X,Y,Z,P,Q]

private theorem ray_sound (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool} (r : Fin 2)
    (hc : rayOK tb t sg (8+r.val) = true) : SFact.Holds V (t.fact sg) := by
  let n := 8+r.val
  let R := W (upperIndex r)
  have e : V n = R := by fin_cases r <;> rfl
  simp only [rayOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
  rcases hc with ⟨⟨rfl,rfl⟩,hy⟩ | ⟨⟨rfl,rfl⟩,hy⟩
  · apply Bracket.fact_intro
    change 0 < sarea (V 0) (V 7) (V n)
    rw [e]
    have hy' := hasSign_sound ht hy
    change 0 < sarea (V 0) (V 5) (V n) at hy'
    rw [e] at hy'
    exact ((S.upper_rays r).1 hy').1
  · apply Bracket.fact_intro
    change sarea (V 0) (V 6) (V n) < 0
    rw [e]
    have hy' := hasSign_sound ht hy
    change sarea (V 0) (V 5) (V n) < 0 at hy'
    rw [e] at hy'
    exact ((S.upper_rays r).2 hy').1

private theorem lower_sound (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool}
    (hc : simpleImpOK tb t sg .lower = true) : SFact.Holds V (t.fact sg) := by
  unfold simpleImpOK at hc
  obtain ⟨⟨out,ps⟩,hm,hok⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hok
  rw [← hok.1]
  unfold simpleCases at hm
  obtain ⟨l,hl,hEq⟩ := List.mem_map.mp hm
  obtain ⟨hOut,hPs⟩ := Prod.mk.inj hEq
  rw [← hOut]
  have hget (i : ℕ) (hi : orient i 8 9 false ∈ ps) : sarea (V i) P Q < 0 := by
    apply Bracket.fact_sound (i,8,9) false
    exact lookup_sound ht (hok.2 _ hi)
  have hO := hget 0 (by simp [← hPs])
  have hC := hget 2 (by simp [← hPs])
  change SFact.Holds V (Bracket.fact (l,8,9) false)
  apply Bracket.fact_intro
  apply S.lower_side hO hC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact S.lowerMesh.y_in
  · exact S.lowerMesh.z_in
  · exact S.lowerMesh.x_in

theorem derivation_sound (S : LowerCore h c d f X Y Z P Q)
    {tb : List SFact} {d : Derivation} (hc : derivationOK tb d = true) : geometricPremise V tb d := by
  cases d with
  | implication t sg r =>
    intro ht
    cases r
    case ray =>
      simp only [derivationOK,Bool.or_eq_true] at hc
      rcases hc with h | h
      · exact ray_sound S ht 0 h
      · exact ray_sound S ht 1 h
    case beyond =>
      simp only [derivationOK,heavyImpOK,Bool.or_eq_true] at hc
      rcases hc with h | h
      · exact S.upperHeavy_sound ht 0 h
      · exact S.upperHeavy_sound ht 1 h
    case lower => exact lower_sound S ht hc
    all_goals cases hc
  | mesh l sg => exact fun ht => S.mesh_sound ht hc
  | via r => trivial

end

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
