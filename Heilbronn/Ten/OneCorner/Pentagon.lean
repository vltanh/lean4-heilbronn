module

public import Heilbronn.Ten.OneCorner.Pentagon.Coverage
public import Heilbronn.Ten.OneCorner.Pentagon.ElementaryReplay
public import Heilbronn.Ten.OneCorner.Pentagon.HeavyReplay
public import Heilbronn.Ten.OneCorner.Pentagon.MeshReplay
public import Heilbronn.Ten.OneCorner.Pentagon.EarReplay
public import Heilbronn.Ten.OneCorner.Pentagon.GeometricLeaves
public import Heilbronn.Ten.OneCorner.Pentagon.MeshCosts
public import Heilbronn.Ten.OneCorner.Pentagon.Normalize
public import Heilbronn.Ten.OneCorner.Pentagon.SpecialCosts

/-! Exclusion of the exact-pentagon placement in the one-corner family. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace Cert.Expr

def derivationOK (tb : List SFact) : Derivation → Bool
  | .implication t sg r => simpleImpOK tb t sg r || heavyImpOK tb t sg r
  | .mesh l sg => meshOK tb l sg
  | .via r => r.check tb

def factorOK (tb : List SFact) : Factor → Bool
  | .affine _ | .global _ => true
  | .triangle t sg ps => areaTriangleOK tb t sg ps
  | .quad q sg ps => areaQuadOK tb q sg ps
  | .drop i t ps => dropOK tb i t ps
  | .ear e => earOK tb e
  | .mesh l sg index => meshSlackOK tb l sg index
  | .spread q orient u v i j _ r => spreadOK tb q orient u v i j r

def leafOK (leaf : ℕ) : Bool :=
  match pathFacts leaf with
  | none => false
  | some path =>
    let start := printedBaseSigns ++ path
    let steps := trace leaf
    let last := finalSigns start steps
    (contexts start steps).all (fun u => derivationOK u.1 u.2) &&
      match geometricClosure leaf, polynomialFactors leaf with
      | some g, none => geometricOK last g
      | none, some factors => factors.all (factorOK last)
      | _, _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem leaf_checked (leaf : Fin 42) : leafOK leaf.val = true := by
  fin_cases leaf <;> decide +kernel

theorem printedBaseSigns_eq : printedBaseSigns = baseSigns := by decide +kernel

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z

private theorem Core.derivation_sound (S : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} {d : Derivation} (hc : derivationOK tb d = true) : geometricPremise V tb d := by
  cases d with
  | implication t sg r =>
    intro ht
    simp only [derivationOK,Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact S.simple_imp_sound ht hc
    · exact S.heavyImp_sound huv ht hc
  | mesh l sg => exact fun ht => S.mesh_sound ht hc
  | via r => trivial

private theorem Core.local_factor (S : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) (hb : Box z)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {factor : Factor} (hf : factorOK tb factor = true) :
    0 ≤ factor.expr.eval (unitCoordinates z) := by
  cases factor with
  | affine i => exact S.affine_nonnegative huv i
  | global g => exact S.global_nonnegative huv g
  | triangle t sg ps => exact S.triangle_checked ht hf
  | quad q sg ps => exact S.quad_checked ht hf
  | drop i t ps => exact S.drop_checked ht hf
  | ear e => exact S.ear_checked ht hb hf
  | mesh l sg index => exact S.mesh_checked ht hf
  | spread q orient u v i j sg r => exact S.spread_checked ht hf

private theorem Core.leaf_false (S : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    (leaf : ℕ) (path : List SFact) (hl : leaf < 42) (he : pathFacts leaf = some path)
    (hp : AllHold (SFact.Holds V) path) : False := by
  have hv := leaf_checked ⟨leaf,hl⟩
  change leafOK leaf = true at hv
  simp only [leafOK,he,Bool.and_eq_true,List.all_eq_true] at hv
  have hb := (S.box_affine huv).1
  have hbase : AllHold (SFact.Holds V) printedBaseSigns := by
    rw [printedBaseSigns_eq]
    exact S.base_signs huv
  have hVia : (contexts (printedBaseSigns ++ path) (trace leaf)).all
      (fun p => p.2.checkVia p.1) = true := by
    rw [List.all_eq_true]
    intro p hp
    have h := hv.1 p hp
    rcases p with ⟨p,d⟩
    cases d <;> first | rfl | exact h
  have hlast := replay_sound (hbase.append hp) hVia (fun p hp => S.derivation_sound huv (hv.1 p hp))
  rcases hg : geometricClosure leaf with _ | g <;> rcases hf : polynomialFactors leaf with _ | fs <;>
    simp only [hg,hf,Bool.false_eq_true, and_false] at hv
  · exact polynomial_false hb hf (fun f hf => S.local_factor huv hb hlast (List.all_eq_true.mp hv.2 f hf))
  · exact S.geometric_false huv hlast hv.2

theorem Core.excluded (S : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) : False :=
  S.excluded_of_leaves (S.leaf_false huv)

end

/-- With the exact pentagon as hull, the ten-point clearance is impossible. -/
theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hr : cellCount h c d f X .right = 0) (ht : cellCount h c d f X .top = 0)
    (hl : cellCount h c d f X .left = 0) : minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨_,_,_,_,_,_,_,_,_,S,huv⟩ := exists_normalized_core ha hs hm hr ht hl
  exact S.excluded huv

end Heilbronn.Ten.OneCorner.Pentagon
