module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage112Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage112Areas

/-! The coordinate refinements of stage 113 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage113Coordinates

open Cover IntervalCertificate SignTrace
open LowerUpperPairSide (physical pointAt cloud)
open OneCorner.Pentagon (triangleCost quadCost σ)
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def initial : Box := [((87619/500000),(580557/1000000)),
    ((22629/200000),(32/125)),
    ((543661/1000000),(790151/1000000)),
    ((26311/62500),(580541/1000000)),
    ((22629/200000),(178791/500000)),
    ((685943/1000000),(124619/125000)),
    ((41229/200000),(24967/50000)),
    ((249319/1000000),(30473/62500)),
    ((50733/62500),(1)),
    ((137367/1000000),(266891/1000000)),
    ((505133/1000000),(960617/1000000)),
    ((144927/250000),(427759/500000)),
    ((334419/1000000),(37841/50000)),
    ((148701/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage112Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((-176567797289/250000000000),[4,13]),
    ((-79182202711/250000000000),[2,13]),
    ((176567797289/250000000000),[12]),
    ((79182202711/250000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (176567797289/250000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (176567797289/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (2,4,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,4,9)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor18 : Polynomial := [((-2440906751/4000000000),[]),
    ((-1651093249/4000000000),[2]),
    ((2440906751/4000000000),[3,4]),
    ((-2440906751/4000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (1651093249/4000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (1651093249/4000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 9) (d := 4) (e := 2) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor19 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-156883/500000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage112Areas.bound445 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6,
    factor7,
    factor8,
    factor9,
    factor10,
    factor11,
    factor12,
    factor13,
    factor14,
    factor15,
    factor16,
    factor17,
    factor18,
    factor19]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    factor7_nonneg S ht hbox hs,
    factor8_nonneg S ht hbox hs,
    factor9_nonneg S ht hbox hs,
    factor10_nonneg S ht hbox hs,
    factor11_nonneg S ht hbox hs,
    factor12_nonneg S ht hbox hs,
    factor13_nonneg S ht hbox hs,
    factor14_nonneg S ht hbox hs,
    factor15_nonneg S ht hbox hs,
    factor16_nonneg S ht hbox hs,
    factor17_nonneg S ht hbox hs,
    factor18_nonneg S ht hbox hs,
    factor19_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(175243/1000000)⟩,
    ⟨1,1,true,(56589/500000)⟩,
    ⟨2,7,false,(243777/500000)⟩,
    ⟨3,4,true,(56589/500000)⟩,
    ⟨4,7,true,(249329/1000000)⟩,
    ⟨5,9,true,(4293/31250)⟩,
    ⟨6,6,true,(103089/500000)⟩,
    ⟨7,2,false,(395073/500000)⟩]

def state0 : Box := [((175243/1000000),(580557/1000000)),
    ((56589/500000),(32/125)),
    ((543661/1000000),(395073/500000)),
    ((26311/62500),(580541/1000000)),
    ((56589/500000),(178791/500000)),
    ((685943/1000000),(124619/125000)),
    ((103089/500000),(24967/50000)),
    ((249329/1000000),(243777/500000)),
    ((50733/62500),(1)),
    ((4293/31250),(266891/1000000)),
    ((505133/1000000),(960617/1000000)),
    ((144927/250000),(427759/500000)),
    ((334419/1000000),(37841/50000)),
    ((148701/200000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(811841/1000000)⟩,
    ⟨8,6,false,(249627/500000)⟩,
    ⟨9,10,false,(480189/500000)⟩,
    ⟨10,11,true,(579903/1000000)⟩,
    ⟨10,12,false,(378287/500000)⟩,
    ⟨11,5,false,(996787/1000000)⟩,
    ⟨12,11,false,(171091/200000)⟩,
    ⟨12,12,true,(66911/200000)⟩]

def state1 : Box := [((175243/1000000),(580557/1000000)),
    ((56589/500000),(32/125)),
    ((543661/1000000),(395073/500000)),
    ((26311/62500),(580541/1000000)),
    ((56589/500000),(178791/500000)),
    ((685943/1000000),(996787/1000000)),
    ((103089/500000),(249627/500000)),
    ((249329/1000000),(243777/500000)),
    ((811841/1000000),(1)),
    ((4293/31250),(266891/1000000)),
    ((505133/1000000),(480189/500000)),
    ((579903/1000000),(171091/200000)),
    ((66911/200000),(378287/500000)),
    ((148701/200000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(580541/1000000)⟩,
    ⟨14,2,true,(543751/1000000)⟩,
    ⟨14,5,true,(342977/500000)⟩,
    ⟨15,3,false,(23221/40000)⟩,
    ⟨15,4,false,(17877/50000)⟩,
    ⟨16,2,false,(790139/1000000)⟩,
    ⟨17,13,true,(744043/1000000)⟩,
    ⟨18,10,true,(15819/31250)⟩]

def state2 : Box := [((175243/1000000),(580541/1000000)),
    ((56589/500000),(32/125)),
    ((543751/1000000),(790139/1000000)),
    ((26311/62500),(23221/40000)),
    ((56589/500000),(17877/50000)),
    ((342977/500000),(996787/1000000)),
    ((103089/500000),(249627/500000)),
    ((249329/1000000),(243777/500000)),
    ((811841/1000000),(1)),
    ((4293/31250),(266891/1000000)),
    ((15819/31250),(480189/500000)),
    ((579903/1000000),(171091/200000)),
    ((66911/200000),(378287/500000)),
    ((744043/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(421151/1000000)⟩,
    ⟨19,9,false,(266763/1000000)⟩,
    ⟨0,0,true,(175249/1000000)⟩,
    ⟨1,1,true,(56601/500000)⟩,
    ⟨2,7,false,(243769/500000)⟩,
    ⟨3,4,true,(56601/500000)⟩,
    ⟨4,7,true,(12467/50000)⟩,
    ⟨5,9,true,(137383/1000000)⟩]

def state3 : Box := [((175249/1000000),(580541/1000000)),
    ((56601/500000),(32/125)),
    ((543751/1000000),(790139/1000000)),
    ((421151/1000000),(23221/40000)),
    ((56601/500000),(17877/50000)),
    ((342977/500000),(996787/1000000)),
    ((103089/500000),(249627/500000)),
    ((12467/50000),(243769/500000)),
    ((811841/1000000),(1)),
    ((137383/1000000),(266763/1000000)),
    ((15819/31250),(480189/500000)),
    ((579903/1000000),(171091/200000)),
    ((66911/200000),(378287/500000)),
    ((744043/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(103101/500000)⟩,
    ⟨7,2,false,(158027/200000)⟩,
    ⟨7,8,true,(811923/1000000)⟩,
    ⟨8,6,false,(124797/250000)⟩,
    ⟨9,10,false,(480059/500000)⟩,
    ⟨10,11,true,(290129/500000)⟩,
    ⟨10,12,false,(378107/500000)⟩,
    ⟨11,5,false,(39851/40000)⟩]

def state4 : Box := [((175249/1000000),(580541/1000000)),
    ((56601/500000),(32/125)),
    ((543751/1000000),(158027/200000)),
    ((421151/1000000),(23221/40000)),
    ((56601/500000),(17877/50000)),
    ((342977/500000),(39851/40000)),
    ((103101/500000),(124797/250000)),
    ((12467/50000),(243769/500000)),
    ((811923/1000000),(1)),
    ((137383/1000000),(266763/1000000)),
    ((15819/31250),(480059/500000)),
    ((290129/500000),(171091/200000)),
    ((66911/200000),(378107/500000)),
    ((744043/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(855369/1000000)⟩,
    ⟨12,12,true,(167383/500000)⟩,
    ⟨13,0,false,(23221/40000)⟩,
    ⟨14,2,true,(54403/100000)⟩,
    ⟨14,5,true,(685963/1000000)⟩,
    ⟨15,3,false,(290257/500000)⟩,
    ⟨15,4,false,(178673/500000)⟩,
    ⟨16,2,false,(79013/100000)⟩]

def state5 : Box := [((175249/1000000),(23221/40000)),
    ((56601/500000),(32/125)),
    ((54403/100000),(79013/100000)),
    ((421151/1000000),(290257/500000)),
    ((56601/500000),(178673/500000)),
    ((685963/1000000),(39851/40000)),
    ((103101/500000),(124797/250000)),
    ((12467/50000),(243769/500000)),
    ((811923/1000000),(1)),
    ((137383/1000000),(266763/1000000)),
    ((15819/31250),(480059/500000)),
    ((290129/500000),(855369/1000000)),
    ((167383/500000),(378107/500000)),
    ((744043/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,13,true,(744357/1000000)⟩,
    ⟨18,10,true,(506353/1000000)⟩,
    ⟨19,3,true,(421179/1000000)⟩,
    ⟨19,9,false,(266751/1000000)⟩,
    ⟨0,0,true,(175253/1000000)⟩,
    ⟨1,1,true,(113273/1000000)⟩,
    ⟨2,7,false,(487523/1000000)⟩,
    ⟨3,4,true,(113273/1000000)⟩]

def state6 : Box := [((175253/1000000),(23221/40000)),
    ((113273/1000000),(32/125)),
    ((54403/100000),(79013/100000)),
    ((421179/1000000),(290257/500000)),
    ((113273/1000000),(178673/500000)),
    ((685963/1000000),(39851/40000)),
    ((103101/500000),(124797/250000)),
    ((12467/50000),(487523/1000000)),
    ((811923/1000000),(1)),
    ((137383/1000000),(266751/1000000)),
    ((506353/1000000),(480059/500000)),
    ((290129/500000),(855369/1000000)),
    ((167383/500000),(378107/500000)),
    ((744357/1000000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(62337/250000)⟩,
    ⟨5,9,true,(137399/1000000)⟩,
    ⟨6,6,true,(206273/1000000)⟩,
    ⟨7,2,false,(790123/1000000)⟩,
    ⟨7,8,true,(406077/500000)⟩,
    ⟨8,6,false,(31189/62500)⟩,
    ⟨9,10,false,(959691/1000000)⟩,
    ⟨10,11,true,(580561/1000000)⟩]

def state7 : Box := [((175253/1000000),(23221/40000)),
    ((113273/1000000),(32/125)),
    ((54403/100000),(790123/1000000)),
    ((421179/1000000),(290257/500000)),
    ((113273/1000000),(178673/500000)),
    ((685963/1000000),(39851/40000)),
    ((206273/1000000),(31189/62500)),
    ((62337/250000),(487523/1000000)),
    ((406077/500000),(1)),
    ((137399/1000000),(266751/1000000)),
    ((506353/1000000),(959691/1000000)),
    ((580561/1000000),(855369/1000000)),
    ((167383/500000),(378107/500000)),
    ((744357/1000000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(377903/500000)⟩,
    ⟨11,5,false,(995867/1000000)⟩,
    ⟨12,11,false,(855261/1000000)⟩,
    ⟨12,12,true,(334997/1000000)⟩,
    ⟨13,0,false,(290257/500000)⟩,
    ⟨14,2,true,(544253/1000000)⟩,
    ⟨14,5,true,(342987/500000)⟩,
    ⟨15,3,false,(1814/3125)⟩]

def state8 : Box := [((175253/1000000),(290257/500000)),
    ((113273/1000000),(32/125)),
    ((544253/1000000),(790123/1000000)),
    ((421179/1000000),(1814/3125)),
    ((113273/1000000),(178673/500000)),
    ((342987/500000),(995867/1000000)),
    ((206273/1000000),(31189/62500)),
    ((62337/250000),(487523/1000000)),
    ((406077/500000),(1)),
    ((137399/1000000),(266751/1000000)),
    ((506353/1000000),(959691/1000000)),
    ((580561/1000000),(855261/1000000)),
    ((334997/1000000),(377903/500000)),
    ((744357/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,false,(71463/200000)⟩,
    ⟨16,2,false,(790107/1000000)⟩,
    ⟨17,13,true,(372279/500000)⟩,
    ⟨18,10,true,(101297/200000)⟩,
    ⟨19,3,true,(421247/1000000)⟩,
    ⟨19,9,false,(266721/1000000)⟩,
    ⟨0,0,true,(5477/31250)⟩,
    ⟨1,1,true,(113331/1000000)⟩]

def state9 : Box := [((5477/31250),(290257/500000)),
    ((113331/1000000),(32/125)),
    ((544253/1000000),(790107/1000000)),
    ((421247/1000000),(1814/3125)),
    ((113273/1000000),(71463/200000)),
    ((342987/500000),(995867/1000000)),
    ((206273/1000000),(31189/62500)),
    ((62337/250000),(487523/1000000)),
    ((406077/500000),(1)),
    ((137399/1000000),(266721/1000000)),
    ((101297/200000),(959691/1000000)),
    ((580561/1000000),(855261/1000000)),
    ((334997/1000000),(377903/500000)),
    ((372279/500000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(487507/1000000)⟩,
    ⟨3,4,true,(113331/1000000)⟩,
    ⟨4,7,true,(31171/125000)⟩,
    ⟨5,9,true,(17177/125000)⟩,
    ⟨6,6,true,(206331/1000000)⟩,
    ⟨7,2,false,(790099/1000000)⟩,
    ⟨7,8,true,(812353/1000000)⟩,
    ⟨8,6,false,(49887/100000)⟩]

def state10 : Box := [((5477/31250),(290257/500000)),
    ((113331/1000000),(32/125)),
    ((544253/1000000),(790099/1000000)),
    ((421247/1000000),(1814/3125)),
    ((113331/1000000),(71463/200000)),
    ((342987/500000),(995867/1000000)),
    ((206331/1000000),(49887/100000)),
    ((31171/125000),(487507/1000000)),
    ((812353/1000000),(1)),
    ((17177/125000),(266721/1000000)),
    ((101297/200000),(959691/1000000)),
    ((580561/1000000),(855261/1000000)),
    ((334997/1000000),(377903/500000)),
    ((372279/500000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(959277/1000000)⟩,
    ⟨10,11,true,(290447/500000)⟩,
    ⟨10,12,false,(377693/500000)⟩,
    ⟨11,5,false,(995663/1000000)⟩,
    ⟨12,11,false,(855153/1000000)⟩,
    ⟨12,12,true,(335231/1000000)⟩,
    ⟨13,0,false,(1814/3125)⟩,
    ⟨14,2,true,(136091/250000)⟩]

def state11 : Box := [((5477/31250),(1814/3125)),
    ((113331/1000000),(32/125)),
    ((136091/250000),(790099/1000000)),
    ((421247/1000000),(1814/3125)),
    ((113331/1000000),(71463/200000)),
    ((342987/500000),(995663/1000000)),
    ((206331/1000000),(49887/100000)),
    ((31171/125000),(487507/1000000)),
    ((812353/1000000),(1)),
    ((17177/125000),(266721/1000000)),
    ((101297/200000),(959277/1000000)),
    ((290447/500000),(855153/1000000)),
    ((335231/1000000),(377693/500000)),
    ((372279/500000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,5,true,(137199/200000)⟩,
    ⟨15,3,false,(580453/1000000)⟩,
    ⟨15,4,false,(357239/1000000)⟩,
    ⟨16,2,false,(395043/500000)⟩,
    ⟨17,13,true,(931/1250)⟩,
    ⟨18,10,true,(7916/15625)⟩,
    ⟨19,3,true,(84263/200000)⟩,
    ⟨19,9,false,(266693/1000000)⟩]

def state12 : Box := [((5477/31250),(1814/3125)),
    ((113331/1000000),(32/125)),
    ((136091/250000),(395043/500000)),
    ((84263/200000),(580453/1000000)),
    ((113331/1000000),(357239/1000000)),
    ((137199/200000),(995663/1000000)),
    ((206331/1000000),(49887/100000)),
    ((31171/125000),(487507/1000000)),
    ((812353/1000000),(1)),
    ((17177/125000),(266693/1000000)),
    ((7916/15625),(959277/1000000)),
    ((290447/500000),(855153/1000000)),
    ((335231/1000000),(377693/500000)),
    ((931/1250),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(87637/500000)⟩,
    ⟨1,1,true,(1417/12500)⟩,
    ⟨2,7,false,(19499/40000)⟩,
    ⟨3,4,true,(1417/12500)⟩,
    ⟨4,7,true,(249387/1000000)⟩,
    ⟨5,9,true,(68713/500000)⟩,
    ⟨6,6,true,(5159/25000)⟩,
    ⟨7,2,false,(790081/1000000)⟩]

def state13 : Box := [((87637/500000),(1814/3125)),
    ((1417/12500),(32/125)),
    ((136091/250000),(790081/1000000)),
    ((84263/200000),(580453/1000000)),
    ((1417/12500),(357239/1000000)),
    ((137199/200000),(995663/1000000)),
    ((5159/25000),(49887/100000)),
    ((249387/1000000),(19499/40000)),
    ((812353/1000000),(1)),
    ((68713/500000),(266693/1000000)),
    ((7916/15625),(959277/1000000)),
    ((290447/500000),(855153/1000000)),
    ((335231/1000000),(377693/500000)),
    ((931/1250),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(406229/500000)⟩,
    ⟨8,6,false,(249391/500000)⟩,
    ⟨9,10,false,(959009/1000000)⟩,
    ⟨10,11,true,(581159/1000000)⟩,
    ⟨10,12,false,(75507/100000)⟩,
    ⟨11,5,false,(497697/500000)⟩,
    ⟨12,11,false,(34203/40000)⟩,
    ⟨12,12,true,(335401/1000000)⟩]

def state14 : Box := [((87637/500000),(1814/3125)),
    ((1417/12500),(32/125)),
    ((136091/250000),(790081/1000000)),
    ((84263/200000),(580453/1000000)),
    ((1417/12500),(357239/1000000)),
    ((137199/200000),(497697/500000)),
    ((5159/25000),(249391/500000)),
    ((249387/1000000),(19499/40000)),
    ((406229/500000),(1)),
    ((68713/500000),(266693/1000000)),
    ((7916/15625),(959009/1000000)),
    ((581159/1000000),(34203/40000)),
    ((335401/1000000),(75507/100000)),
    ((931/1250),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,0,false,(580453/1000000)⟩,
    ⟨14,2,true,(8508/15625)⟩,
    ⟨14,5,true,(68601/100000)⟩,
    ⟨15,3,false,(580439/1000000)⟩,
    ⟨15,4,false,(89291/250000)⟩,
    ⟨16,2,false,(395037/500000)⟩,
    ⟨17,13,true,(148999/200000)⟩,
    ⟨18,10,true,(20269/40000)⟩]

def state15 : Box := [((87637/500000),(580453/1000000)),
    ((1417/12500),(32/125)),
    ((8508/15625),(395037/500000)),
    ((84263/200000),(580439/1000000)),
    ((1417/12500),(89291/250000)),
    ((68601/100000),(497697/500000)),
    ((5159/25000),(249391/500000)),
    ((249387/1000000),(19499/40000)),
    ((406229/500000),(1)),
    ((68713/500000),(266693/1000000)),
    ((20269/40000),(959009/1000000)),
    ((581159/1000000),(34203/40000)),
    ((335401/1000000),(75507/100000)),
    ((148999/200000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(210677/500000)⟩,
    ⟨19,9,false,(66669/250000)⟩,
    ⟨0,0,true,(175279/1000000)⟩,
    ⟨1,1,true,(56699/500000)⟩,
    ⟨2,7,false,(487451/1000000)⟩,
    ⟨3,4,true,(56699/500000)⟩,
    ⟨4,7,true,(124699/500000)⟩,
    ⟨5,9,true,(34359/250000)⟩]

def state16 : Box := [((175279/1000000),(580453/1000000)),
    ((56699/500000),(32/125)),
    ((8508/15625),(395037/500000)),
    ((210677/500000),(580439/1000000)),
    ((56699/500000),(89291/250000)),
    ((68601/100000),(497697/500000)),
    ((5159/25000),(249391/500000)),
    ((124699/500000),(487451/1000000)),
    ((406229/500000),(1)),
    ((34359/250000),(66669/250000)),
    ((20269/40000),(959009/1000000)),
    ((581159/1000000),(34203/40000)),
    ((335401/1000000),(75507/100000)),
    ((148999/200000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(103199/500000)⟩,
    ⟨7,2,false,(79007/100000)⟩,
    ⟨7,8,true,(162517/200000)⟩,
    ⟨8,6,false,(498687/1000000)⟩,
    ⟨9,10,false,(958741/1000000)⟩,
    ⟨10,11,true,(581379/1000000)⟩,
    ⟨10,12,false,(75479/100000)⟩,
    ⟨11,5,false,(31099/31250)⟩]

def state17 : Box := [((175279/1000000),(580453/1000000)),
    ((56699/500000),(32/125)),
    ((8508/15625),(79007/100000)),
    ((210677/500000),(580439/1000000)),
    ((56699/500000),(89291/250000)),
    ((68601/100000),(31099/31250)),
    ((103199/500000),(498687/1000000)),
    ((124699/500000),(487451/1000000)),
    ((162517/200000),(1)),
    ((34359/250000),(66669/250000)),
    ((20269/40000),(958741/1000000)),
    ((581379/1000000),(34203/40000)),
    ((335401/1000000),(75479/100000)),
    ((148999/200000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(855003/1000000)⟩,
    ⟨12,12,true,(67111/200000)⟩,
    ⟨13,0,false,(580439/1000000)⟩,
    ⟨14,2,true,(108927/200000)⟩,
    ⟨14,5,true,(34301/50000)⟩,
    ⟨15,3,false,(580421/1000000)⟩,
    ⟨15,4,false,(1116/3125)⟩,
    ⟨16,2,false,(790061/1000000)⟩]

def state18 : Box := [((175279/1000000),(580439/1000000)),
    ((56699/500000),(32/125)),
    ((108927/200000),(790061/1000000)),
    ((210677/500000),(580421/1000000)),
    ((56699/500000),(1116/3125)),
    ((34301/50000),(31099/31250)),
    ((103199/500000),(498687/1000000)),
    ((124699/500000),(487451/1000000)),
    ((162517/200000),(1)),
    ((34359/250000),(66669/250000)),
    ((20269/40000),(958741/1000000)),
    ((581379/1000000),(855003/1000000)),
    ((67111/200000),(75479/100000)),
    ((148999/200000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,13,true,(14903/20000)⟩,
    ⟨18,10,true,(101363/200000)⟩,
    ⟨19,3,true,(210697/500000)⟩,
    ⟨19,9,false,(266659/1000000)⟩]

def state19 : Box := [((175279/1000000),(580439/1000000)),
    ((56699/500000),(32/125)),
    ((108927/200000),(790061/1000000)),
    ((210697/500000),(580421/1000000)),
    ((56699/500000),(1116/3125)),
    ((34301/50000),(31099/31250)),
    ((103199/500000),(498687/1000000)),
    ((124699/500000),(487451/1000000)),
    ((162517/200000),(1)),
    ((34359/250000),(266659/1000000)),
    ((101363/200000),(958741/1000000)),
    ((581379/1000000),(855003/1000000)),
    ((67111/200000),(75479/100000)),
    ((14903/20000),(1))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds initial phys := by
  have hs := Context34.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hc : Context34.given.all (Context34.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage112Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds final phys := by
  have hs := Context34.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  have h7 := refineBox_sound h6 hf refine6
  have h8 := refineBox_sound h7 hf refine7
  have h9 := refineBox_sound h8 hf refine8
  have h10 := refineBox_sound h9 hf refine9
  have h11 := refineBox_sound h10 hf refine10
  have h12 := refineBox_sound h11 hf refine11
  have h13 := refineBox_sound h12 hf refine12
  have h14 := refineBox_sound h13 hf refine13
  have h15 := refineBox_sound h14 hf refine14
  have h16 := refineBox_sound h15 hf refine15
  have h17 := refineBox_sound h16 hf refine16
  have h18 := refineBox_sound h17 hf refine17
  have h19 := refineBox_sound h18 hf refine18
  have h20 := refineBox_sound h19 hf refine19
  exact h20

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage113Coordinates
