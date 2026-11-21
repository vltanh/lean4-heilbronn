module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context10
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage29Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage29Areas

/-! The coordinate refinements of stage 30 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage30Coordinates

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

def initial : Box := [((249949/1000000),(257227/500000)),
    ((25719/200000),(32/125)),
    ((560309/1000000),(390537/500000)),
    ((26681/62500),(286523/500000)),
    ((16089/125000),(175723/500000)),
    ((138741/200000),(967329/1000000)),
    ((269017/1000000),(262419/500000)),
    ((202037/1000000),(19479/50000)),
    ((416957/500000),(1)),
    ((9957/62500),(180767/500000)),
    ((4827/8000),(114327/125000)),
    ((619053/1000000),(167827/200000)),
    ((9321/25000),(706833/1000000)),
    ((775461/1000000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage29Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-279/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[4]),
    ((-1),[1])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hbf]

def factor13 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor14 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor18 : Polynomial := [((-343507967231/500000000000),[4,13]),
    ((-167992032769/500000000000),[2,13]),
    ((343507967231/500000000000),[12]),
    ((167992032769/500000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (343507967231/500000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (343507967231/500000000000)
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

def factor19 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-39829/125000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hn : Context10.given.all (Context10.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage29Areas.bound601 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor20 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-42029/125000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hn : Context10.given.all (Context10.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage29Areas.bound743 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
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
    factor19,
    factor20]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor20_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,1,true,(64819/500000)⟩,
    ⟨1,0,true,(250601/1000000)⟩,
    ⟨2,4,true,(32439/250000)⟩,
    ⟨3,7,false,(95079/250000)⟩,
    ⟨4,6,false,(510393/1000000)⟩,
    ⟨5,6,true,(271773/1000000)⟩,
    ⟨6,2,false,(387609/500000)⟩,
    ⟨6,8,true,(844837/1000000)⟩]

def state0 : Box := [((250601/1000000),(257227/500000)),
    ((64819/500000),(32/125)),
    ((560309/1000000),(387609/500000)),
    ((26681/62500),(286523/500000)),
    ((32439/250000),(175723/500000)),
    ((138741/200000),(967329/1000000)),
    ((271773/1000000),(510393/1000000)),
    ((202037/1000000),(95079/250000)),
    ((844837/1000000),(1)),
    ((9957/62500),(180767/500000)),
    ((4827/8000),(114327/125000)),
    ((619053/1000000),(167827/200000)),
    ((9321/25000),(706833/1000000)),
    ((775461/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,10,false,(89149/100000)⟩,
    ⟨8,11,true,(635491/1000000)⟩,
    ⟨8,12,false,(341327/500000)⟩,
    ⟨9,5,false,(957469/1000000)⟩,
    ⟨10,11,false,(207949/250000)⟩,
    ⟨10,12,true,(384893/1000000)⟩,
    ⟨13,2,true,(566079/1000000)⟩,
    ⟨13,5,true,(699163/1000000)⟩]

def state1 : Box := [((250601/1000000),(257227/500000)),
    ((64819/500000),(32/125)),
    ((566079/1000000),(387609/500000)),
    ((26681/62500),(286523/500000)),
    ((32439/250000),(175723/500000)),
    ((699163/1000000),(957469/1000000)),
    ((271773/1000000),(510393/1000000)),
    ((202037/1000000),(95079/250000)),
    ((844837/1000000),(1)),
    ((9957/62500),(180767/500000)),
    ((4827/8000),(89149/100000)),
    ((635491/1000000),(207949/250000)),
    ((384893/1000000),(341327/500000)),
    ((775461/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨14,3,false,(286267/500000)⟩,
    ⟨14,4,false,(43863/125000)⟩,
    ⟨15,3,true,(26713/62500)⟩,
    ⟨16,2,false,(38747/50000)⟩,
    ⟨16,9,false,(35821/100000)⟩,
    ⟨17,0,false,(124537/250000)⟩,
    ⟨17,7,true,(205101/1000000)⟩,
    ⟨18,13,true,(158989/200000)⟩]

def state2 : Box := [((250601/1000000),(124537/250000)),
    ((64819/500000),(32/125)),
    ((566079/1000000),(38747/50000)),
    ((26713/62500),(286267/500000)),
    ((32439/250000),(43863/125000)),
    ((699163/1000000),(957469/1000000)),
    ((271773/1000000),(510393/1000000)),
    ((205101/1000000),(95079/250000)),
    ((844837/1000000),(1)),
    ((9957/62500),(35821/100000)),
    ((4827/8000),(89149/100000)),
    ((635491/1000000),(207949/250000)),
    ((384893/1000000),(341327/500000)),
    ((158989/200000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,9,true,(90513/500000)⟩,
    ⟨20,10,true,(314041/500000)⟩,
    ⟨0,1,true,(65783/500000)⟩,
    ⟨1,0,true,(7867/31250)⟩,
    ⟨2,4,true,(131779/1000000)⟩,
    ⟨3,7,false,(367117/1000000)⟩,
    ⟨4,6,false,(476773/1000000)⟩,
    ⟨5,6,true,(276523/1000000)⟩]

def state3 : Box := [((7867/31250),(124537/250000)),
    ((65783/500000),(32/125)),
    ((566079/1000000),(38747/50000)),
    ((26713/62500),(286267/500000)),
    ((131779/1000000),(43863/125000)),
    ((699163/1000000),(957469/1000000)),
    ((276523/1000000),(476773/1000000)),
    ((205101/1000000),(367117/1000000)),
    ((844837/1000000),(1)),
    ((90513/500000),(35821/100000)),
    ((314041/500000),(89149/100000)),
    ((635491/1000000),(207949/250000)),
    ((384893/1000000),(341327/500000)),
    ((158989/200000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,2,false,(762457/1000000)⟩,
    ⟨6,8,true,(865713/1000000)⟩,
    ⟨7,10,false,(106423/125000)⟩,
    ⟨8,11,true,(667401/1000000)⟩,
    ⟨8,12,false,(12699/20000)⟩,
    ⟨9,5,false,(925909/1000000)⟩,
    ⟨10,11,false,(815173/1000000)⟩,
    ⟨10,12,true,(205697/500000)⟩]

def state4 : Box := [((7867/31250),(124537/250000)),
    ((65783/500000),(32/125)),
    ((566079/1000000),(762457/1000000)),
    ((26713/62500),(286267/500000)),
    ((131779/1000000),(43863/125000)),
    ((699163/1000000),(925909/1000000)),
    ((276523/1000000),(476773/1000000)),
    ((205101/1000000),(367117/1000000)),
    ((865713/1000000),(1)),
    ((90513/500000),(35821/100000)),
    ((314041/500000),(106423/125000)),
    ((667401/1000000),(815173/1000000)),
    ((205697/500000),(12699/20000)),
    ((158989/200000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨10,13,true,(850183/1000000)⟩,
    ⟨13,2,true,(4683/8000)⟩,
    ⟨13,5,true,(142173/200000)⟩,
    ⟨14,3,false,(285769/500000)⟩,
    ⟨14,4,false,(350323/1000000)⟩,
    ⟨15,3,true,(428357/1000000)⟩,
    ⟨16,2,false,(190463/250000)⟩,
    ⟨16,9,false,(347239/1000000)⟩]

def state5 : Box := [((7867/31250),(124537/250000)),
    ((65783/500000),(32/125)),
    ((4683/8000),(190463/250000)),
    ((428357/1000000),(285769/500000)),
    ((131779/1000000),(350323/1000000)),
    ((142173/200000),(925909/1000000)),
    ((276523/1000000),(476773/1000000)),
    ((205101/1000000),(367117/1000000)),
    ((865713/1000000),(1)),
    ((90513/500000),(347239/1000000)),
    ((314041/500000),(106423/125000)),
    ((667401/1000000),(815173/1000000)),
    ((205697/500000),(12699/20000)),
    ((850183/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,0,false,(463811/1000000)⟩,
    ⟨17,7,true,(213237/1000000)⟩,
    ⟨19,9,true,(1079/5000)⟩,
    ⟨20,10,true,(130911/200000)⟩,
    ⟨0,1,true,(34487/250000)⟩,
    ⟨1,0,true,(255519/1000000)⟩,
    ⟨2,4,true,(5549/40000)⟩,
    ⟨3,0,true,(2151/8000)⟩]

def state6 : Box := [((2151/8000),(463811/1000000)),
    ((34487/250000),(32/125)),
    ((4683/8000),(190463/250000)),
    ((428357/1000000),(285769/500000)),
    ((5549/40000),(350323/1000000)),
    ((142173/200000),(925909/1000000)),
    ((276523/1000000),(476773/1000000)),
    ((213237/1000000),(367117/1000000)),
    ((865713/1000000),(1)),
    ((1079/5000),(347239/1000000)),
    ((130911/200000),(106423/125000)),
    ((667401/1000000),(815173/1000000)),
    ((205697/500000),(12699/20000)),
    ((850183/1000000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨3,7,false,(338577/1000000)⟩,
    ⟨4,6,false,(52337/125000)⟩,
    ⟨5,6,true,(36157/125000)⟩,
    ⟨6,2,false,(184643/250000)⟩,
    ⟨6,3,true,(440099/1000000)⟩,
    ⟨6,8,true,(452323/500000)⟩,
    ⟨7,10,false,(803877/1000000)⟩,
    ⟨8,3,false,(280363/500000)⟩]

def state7 : Box := [((2151/8000),(463811/1000000)),
    ((34487/250000),(32/125)),
    ((4683/8000),(184643/250000)),
    ((440099/1000000),(280363/500000)),
    ((5549/40000),(350323/1000000)),
    ((142173/200000),(925909/1000000)),
    ((36157/125000),(52337/125000)),
    ((213237/1000000),(338577/1000000)),
    ((452323/500000),(1)),
    ((1079/5000),(347239/1000000)),
    ((130911/200000),(803877/1000000)),
    ((667401/1000000),(815173/1000000)),
    ((205697/500000),(12699/20000)),
    ((850183/1000000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,10,true,(688427/1000000)⟩,
    ⟨8,11,true,(734739/1000000)⟩,
    ⟨8,12,false,(26881/50000)⟩,
    ⟨9,5,false,(818959/1000000)⟩,
    ⟨10,4,false,(93511/500000)⟩,
    ⟨10,11,false,(95857/125000)⟩,
    ⟨10,12,true,(489323/1000000)⟩,
    ⟨10,13,true,(488347/500000)⟩]

def state8 : Box := [((2151/8000),(463811/1000000)),
    ((34487/250000),(32/125)),
    ((4683/8000),(184643/250000)),
    ((440099/1000000),(280363/500000)),
    ((5549/40000),(93511/500000)),
    ((142173/200000),(818959/1000000)),
    ((36157/125000),(52337/125000)),
    ((213237/1000000),(338577/1000000)),
    ((452323/500000),(1)),
    ((1079/5000),(347239/1000000)),
    ((688427/1000000),(803877/1000000)),
    ((734739/1000000),(95857/125000)),
    ((489323/1000000),(26881/50000)),
    ((488347/500000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨11,10,true,(181521/250000)⟩,
    ⟨12,1,false,(93511/500000)⟩,
    ⟨13,2,true,(33091/50000)⟩,
    ⟨13,5,true,(733853/1000000)⟩,
    ⟨16,2,false,(730377/1000000)⟩,
    ⟨16,3,true,(490801/1000000)⟩,
    ⟨16,9,false,(11429/40000)⟩,
    ⟨17,0,false,(371321/1000000)⟩]

def state9 : Box := [((2151/8000),(371321/1000000)),
    ((34487/250000),(93511/500000)),
    ((33091/50000),(730377/1000000)),
    ((490801/1000000),(280363/500000)),
    ((5549/40000),(93511/500000)),
    ((733853/1000000),(818959/1000000)),
    ((36157/125000),(52337/125000)),
    ((213237/1000000),(338577/1000000)),
    ((452323/500000),(1)),
    ((1079/5000),(11429/40000)),
    ((181521/250000),(803877/1000000)),
    ((734739/1000000),(95857/125000)),
    ((489323/1000000),(26881/50000)),
    ((488347/500000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨17,7,true,(251807/1000000)⟩]

def state10 : Box := [((2151/8000),(371321/1000000)),
    ((34487/250000),(93511/500000)),
    ((33091/50000),(730377/1000000)),
    ((490801/1000000),(280363/500000)),
    ((5549/40000),(93511/500000)),
    ((733853/1000000),(818959/1000000)),
    ((36157/125000),(52337/125000)),
    ((251807/1000000),(338577/1000000)),
    ((452323/500000),(1)),
    ((1079/5000),(11429/40000)),
    ((181521/250000),(803877/1000000)),
    ((734739/1000000),(95857/125000)),
    ((489323/1000000),(26881/50000)),
    ((488347/500000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def final : Box := state10

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context10.given) : Box.Holds initial phys := by
  have hs := Context10.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hc : Context10.given.all (Context10.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage29Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context10.given) : Box.Holds final phys := by
  have hs := Context10.facts_hold S ht hgiven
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
  exact h11

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context10.given) : False := by
  have hs := Context10.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor19.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor19_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage30Coordinates
