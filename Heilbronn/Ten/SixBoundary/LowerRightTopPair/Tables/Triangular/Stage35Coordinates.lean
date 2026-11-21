module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context12
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Areas

/-! The coordinate refinements of stage 35 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage35Coordinates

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

def initial : Box := [((25977/200000),(81953/250000)),
    ((53441/500000),(3271/12500)),
    ((26743/40000),(822637/1000000)),
    ((208259/500000),(327117/500000)),
    ((53441/500000),(54453/125000)),
    ((388041/500000),(1)),
    ((358021/1000000),(46211/100000)),
    ((1627/5000),(90379/200000)),
    ((175149/200000),(1)),
    ((64943/500000),(93407/250000)),
    ((148399/250000),(182757/200000)),
    ((785229/1000000),(1)),
    ((44233/100000),(385897/500000)),
    ((133749/200000),(176949/200000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage34Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor14 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor15 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-25139/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context12.given := by
    have hn : Context12.given.all (Context12.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage34Areas.bound1181 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hv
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
    factor15]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(32483/250000)⟩,
    ⟨1,1,true,(13361/125000)⟩,
    ⟨2,0,false,(8169/25000)⟩,
    ⟨2,7,true,(65107/200000)⟩,
    ⟨3,4,true,(13361/125000)⟩,
    ⟨4,9,true,(129933/1000000)⟩,
    ⟨5,1,false,(260761/1000000)⟩,
    ⟨5,6,true,(44791/125000)⟩]

def state0 : Box := [((32483/250000),(8169/25000)),
    ((13361/125000),(260761/1000000)),
    ((26743/40000),(822637/1000000)),
    ((208259/500000),(327117/500000)),
    ((13361/125000),(54453/125000)),
    ((388041/500000),(1)),
    ((44791/125000),(46211/100000)),
    ((65107/200000),(90379/200000)),
    ((175149/200000),(1)),
    ((129933/1000000),(93407/250000)),
    ((148399/250000),(182757/200000)),
    ((785229/1000000),(1)),
    ((44233/100000),(385897/500000)),
    ((133749/200000),(176949/200000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨5,10,false,(912399/1000000)⟩,
    ⟨6,2,false,(822621/1000000)⟩,
    ⟨6,8,true,(219137/250000)⟩,
    ⟨7,2,true,(167291/250000)⟩,
    ⟨7,5,true,(388539/500000)⟩,
    ⟨7,6,false,(46183/100000)⟩,
    ⟨7,7,false,(225677/500000)⟩,
    ⟨8,3,false,(653637/1000000)⟩]

def state1 : Box := [((32483/250000),(8169/25000)),
    ((13361/125000),(260761/1000000)),
    ((167291/250000),(822621/1000000)),
    ((208259/500000),(653637/1000000)),
    ((13361/125000),(54453/125000)),
    ((388539/500000),(1)),
    ((44791/125000),(46183/100000)),
    ((65107/200000),(225677/500000)),
    ((219137/250000),(1)),
    ((129933/1000000),(93407/250000)),
    ((148399/250000),(912399/1000000)),
    ((785229/1000000),(1)),
    ((44233/100000),(385897/500000)),
    ((133749/200000),(176949/200000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨8,4,false,(108559/250000)⟩,
    ⟨8,11,true,(786139/1000000)⟩,
    ⟨9,12,true,(110673/250000)⟩,
    ⟨9,13,true,(334869/500000)⟩,
    ⟨10,5,false,(999721/1000000)⟩,
    ⟨11,13,false,(442273/500000)⟩,
    ⟨12,10,true,(118841/200000)⟩,
    ⟨13,3,true,(416521/1000000)⟩]

def state2 : Box := [((32483/250000),(8169/25000)),
    ((13361/125000),(260761/1000000)),
    ((167291/250000),(822621/1000000)),
    ((416521/1000000),(653637/1000000)),
    ((13361/125000),(108559/250000)),
    ((388539/500000),(999721/1000000)),
    ((44791/125000),(46183/100000)),
    ((65107/200000),(225677/500000)),
    ((219137/250000),(1)),
    ((129933/1000000),(93407/250000)),
    ((118841/200000),(912399/1000000)),
    ((786139/1000000),(1)),
    ((110673/250000),(385897/500000)),
    ((334869/500000),(442273/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨14,2,false,(822419/1000000)⟩,
    ⟨14,9,false,(372531/1000000)⟩,
    ⟨15,12,false,(152489/200000)⟩,
    ⟨0,0,true,(129973/1000000)⟩,
    ⟨1,1,true,(106927/1000000)⟩,
    ⟨2,0,false,(20367/62500)⟩,
    ⟨2,7,true,(325651/1000000)⟩,
    ⟨3,4,true,(106927/1000000)⟩]

def state3 : Box := [((129973/1000000),(20367/62500)),
    ((106927/1000000),(260761/1000000)),
    ((167291/250000),(822419/1000000)),
    ((416521/1000000),(653637/1000000)),
    ((106927/1000000),(108559/250000)),
    ((388539/500000),(999721/1000000)),
    ((44791/125000),(46183/100000)),
    ((325651/1000000),(225677/500000)),
    ((219137/250000),(1)),
    ((129933/1000000),(372531/1000000)),
    ((118841/200000),(912399/1000000)),
    ((786139/1000000),(1)),
    ((110673/250000),(152489/200000)),
    ((334869/500000),(442273/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨4,9,true,(6499/50000)⟩,
    ⟨5,1,false,(129997/500000)⟩,
    ⟨5,6,true,(358609/1000000)⟩,
    ⟨5,10,false,(227793/250000)⟩,
    ⟨6,2,false,(822403/1000000)⟩,
    ⟨6,8,true,(877233/1000000)⟩,
    ⟨7,2,true,(26793/40000)⟩,
    ⟨7,5,true,(388983/500000)⟩]

def state4 : Box := [((129973/1000000),(20367/62500)),
    ((106927/1000000),(129997/500000)),
    ((26793/40000),(822403/1000000)),
    ((416521/1000000),(653637/1000000)),
    ((106927/1000000),(108559/250000)),
    ((388983/500000),(999721/1000000)),
    ((358609/1000000),(46183/100000)),
    ((325651/1000000),(225677/500000)),
    ((877233/1000000),(1)),
    ((6499/50000),(372531/1000000)),
    ((118841/200000),(227793/250000)),
    ((786139/1000000),(1)),
    ((110673/250000),(152489/200000)),
    ((334869/500000),(442273/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨7,6,false,(230743/500000)⟩,
    ⟨7,7,false,(45071/100000)⟩,
    ⟨8,3,false,(653091/1000000)⟩,
    ⟨8,4,false,(216503/500000)⟩,
    ⟨8,11,true,(9837/12500)⟩,
    ⟨9,12,true,(443029/1000000)⟩,
    ⟨9,13,true,(675859/1000000)⟩,
    ⟨10,5,false,(998427/1000000)⟩]

def state5 : Box := [((129973/1000000),(20367/62500)),
    ((106927/1000000),(129997/500000)),
    ((26793/40000),(822403/1000000)),
    ((416521/1000000),(653091/1000000)),
    ((106927/1000000),(216503/500000)),
    ((388983/500000),(998427/1000000)),
    ((358609/1000000),(230743/500000)),
    ((325651/1000000),(45071/100000)),
    ((877233/1000000),(1)),
    ((6499/50000),(372531/1000000)),
    ((118841/200000),(227793/250000)),
    ((9837/12500),(1)),
    ((443029/1000000),(152489/200000)),
    ((675859/1000000),(442273/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨11,13,false,(221091/250000)⟩,
    ⟨12,10,true,(118953/200000)⟩,
    ⟨13,3,true,(416539/1000000)⟩,
    ⟨14,2,false,(411109/500000)⟩,
    ⟨14,9,false,(371423/1000000)⟩,
    ⟨15,12,false,(190253/250000)⟩,
    ⟨0,0,true,(130017/1000000)⟩,
    ⟨1,1,true,(26773/250000)⟩]

def state6 : Box := [((130017/1000000),(20367/62500)),
    ((26773/250000),(129997/500000)),
    ((26793/40000),(411109/500000)),
    ((416539/1000000),(653091/1000000)),
    ((106927/1000000),(216503/500000)),
    ((388983/500000),(998427/1000000)),
    ((358609/1000000),(230743/500000)),
    ((325651/1000000),(45071/100000)),
    ((877233/1000000),(1)),
    ((6499/50000),(371423/1000000)),
    ((118953/200000),(227793/250000)),
    ((9837/12500),(1)),
    ((443029/1000000),(190253/250000)),
    ((675859/1000000),(221091/250000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨2,0,false,(324819/1000000)⟩,
    ⟨2,7,true,(162883/500000)⟩,
    ⟨3,4,true,(26773/250000)⟩,
    ⟨4,9,true,(130047/1000000)⟩,
    ⟨5,1,false,(64789/250000)⟩,
    ⟨5,6,true,(358959/1000000)⟩,
    ⟨5,10,false,(909491/1000000)⟩,
    ⟨6,2,false,(164439/200000)⟩]

def state7 : Box := [((130017/1000000),(324819/1000000)),
    ((26773/250000),(64789/250000)),
    ((26793/40000),(164439/200000)),
    ((416539/1000000),(653091/1000000)),
    ((26773/250000),(216503/500000)),
    ((388983/500000),(998427/1000000)),
    ((358959/1000000),(230743/500000)),
    ((162883/500000),(45071/100000)),
    ((877233/1000000),(1)),
    ((130047/1000000),(371423/1000000)),
    ((118953/200000),(909491/1000000)),
    ((9837/12500),(1)),
    ((443029/1000000),(190253/250000)),
    ((675859/1000000),(221091/250000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨6,8,true,(87797/100000)⟩,
    ⟨7,2,true,(671057/1000000)⟩,
    ⟨7,5,true,(778961/1000000)⟩,
    ⟨7,6,false,(28799/62500)⟩,
    ⟨7,7,false,(56177/125000)⟩,
    ⟨8,3,false,(652293/1000000)⟩,
    ⟨8,4,false,(43131/100000)⟩,
    ⟨8,11,true,(788143/1000000)⟩]

def state8 : Box := [((130017/1000000),(324819/1000000)),
    ((26773/250000),(64789/250000)),
    ((671057/1000000),(164439/200000)),
    ((416539/1000000),(652293/1000000)),
    ((26773/250000),(43131/100000)),
    ((778961/1000000),(998427/1000000)),
    ((358959/1000000),(28799/62500)),
    ((162883/500000),(56177/125000)),
    ((87797/100000),(1)),
    ((130047/1000000),(371423/1000000)),
    ((118953/200000),(909491/1000000)),
    ((788143/1000000),(1)),
    ((443029/1000000),(190253/250000)),
    ((675859/1000000),(221091/250000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨9,12,true,(8869/20000)⟩,
    ⟨9,13,true,(676857/1000000)⟩,
    ⟨10,5,false,(249151/250000)⟩,
    ⟨11,13,false,(442049/500000)⟩,
    ⟨12,10,true,(74437/125000)⟩,
    ⟨13,3,true,(52077/125000)⟩,
    ⟨14,2,false,(205481/250000)⟩,
    ⟨14,9,false,(36957/100000)⟩]

def state9 : Box := [((130017/1000000),(324819/1000000)),
    ((26773/250000),(64789/250000)),
    ((671057/1000000),(205481/250000)),
    ((52077/125000),(652293/1000000)),
    ((26773/250000),(43131/100000)),
    ((778961/1000000),(249151/250000)),
    ((358959/1000000),(28799/62500)),
    ((162883/500000),(56177/125000)),
    ((87797/100000),(1)),
    ((130047/1000000),(36957/100000)),
    ((74437/125000),(909491/1000000)),
    ((788143/1000000),(1)),
    ((8869/20000),(190253/250000)),
    ((676857/1000000),(442049/500000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨15,12,false,(758303/1000000)⟩,
    ⟨0,0,true,(1301/10000)⟩,
    ⟨1,1,true,(107327/1000000)⟩,
    ⟨2,0,false,(322707/1000000)⟩,
    ⟨2,7,true,(325947/1000000)⟩,
    ⟨3,4,true,(107327/1000000)⟩,
    ⟨4,9,true,(130143/1000000)⟩,
    ⟨5,1,false,(257671/1000000)⟩]

def state10 : Box := [((1301/10000),(322707/1000000)),
    ((107327/1000000),(257671/1000000)),
    ((671057/1000000),(205481/250000)),
    ((52077/125000),(652293/1000000)),
    ((107327/1000000),(43131/100000)),
    ((778961/1000000),(249151/250000)),
    ((358959/1000000),(28799/62500)),
    ((325947/1000000),(56177/125000)),
    ((87797/100000),(1)),
    ((130143/1000000),(36957/100000)),
    ((74437/125000),(909491/1000000)),
    ((788143/1000000),(1)),
    ((8869/20000),(758303/1000000)),
    ((676857/1000000),(442049/500000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨5,6,true,(89861/250000)⟩,
    ⟨5,10,false,(181281/200000)⟩,
    ⟨6,2,false,(821891/1000000)⟩,
    ⟨6,8,true,(43963/50000)⟩,
    ⟨7,2,true,(672807/1000000)⟩,
    ⟨7,5,true,(390199/500000)⟩,
    ⟨7,6,false,(459769/1000000)⟩,
    ⟨7,7,false,(223799/500000)⟩]

def state11 : Box := [((1301/10000),(322707/1000000)),
    ((107327/1000000),(257671/1000000)),
    ((672807/1000000),(821891/1000000)),
    ((52077/125000),(652293/1000000)),
    ((107327/1000000),(43131/100000)),
    ((390199/500000),(249151/250000)),
    ((89861/250000),(459769/1000000)),
    ((325947/1000000),(223799/500000)),
    ((43963/50000),(1)),
    ((130143/1000000),(36957/100000)),
    ((74437/125000),(181281/200000)),
    ((788143/1000000),(1)),
    ((8869/20000),(758303/1000000)),
    ((676857/1000000),(442049/500000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨8,3,false,(20339/31250)⟩,
    ⟨8,4,false,(428161/1000000)⟩,
    ⟨8,11,true,(790327/1000000)⟩,
    ⟨9,12,true,(44409/100000)⟩,
    ⟨9,13,true,(21211/31250)⟩,
    ⟨10,5,false,(198651/200000)⟩,
    ⟨11,13,false,(27613/31250)⟩,
    ⟨12,10,true,(119339/200000)⟩]

def state12 : Box := [((1301/10000),(322707/1000000)),
    ((107327/1000000),(257671/1000000)),
    ((672807/1000000),(821891/1000000)),
    ((52077/125000),(20339/31250)),
    ((107327/1000000),(428161/1000000)),
    ((390199/500000),(198651/200000)),
    ((89861/250000),(459769/1000000)),
    ((325947/1000000),(223799/500000)),
    ((43963/50000),(1)),
    ((130143/1000000),(36957/100000)),
    ((119339/200000),(181281/200000)),
    ((790327/1000000),(1)),
    ((44409/100000),(758303/1000000)),
    ((21211/31250),(27613/31250))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨13,3,true,(16669/40000)⟩,
    ⟨14,2,false,(205349/250000)⟩,
    ⟨14,9,false,(366613/1000000)⟩,
    ⟨15,12,false,(150853/200000)⟩,
    ⟨0,0,true,(130239/1000000)⟩,
    ⟨1,1,true,(107761/1000000)⟩,
    ⟨2,0,false,(39967/125000)⟩,
    ⟨2,7,true,(163107/500000)⟩]

def state13 : Box := [((130239/1000000),(39967/125000)),
    ((107761/1000000),(257671/1000000)),
    ((672807/1000000),(205349/250000)),
    ((16669/40000),(20339/31250)),
    ((107327/1000000),(428161/1000000)),
    ((390199/500000),(198651/200000)),
    ((89861/250000),(459769/1000000)),
    ((163107/500000),(223799/500000)),
    ((43963/50000),(1)),
    ((130143/1000000),(366613/1000000)),
    ((119339/200000),(181281/200000)),
    ((790327/1000000),(1)),
    ((44409/100000),(150853/200000)),
    ((21211/31250),(27613/31250))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨3,4,true,(107761/1000000)⟩,
    ⟨4,9,true,(65159/500000)⟩,
    ⟨5,1,false,(255451/1000000)⟩,
    ⟨5,6,true,(180129/500000)⟩,
    ⟨5,10,false,(901743/1000000)⟩,
    ⟨6,2,false,(102667/125000)⟩,
    ⟨6,8,true,(88121/100000)⟩,
    ⟨7,2,true,(337931/500000)⟩]

def state14 : Box := [((130239/1000000),(39967/125000)),
    ((107761/1000000),(255451/1000000)),
    ((337931/500000),(102667/125000)),
    ((16669/40000),(20339/31250)),
    ((107761/1000000),(428161/1000000)),
    ((390199/500000),(198651/200000)),
    ((180129/500000),(459769/1000000)),
    ((163107/500000),(223799/500000)),
    ((88121/100000),(1)),
    ((65159/500000),(366613/1000000)),
    ((119339/200000),(901743/1000000)),
    ((790327/1000000),(1)),
    ((44409/100000),(150853/200000)),
    ((21211/31250),(27613/31250))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨7,5,true,(391399/500000)⟩,
    ⟨7,6,false,(228977/500000)⟩,
    ⟨7,7,false,(444359/1000000)⟩,
    ⟨8,3,false,(648607/1000000)⟩,
    ⟨8,4,false,(42341/100000)⟩,
    ⟨8,11,true,(396827/500000)⟩,
    ⟨9,12,true,(222619/500000)⟩,
    ⟨9,13,true,(681599/1000000)⟩]

def state15 : Box := [((130239/1000000),(39967/125000)),
    ((107761/1000000),(255451/1000000)),
    ((337931/500000),(102667/125000)),
    ((16669/40000),(648607/1000000)),
    ((107761/1000000),(42341/100000)),
    ((391399/500000),(198651/200000)),
    ((180129/500000),(228977/500000)),
    ((163107/500000),(444359/1000000)),
    ((88121/100000),(1)),
    ((65159/500000),(366613/1000000)),
    ((119339/200000),(901743/1000000)),
    ((396827/500000),(1)),
    ((222619/500000),(150853/200000)),
    ((681599/1000000),(27613/31250))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨10,5,false,(247057/250000)⟩,
    ⟨11,13,false,(882869/1000000)⟩,
    ⟨12,10,true,(598687/1000000)⟩,
    ⟨13,3,true,(13029/31250)⟩,
    ⟨14,2,false,(205141/250000)⟩,
    ⟨14,3,true,(26077/62500)⟩,
    ⟨14,9,false,(361693/1000000)⟩,
    ⟨15,12,false,(186819/250000)⟩]

def state16 : Box := [((130239/1000000),(39967/125000)),
    ((107761/1000000),(255451/1000000)),
    ((337931/500000),(205141/250000)),
    ((26077/62500),(648607/1000000)),
    ((107761/1000000),(42341/100000)),
    ((391399/500000),(247057/250000)),
    ((180129/500000),(228977/500000)),
    ((163107/500000),(444359/1000000)),
    ((88121/100000),(1)),
    ((65159/500000),(361693/1000000)),
    ((598687/1000000),(901743/1000000)),
    ((396827/500000),(1)),
    ((222619/500000),(186819/250000)),
    ((681599/1000000),(882869/1000000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨0,0,true,(13047/100000)⟩,
    ⟨1,1,true,(54211/500000)⟩,
    ⟨2,0,false,(39283/125000)⟩,
    ⟨2,7,true,(163389/500000)⟩,
    ⟨3,4,true,(54211/500000)⟩,
    ⟨4,9,true,(130591/1000000)⟩,
    ⟨5,1,false,(125751/500000)⟩,
    ⟨5,6,true,(361629/1000000)⟩]

def state17 : Box := [((13047/100000),(39283/125000)),
    ((54211/500000),(125751/500000)),
    ((337931/500000),(205141/250000)),
    ((26077/62500),(648607/1000000)),
    ((54211/500000),(42341/100000)),
    ((391399/500000),(247057/250000)),
    ((361629/1000000),(228977/500000)),
    ((163389/500000),(444359/1000000)),
    ((88121/100000),(1)),
    ((130591/1000000),(361693/1000000)),
    ((598687/1000000),(901743/1000000)),
    ((396827/500000),(1)),
    ((222619/500000),(186819/250000)),
    ((681599/1000000),(882869/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨5,10,false,(893457/1000000)⟩,
    ⟨6,2,false,(820469/1000000)⟩,
    ⟨6,3,true,(83501/200000)⟩,
    ⟨6,8,true,(221127/250000)⟩,
    ⟨7,2,true,(136177/200000)⟩,
    ⟨7,5,true,(787009/1000000)⟩,
    ⟨7,6,false,(455057/1000000)⟩,
    ⟨7,7,false,(109827/250000)⟩]

def state18 : Box := [((13047/100000),(39283/125000)),
    ((54211/500000),(125751/500000)),
    ((136177/200000),(820469/1000000)),
    ((83501/200000),(648607/1000000)),
    ((54211/500000),(42341/100000)),
    ((787009/1000000),(247057/250000)),
    ((361629/1000000),(455057/1000000)),
    ((163389/500000),(109827/250000)),
    ((221127/250000),(1)),
    ((130591/1000000),(361693/1000000)),
    ((598687/1000000),(893457/1000000)),
    ((396827/500000),(1)),
    ((222619/500000),(186819/250000)),
    ((681599/1000000),(882869/1000000))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨8,3,false,(322301/500000)⟩,
    ⟨8,4,false,(414483/1000000)⟩,
    ⟨8,11,true,(800041/1000000)⟩,
    ⟨9,12,true,(223681/500000)⟩,
    ⟨9,13,true,(343463/500000)⟩,
    ⟨10,5,false,(978871/1000000)⟩,
    ⟨11,13,false,(440767/500000)⟩,
    ⟨12,10,true,(602409/1000000)⟩]

def state19 : Box := [((13047/100000),(39283/125000)),
    ((54211/500000),(125751/500000)),
    ((136177/200000),(820469/1000000)),
    ((83501/200000),(322301/500000)),
    ((54211/500000),(414483/1000000)),
    ((787009/1000000),(978871/1000000)),
    ((361629/1000000),(455057/1000000)),
    ((163389/500000),(109827/250000)),
    ((221127/250000),(1)),
    ((130591/1000000),(361693/1000000)),
    ((602409/1000000),(893457/1000000)),
    ((800041/1000000),(1)),
    ((223681/500000),(186819/250000)),
    ((343463/500000),(440767/500000))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def cuts20 : List Cut := [⟨14,2,false,(819071/1000000)⟩,
    ⟨14,3,true,(422021/1000000)⟩,
    ⟨14,9,false,(88293/250000)⟩,
    ⟨15,12,false,(183951/250000)⟩]

def state20 : Box := [((13047/100000),(39283/125000)),
    ((54211/500000),(125751/500000)),
    ((136177/200000),(819071/1000000)),
    ((422021/1000000),(322301/500000)),
    ((54211/500000),(414483/1000000)),
    ((787009/1000000),(978871/1000000)),
    ((361629/1000000),(455057/1000000)),
    ((163389/500000),(109827/250000)),
    ((221127/250000),(1)),
    ((130591/1000000),(88293/250000)),
    ((602409/1000000),(893457/1000000)),
    ((800041/1000000),(1)),
    ((223681/500000),(183951/250000)),
    ((343463/500000),(440767/500000))]

theorem refine20 : refineBox factors state19 cuts20 = some state20 := by decide +kernel

def final : Box := state20

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context12.given) : Box.Holds initial phys := by
  have hs := Context12.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context12.given := by
    have hc : Context12.given.all (Context12.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage34Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context12.given) : Box.Holds final phys := by
  have hs := Context12.facts_hold S ht hgiven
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
  have h21 := refineBox_sound h20 hf refine20
  exact h21

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage35Coordinates
